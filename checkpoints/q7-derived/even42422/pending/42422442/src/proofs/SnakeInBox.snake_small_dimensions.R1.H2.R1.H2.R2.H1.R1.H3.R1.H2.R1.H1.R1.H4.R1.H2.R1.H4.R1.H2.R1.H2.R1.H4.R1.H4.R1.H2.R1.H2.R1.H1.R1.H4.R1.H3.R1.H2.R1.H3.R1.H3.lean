import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s35442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737552788455440) (lf 140753058660456) (lf 57349)) (node (lf 157232243326990) (lf 1144037460855996440) (lf 157232243326990) (lf 157232243326990)) (node (lf 1728707) (lf 85221546786828) (lf 1728707) (lf 1728707)) (node (lf 8523735143) (lf 1130537662861443182) (lf 8523735143) (lf 8523735143))) (node (node (lf 40133852209159) (lf 107213927809068) (lf 8560226107782356140102) (lf 40133852209159)) (node (lf 8560118005452542083208) (lf 9371720695450234617886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 183625824469006) (lf 1130534358286712852) (lf 183625824469006) (lf 183625824469006)) (node (lf 16577798361) (lf 8560181037701221892104) (lf 16577798361) (lf 16577798361))) (node (node (lf 87420906365067) (lf 139651063988296) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 783720897994670124) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509721) (lf 1044925283906158628) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293449) (lf 7969885230639977381902) (lf 3293449) (lf 3293449))) (node (node (lf 6641530511650192507012) (lf 1008905282241593360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548443) (lf 1008923977160769600) (lf 1548443) (lf 1548443)) (node (lf 15906709733) (lf 972885282054144068) (lf 15906709733) (lf 15906709733)) (node (lf 3211591) (lf 91270471270436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 92369916723224) (lf 8707800042780114944038) (lf 1597579)) (node (lf 1400995) (lf 15033761948) (lf 1400995) (lf 1400995)) (node (lf 126458200121538) (lf 1130534357749841932) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906709713) (lf 7674512142180183867400) (lf 15906709713) (lf 15906709713))) (node (node (lf 6198790635083801870468) (lf 139649252352126) (lf 9445705857616602398800) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 1008911880250982430) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309182611) (lf 1130522263792844822) (lf 16309182611) (lf 16309182611)) (node (lf 1153056760108089528) (lf 9076842994153359736840) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 44531361898509) (lf 139653010448510) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 1144008871808401452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021966727823514) (lf 1130512369261789222) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3408159) (lf 118757188632596) (lf 3408159) (lf 3408159))) (node (node (lf 10268893319) (lf 9371909838938003128336) (lf 10268893319) (lf 10268893319)) (node (lf 532541) (lf 139653010784382) (lf 532541) (lf 532541)) (node (lf 7986864231) (lf 972886381565771846) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 140748629475366) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 98966986522676) (lf 1153035862406725680) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 963869286773473332) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 891797947900542990) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007157) (lf 108860778528776) (lf 2007157) (lf 2007157))) (node (node (lf 9887652990688889487364) (lf 810743601377476654) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060943) (lf 94569274867756) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254343) (lf 13154607172) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881521099733975230) (lf 108861046964236) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 114908697043081) (lf 6420178585559972954128) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974287171734) (lf 9371810776238875213870) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140752589619408) (lf 138001057775664) (lf 140752589619408) (lf 140752589619408)) (node (lf 3326247) (lf 101165136543766) (lf 3326247) (lf 3326247))) (node (node (lf 48932092846103) (lf 783718704340123672) (lf 48932092846103) (lf 48932092846103)) (node (lf 8523341871) (lf 1130494775062216712) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266164902) (lf 1130531063778312272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342701) (lf 129754720993336) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4764852231) (lf 92369916772382) (lf 9076689904751377694788) (lf 4764852231)) (node (lf 11745419399) (lf 123159664885846) (lf 11745419399) (lf 11745419399)) (node (lf 112713566560397) (lf 16845537300) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023667) (lf 1044909887320358920) (lf 2023667) (lf 2023667))) (node (node (lf 112711552966797) (lf 112163273834560) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622097) (lf 105564391145536) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116066455) (lf 16510050422) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 9529851918) (lf 3162371) (lf 3162371))) (node (node (lf 10182836929063844724740) (lf 6420241635954756255760) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515673) (lf 963869282075738164) (lf 1515673) (lf 1515673)) (node (lf 1990891) (lf 138005219033136) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 8560117995003019984918) (lf 3506491) (lf 3506491))) (node (node (lf 972861642219094152) (lf 9371729699350954491928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11806492703664705601592) (lf 1130533257969762312) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040960235) (lf 1130537661385048152) (lf 16040960235) (lf 16040960235)) (node (lf 3416479) (lf 134153707094086) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 79169669586960) (lf 140753461313646) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 112160790511646) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940559313576148996) (lf 1130511268005314572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943791) (lf 76974940848136) (lf 16040943791) (lf 16040943791))) (node (node (lf 79791760533807327459983364) (lf 98967322124340) (lf 9076734941847163109446) (lf 79791760533807327459983364)) (node (lf 3020251147) (lf 918829992098775070) (lf 3020251147) (lf 3020251147)) (node (lf 5436416017) (lf 16845553686) (lf 5436416017) (lf 5436416017)) (node (lf 17248985305) (lf 9445624753240890982408) (lf 17248985305) (lf 17248985305))) (node (node (lf 96217938927759) (lf 15034056771) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 9371729710346070769708) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 1071946881670430756) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 8707836058382994440206) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957683957892) (lf 1008911879311458320) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 139651667968072) (lf 1564827) (lf 1564827)) (node (lf 16443613413) (lf 1062957274601717828) (lf 16443613413) (lf 16443613413)) (node (lf 3375433) (lf 108862657576996) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1089541) (lf 112163273506840) (lf 8707908129171172032550) (lf 1089541)) (node (lf 10773132750418740527108) (lf 864785696924631084) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575395639430) (lf 1130538755796418572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753462198504) (lf 82472499068936) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 756688309946753158) (lf 810742501865848876) (lf 9445804936808404729936) (lf 756688309946753158)) (node (lf 90673421238059478307651596) (lf 1144001175227007006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704470319301) (lf 1071941933532561430) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056427) (lf 9445795890026731372552) (lf 2056427) (lf 2056427))) (node (node (lf 26939175837705) (lf 6420151563962208682000) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424645268) (lf 1144026467081895980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114587351) (lf 1130522264866586662) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 135249863294996) (lf 3522847) (lf 3522847))) (node (node (lf 14429642899) (lf 864776900563173400) (lf 14429642899) (lf 14429642899)) (node (lf 12953559221) (lf 698134917183275016) (lf 12953559221) (lf 12953559221)) (node (lf 7986798631) (lf 1062958374113345606) (lf 7986798631) (lf 7986798631)) (node (lf 3309923) (lf 13959299120) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074117765) (lf 13691543708) (lf 7305793459875714990136) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 963875883843240000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 972862741193359374) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662549) (lf 129751499767816) (lf 16443662549) (lf 16443662549))) (node (node (lf 112709673787531) (lf 107214061240366) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 123156846411820) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1540295949653041222) (lf 13959913552) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 8658083905) (lf 134149814779916) (lf 8658083905) (lf 8658083905))) (node (node (lf 114358941237388) (lf 918821195066097680) (lf 114358941237388) (lf 114358941237388)) (node (lf 171527639564312) (lf 963882482120966190) (lf 171527639564312) (lf 171527639564312)) (node (lf 942183) (lf 138001997414448) (lf 942183) (lf 942183)) (node (lf 3506479) (lf 118757322850326) (lf 3506479) (lf 3506479))) (node (node (lf 48932092846089) (lf 116559508078616) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575583) (lf 1130504670667014152) (lf 12953575583) (lf 12953575583)) (node (lf 1621353597059760200) (lf 1130534362313244752) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3195253) (lf 108864805060676) (lf 3195253) (lf 3195253)))) (node (node (node (lf 9597689991) (lf 864780749256523806) (lf 8707800059272789360708) (lf 9597689991)) (node (lf 92919941079177) (lf 783718704742776862) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 1130494775867523092) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023655) (lf 7674674271766769500168) (lf 2023655) (lf 2023655))) (node (node (lf 7527046286980976582794) (lf 963877535526600768) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 123158188589120) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 747687708499165220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 114358739402766) (lf 3260675) (lf 3260675))) (node (node (lf 99516339626131) (lf 954857688666570768) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622761) (lf 123159530864692) (lf 12416622761) (lf 12416622761)) (node (lf 8929278100447367282850) (lf 891813891691561016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 7674737329858134196246) (lf 3440961) (lf 3440961))) (node (node (lf 972878684850651272) (lf 9371810764144247308312) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115624304824) (lf 1107970729612066824) (lf 106115624304824) (lf 106115624304824)) (node (lf 9224444023324234301610) (lf 1062977065811017832) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506559) (lf 127557308317776) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 963859940119330832) (lf 9445615761434799013924) (lf 1335429)) (node (lf 999903581552459918) (lf 94569275555884) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276964839618) (lf 1130517865075179532) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1144045712696983726) (lf 7305550239107557474312) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9740205143287027277828) (lf 13087604808) (lf 9445705852119044259910) (lf 9740205143287027277828)) (node (lf 11745452171) (lf 9371729702649489375262) (lf 11745452171) (lf 11745452171)) (node (lf 14027432081) (lf 85222217875478) (lf 14027432081) (lf 14027432081)) (node (lf 16443449529) (lf 8781587002582412951560) (lf 16443449529) (lf 16443449529))) (node (node (lf 711647915559436422) (lf 117661971955779) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573461) (lf 1008905284120641580) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 1130538757407031332) (lf 1827019) (lf 1827019)) (node (lf 3490065) (lf 7674521155976508391444) (lf 3490065) (lf 3490065))) (node (node (lf 47830836387863) (lf 123154966577168) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056371) (lf 123159664312392) (lf 2056371) (lf 2056371)) (node (lf 16443547813) (lf 1098986071620747332) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 134151425392676) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 1143997876692082712) (lf 936856480001851440) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 963864888726962220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 10403037198) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753327947984) (lf 8559964864919107715080) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 13624254603) (lf 94568939323436) (lf 8781713147352444665944) (lf 13624254603)) (node (lf 1062952877763674276) (lf 123159530684446) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771093) (lf 11007123492) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089087) (lf 81373255860236) (lf 2089087) (lf 2089087))) (node (node (lf 10035244958226898321416) (lf 1008889889078575120) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16577405095) (lf 1144037462198173740) (lf 16577405095) (lf 16577405095)) (node (lf 123710025179345) (lf 1130533259983028262) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260709) (lf 8560181044298291658772) (lf 3260709) (lf 3260709))) (node (node (lf 14429642887) (lf 123155772538904) (lf 14429642887) (lf 14429642887)) (node (lf 12685058205) (lf 698139315229851656) (lf 12685058205) (lf 12685058205)) (node (lf 15638257863) (lf 1098987171132375110) (lf 15638257863) (lf 15638257863)) (node (lf 3228009) (lf 16375513136) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221798021) (lf 14228357187) (lf 8560181064089500958776) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 117658213859400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 1062934733740933134) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443416757) (lf 8707601867903835865096) (lf 16443416757) (lf 16443416757))) (node (node (lf 95117487743109) (lf 1144009971319988270) (lf 95117487743109) (lf 95117487743109)) (node (lf 855780147877691534) (lf 95668786495534) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881991) (lf 15570526312) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249067201) (lf 9445669791436188024844) (lf 17249067201) (lf 17249067201))) (node (node (lf 1543675923) (lf 774711504548495376) (lf 1543675923) (lf 1543675923)) (node (lf 12416622761) (lf 1008923975952810030) (lf 12416622761) (lf 12416622761)) (node (lf 1925349) (lf 138003205521456) (lf 1925349) (lf 1925349)) (node (lf 3309873) (lf 140747555733526) (lf 3309873) (lf 3309873))) (node (node (lf 119307280507029) (lf 918828892184477720) (lf 119307280507029) (lf 119307280507029)) (node (lf 2089151) (lf 1130512367248523272) (lf 2089151) (lf 2089151)) (node (lf 1908967) (lf 1130538760359821392) (lf 1908967) (lf 1908967)) (node (lf 3252619) (lf 129755526299716) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 116559172583454) (lf 9445669822222513602628) (lf 10134610055)) (node (lf 128104447402121) (lf 123156577894430) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963875027697804) (lf 891797948303196180) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114783959) (lf 7969876220142187741192) (lf 17114783959) (lf 17114783959))) (node (node (lf 1140973579) (lf 13691543624) (lf 1140973579) (lf 1140973579)) (node (lf 16308936883) (lf 15033761864) (lf 16308936883) (lf 16308936883)) (node (lf 48934106505241) (lf 828752501791981604) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 130851414065166) (lf 3449251) (lf 3449251))) (node (node (lf 99516339658901) (lf 783705504831881232) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416524441) (lf 116561118036032) (lf 12416524441) (lf 12416524441)) (node (lf 7047258181) (lf 1130522266074546232) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 8560226081394077073430) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 1143997876692123672) (lf 1269899) (lf 1269899)) (node (lf 140750441922744) (lf 698139315498287116) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726093) (lf 1099005862830047336) (lf 15906726093) (lf 15906726093)) (node (lf 878285499884830736) (lf 140751448047696) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1335431) (lf 1144003925214478352) (lf 9076770951952484466724) (lf 1335431)) (node (lf 352291) (lf 11275567176) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 1130531059214909452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248936169) (lf 9445372551661757775880) (lf 17248936169) (lf 17248936169))) (node (node (lf 84122371432581) (lf 15033761827) (lf 9445795924111591833670) (lf 84122371432581)) (node (lf 59926403964965) (lf 9371756724247253647390) (lf 59926403964965) (lf 59926403964965)) (node (lf 16309199059) (lf 1130512368188047382) (lf 16309199059) (lf 16309199059)) (node (lf 15638143161) (lf 8560262102494514708488) (lf 15638143161) (lf 15638143161))) (node (node (lf 783713206178758790) (lf 123159664312355) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 1008911881190506540) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 1130504672680280102) (lf 2056403) (lf 2056403)) (node (lf 3277079) (lf 101165002326036) (lf 3277079) (lf 3277079))) (node (node (lf 118207768879251) (lf 1144026465202847760) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 15034122444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449944167) (lf 1153029267149291588) (lf 7449944167) (lf 7449944167)) (node (lf 3473751) (lf 101166210285606) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483200005) (lf 11275624604) (lf 936857579513495600) (lf 2483200005)) (node (lf 99517145063557) (lf 112161864253486) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745223) (lf 747682759824424974) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577896691) (lf 91268592222216) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 123156846370860) (lf 9445831962804215513176) (lf 1155085)) (node (lf 1062952877763625100) (lf 1144037461258649630) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098997070630109332) (lf 1269808) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1720445434923434046) (lf 91268860657676) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 10035389090457605734408) (lf 963856091828633616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 855785096216887446) (lf 9371756733043346669614) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1153045214564909264) (lf 1130537658029604902) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 8707836061681529323540) (lf 3211559) (lf 3211559))) (node (node (lf 31337759301653) (lf 7895918115857467949080) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 16845438984) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 1153059506604736582) (lf 16040911015) (lf 16040911015)) (node (lf 3195245) (lf 108863999754296) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617319431) (lf 15033983132) (lf 7969885260326791331908) (lf 2617319431)) (node (lf 127005338443943) (lf 117661435658326) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053954476615417994) (lf 1107970730014720014) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1684415537856004198) (lf 9445480638052814864392) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 112711552868493) (lf 123158390014004) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664227982) (lf 1144009974139043886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 15973179502) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105569) (lf 81373390077966) (lf 2105569) (lf 2105569))) (node (node (lf 14161207443) (lf 112161461501968) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 954868686198931508) (lf 12953526425) (lf 12953526425)) (node (lf 1925351) (lf 138004547862576) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 972859988790083606) (lf 3277113) (lf 3277113))) (node (node (lf 119307280490633) (lf 783709902878392344) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 1130522262853320712) (lf 1581121) (lf 1581121)) (node (lf 15638241449) (lf 1130531064315183192) (lf 15638241449) (lf 15638241449)) (node (lf 3187075) (lf 118760544075846) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 1144003926154002462) (lf 8707908145663846449220) (lf 13355901063)) (node (lf 128105521160329) (lf 774706002158518302) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436399631) (lf 1130522263658627092) (lf 5436399631) (lf 5436399631)) (node (lf 16577896633) (lf 9076680864566774104072) (lf 16577896633) (lf 16577896633))) (node (node (lf 3154255887) (lf 14228676680) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 15034122408) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 891802896575283236) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178761) (lf 972855590743572494) (lf 3178761) (lf 3178761))) (node (node (lf 117110136316053) (lf 1008901983706660880) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371881738282) (lf 116561924325440) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7315693605) (lf 891820488761327684) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 8707836062781040951318) (lf 3260741) (lf 3260741))) (node (node (lf 103364630364300) (lf 963886878691082264) (lf 103364630364300) (lf 103364630364300)) (node (lf 581699) (lf 738675560435449868) (lf 581699) (lf 581699)) (node (lf 15906480301) (lf 1071986464089030764) (lf 15906480301) (lf 15906480301)) (node (lf 92369916657680) (lf 140751984918616) (lf 92369916657680) (lf 92369916657680)))))) (node (node (node (node (node (lf 155653) (lf 864780748316999696) (lf 135255768875116) (lf 155653)) (node (lf 157234323775510) (lf 92369581211678) (lf 157234323775510) (lf 157234323775510)) (node (lf 1613893) (lf 137998104920076) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 1108016360619688046) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 40133852209157) (lf 95668787241006) (lf 8707800060372300988486) (lf 40133852209157)) (node (lf 1044936279962468488) (lf 6641611579735509680158) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1504262754050555918) (lf 1130537656821645332) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16577798329) (lf 8707754990291166740488) (lf 16577798329) (lf 16577798329))) (node (node (lf 96216999387275) (lf 14228750499) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 918829993038299180) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384921) (lf 1130531060825522212) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 8560181040999756775438) (lf 3326217) (lf 3326217))) (node (node (lf 7822122132367603810436) (lf 9371756716550672252944) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056381) (lf 9371909865326282195008) (lf 2056381) (lf 2056381)) (node (lf 16443580645) (lf 1130522266879852612) (lf 16443580645) (lf 16443580645)) (node (lf 3260743) (lf 11006246948) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 774708756306296856) (lf 9445669805729839185958) (lf 1335443)) (node (lf 1466531) (lf 139649252294782) (lf 1466531) (lf 1466531)) (node (lf 117661100425350) (lf 1098963530625744908) (lf 117661100425350) (lf 117661100425350)) (node (lf 17248919761) (lf 8559955857719852957704) (lf 17248919761) (lf 17248919761))) (node (node (lf 684626317392527492) (lf 783720904101576748) (lf 8707908152260916215888) (lf 684626317392527492)) (node (lf 59926403915789) (lf 112160789823518) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 1044920335768289302) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153055660596461752) (lf 9445777875628221857800) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 26939175854089) (lf 139653010145347) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 116561924161580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101321431) (lf 936839992360697894) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 127553281785876) (lf 3440927) (lf 3440927))) (node (node (lf 14429659287) (lf 1144037460319125520) (lf 14429659287) (lf 14429659287)) (node (lf 4094074925) (lf 123159665344598) (lf 4094074925) (lf 4094074925)) (node (lf 7449927751) (lf 1130522267014070342) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 12348489776) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 105564056289344) (lf 1044953867785797680) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 123157383184436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 1130512367651176462) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679221) (lf 114358336749576) (lf 7852679221) (lf 7852679221))) (node (node (lf 1206988890464952324) (lf 864786796906020910) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 61026049777679) (lf 112161730134060) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 16845930564) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099197104318) (lf 114358605185036) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 79724123619464) (lf 6641539514444890226704) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989973884518550) (lf 112161863565358) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 843877) (lf 107762541953072) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 107762206408726) (lf 3391789) (lf 3391789))) (node (node (lf 31337759285257) (lf 864783497632940056) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 85221278351368) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 1062963871671484496) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 134152767569976) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 774708756708950046) (lf 9445624786226239815748) (lf 2617434119)) (node (lf 15503581351) (lf 1144031963566293078) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871693) (lf 738675560972320788) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114783975) (lf 1152996279987863560) (lf 17114783975) (lf 17114783975))) (node (node (lf 6346382602072256233604) (lf 116561118781504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 112163072311360) (lf 35737416605713) (lf 35737416605713)) (node (lf 9076798002144061571270) (lf 16846340214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 101164599672846) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657363) (lf 6641602564839673528336) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 123157382496308) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925315) (lf 140754333728816) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850667668) (lf 918839887300919320) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806492703664705601584) (lf 1071941932593037320) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906726091) (lf 1130538760896692312) (lf 15906726091) (lf 15906726091)) (node (lf 3359103) (lf 135253218738246) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 112159850258448) (lf 135256305746036) (lf 1106053)) (node (lf 855771350710796430) (lf 116558837022750) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1459221259480481796) (lf 891797947766325260) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 17114718439) (lf 9445363544462503018504) (lf 17114718439) (lf 17114718439))) (node (node (lf 9740205138888510980100) (lf 105564391891008) (lf 9445669823322025230406) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 954858789117739038) (lf 11745468587) (lf 11745468587)) (node (lf 184723389874192) (lf 738675561106538518) (lf 184723389874192) (lf 184723389874192)) (node (lf 17248985273) (lf 7969930263337716285448) (lf 17248985273) (lf 17248985273))) (node (node (lf 96217938911371) (lf 15034056899) (lf 96217938911371) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 810742495758942252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272217) (lf 1130534359360454692) (lf 15101272217) (lf 15101272217)) (node (lf 3244303) (lf 9445705821332718682126) (lf 3244303) (lf 3244303))) (node (node (lf 7822230220957885309060) (lf 112159850299408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056383) (lf 117661971955784) (lf 2056383) (lf 2056383)) (node (lf 15906676933) (lf 1130533261996294212) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 114360215797796) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 116559172534296) (lf 891813885987192880) (lf 872488965)) (node (lf 10773348927599370608674) (lf 94568469561388) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453701) (lf 698139315632504846) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857723298000) (lf 7231799291609604079624) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 756688309946753156) (lf 810742495423397932) (lf 9445831958406169002064) (lf 756688309946753156)) (node (lf 103915460010125) (lf 116561924046878) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 1130534358420930582) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658002029) (lf 9445804897225986129928) (lf 8658002029) (lf 8658002029))) (node (node (lf 44531361882121) (lf 7084234350616960499728) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416606375) (lf 123159530799148) (lf 12416606375) (lf 12416606375)) (node (lf 14967038111) (lf 1044926383417786406) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 7305739396888977145876) (lf 3178789) (lf 3178789))) (node (node (lf 10671546503) (lf 85772108103704) (lf 10671546503) (lf 10671546503)) (node (lf 12953559213) (lf 1130480481410842632) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 1130533262130511942) (lf 6912794663) (lf 6912794663)) (node (lf 3342691) (lf 14496235568) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221601413) (lf 13691486275) (lf 7674728341350577111096) (lf 13221601413)) (node (lf 1368103) (lf 123158188490816) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1130522263255973902) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443662517) (lf 134149546344456) (lf 16443662517) (lf 16443662517))) (node (node (lf 95118293049483) (lf 112163273687086) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943849737030778894) (lf 1144008874627416108) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1540279456911376406) (lf 16846028880) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 211114890608704) (lf 135249326424076) (lf 211114890608704) (lf 211114890608704))) (node (node (lf 114358941237384) (lf 954849992085061648) (lf 114358941237384) (lf 114358941237384)) (node (lf 171528109367320) (lf 123158993944622) (lf 171528109367320) (lf 171528109367320)) (node (lf 942115) (lf 114359611818032) (lf 942115) (lf 942115)) (node (lf 3178801) (lf 127553416003606) (lf 3178801) (lf 3178801))) (node (node (lf 10330573028832560988168) (lf 963862689435271192) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114341567) (lf 882790748243132424) (lf 17114341567) (lf 17114341567)) (node (lf 1621353597059760200) (lf 1098992668690514000) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3277173) (lf 114362363281476) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10134560903) (lf 878307491057238046) (lf 8781587035567761784900) (lf 10134560903)) (node (lf 128104447402149) (lf 864783498035593246) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 1130504671472320532) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023639) (lf 8560117987306438590472) (lf 2023639) (lf 2023639))) (node (node (lf 7527046286980775231620) (lf 123158188548160) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187603) (lf 13691584584) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061472918) (lf 1130494776941264932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3285391) (lf 118756785979406) (lf 3285391) (lf 3285391))) (node (node (lf 117108525670547) (lf 7895981161854204739600) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 1008923976355463220) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 1130512370469748792) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 7969885235038023893014) (lf 3473729) (lf 3473729))) (node (node (lf 1286299) (lf 112160387170328) (lf 1286299) (lf 1286299)) (node (lf 1153027620231151800) (lf 1130538755527983112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 1130533264412213352) (lf 1941613) (lf 1941613)) (node (lf 3539327) (lf 129756331606096) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 963849490866397200) (lf 7969885242734605287460) (lf 1597573)) (node (lf 8191210140077751713934) (lf 95668787183662) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 954875284410613892) (lf 972862741059141644) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960233) (lf 7674485120582419595272) (lf 16040960233) (lf 16040960233))) (node (node (lf 84122371432583) (lf 13691584675) (lf 8707908146763358076998) (lf 84122371432583)) (node (lf 15772016811) (lf 810734799177547806) (lf 15772016811) (lf 15772016811)) (node (lf 15101206673) (lf 882790749182656534) (lf 15101206673) (lf 15101206673)) (node (lf 17248887001) (lf 9002947931467330224136) (lf 17248887001) (lf 17248887001))) (node (node (lf 783705509597364358) (lf 15034122307) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 9371756731943835041836) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056415) (lf 1153011674963247140) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 90169885884436) (lf 3195157) (lf 3195157))) (node (node (lf 10256777027746147745798) (lf 116561923932176) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1400987) (lf 1144031961552699464) (lf 1400987) (lf 1400987)) (node (lf 15369543845) (lf 1130537660042870852) (lf 15369543845) (lf 15369543845)) (node (lf 3293521) (lf 135250937036836) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409392645) (lf 1144021517937393688) (lf 972885277557686320) (lf 1409392645)) (node (lf 99517413531813) (lf 123156846313516) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852103) (lf 16845488142) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990771) (lf 8707538817509052563464) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 112161730093100) (lf 9003074076237361938520) (lf 11476787339)) (node (lf 1062944631225090188) (lf 1144030864188882974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470204565) (lf 16845668388) (lf 134704470204565) (lf 134704470204565)) (node (lf 70927023792239) (lf 82472767504396) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10035389073414974177288) (lf 774704907478728720) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16577405079) (lf 7084360467899201519662) (lf 16577405079) (lf 16577405079)) (node (lf 141302345490649) (lf 1071947981182058534) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309861) (lf 7969930269934786052116) (lf 3309861) (lf 3309861))) (node (node (lf 7895918115861830975622) (lf 1144000077460652056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12684992669) (lf 1130484879457419272) (lf 12684992669) (lf 12684992669)) (node (lf 15638257831) (lf 1130537660177088582) (lf 15638257831) (lf 15638257831)) (node (lf 3260777) (lf 16509747248) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1105927) (lf 117658213859395) (lf 8560226100085774745656) (lf 1105927)) (node (lf 1324114368157466630) (lf 15033663560) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99135164195684672269221896) (lf 1130533258372415502) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1103514964915290292) (lf 9445471630853560107016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 112709673787525) (lf 864790095440904244) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176664260774) (lf 112161864351790) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 16846225512) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249067233) (lf 8707836057283482812428) (lf 17249067233) (lf 17249067233))) (node (node (lf 10134659219) (lf 783718703803252752) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 9371909855430677545006) (lf 12416622745) (lf 12416622745)) (node (lf 1990885) (lf 127553751547952) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 7305649325995941199894) (lf 3391797) (lf 3391797))) (node (node (lf 101715094462601) (lf 7895981166252251250712) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226783) (lf 936833943771676680) (lf 12819226783) (lf 12819226783)) (node (lf 15638257833) (lf 1153035864219058256) (lf 15638257833) (lf 15638257833)) (node (lf 3277175) (lf 135253084520516) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11208351879) (lf 116558836293662) (lf 8560262135479863541828) (lf 11208351879)) (node (lf 101716168319113) (lf 6420241643651337650206) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062962225558880396) (lf 1130512368053829652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249001717) (lf 8560172030501967134728) (lf 17249001717) (lf 17249001717))) (node (node (lf 1140973575) (lf 13690798147) (lf 1140973575) (lf 1140973575)) (node (lf 1466515) (lf 139649252048968) (lf 1466515) (lf 1466515)) (node (lf 189121973370952) (lf 1130504672546062372) (lf 189121973370952) (lf 189121973370952)) (node (lf 3482023) (lf 134149948997646) (lf 3482023) (lf 3482023))) (node (node (lf 117108525703317) (lf 918829991159250960) (lf 117108525703317) (lf 117108525703317)) (node (lf 516157) (lf 963875879145504832) (lf 516157) (lf 516157)) (node (lf 7047258149) (lf 1130533261190987832) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 8707800033984021921814) (lf 3178821) (lf 3178821))) (node (node (lf 103914386137229) (lf 963882480644571160) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906360) (lf 698140415009931276) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906726061) (lf 1130537662458789992) (lf 15906726061) (lf 15906726061)) (node (lf 89620667826192) (lf 127557845188696) (lf 89620667826192) (lf 89620667826192))))) (node (node (node (node (lf 1597575) (lf 89620667891736) (lf 9445705833427346587684) (lf 1597575)) (node (lf 417827) (lf 13691584668) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1062934733606715404) (lf 1630279) (lf 1630279)) (node (lf 16040927441) (lf 81372987424776) (lf 16040927441) (lf 16040927441))) (node (node (lf 92918464454789) (lf 15033761955) (lf 9445804931310846591046) (lf 92918464454789)) (node (lf 59926403964941) (lf 918839887703572510) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 936833944711200790) (lf 14295916691) (lf 14295916691)) (node (lf 1153056760913526968) (lf 8707836055084459556872) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1187857) (lf 123159664312387) (lf 1187857) (lf 1187857)) (node (lf 134702859460757) (lf 9371810775139363586092) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728667) (lf 882796796832153638) (lf 1728667) (lf 1728667)) (node (lf 3326231) (lf 107762072190996) (lf 3326231) (lf 3326231))) (node (node (lf 87421443301511) (lf 123159530569744) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548349) (lf 139652205478014) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 1153059506470518852) (lf 7986815079) (lf 7986815079)) (node (lf 3539287) (lf 108862791794726) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630683653) (lf 94568940011564) (lf 972886377069330480) (lf 4630683653)) (node (lf 125906229469349) (lf 963865988238589998) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166964745) (lf 1130494775464869902) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662547) (lf 9127198728) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740152582155) (lf 123156845584428) (lf 9003074085033454960744) (lf 24740152582155)) (node (lf 1433647) (lf 783720904437121068) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 2056240) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563640382) (lf 9395634188) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 79724190736521) (lf 123155772473360) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287270054) (lf 918839888777314350) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709958062288) (lf 1107976778201088038) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227943) (lf 9445705824631253565460) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346069) (lf 1008893188150378520) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592287) (lf 738675560167014408) (lf 4362592287) (lf 4362592287)) (node (lf 16577781959) (lf 972891879123910736) (lf 16577781959) (lf 16577781959)) (node (lf 3244397) (lf 114361557975096) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 139648916750462) (lf 8560181070686570725444) (lf 4764803079)) (node (lf 11342766215) (lf 15034056860) (lf 11342766215) (lf 11342766215)) (node (lf 114912724082885) (lf 1153059502846640142) (lf 114912724082885) (lf 114912724082885)) (node (lf 1684411689229664342) (lf 882780298319101960) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 95118293049477) (lf 1144013272338382900) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 98967321378868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164759) (lf 16846274670) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105537) (lf 9445408583757311688718) (lf 2105537) (lf 2105537))) (node (node (lf 7748434236364146507923) (lf 116559508013072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581241) (lf 1008911881727377460) (lf 1581241) (lf 1581241)) (node (lf 1990887) (lf 130852286480432) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 7305739397988488773654) (lf 3359035) (lf 3359035))) (node (node (lf 119309428007061) (lf 918829991696121880) (lf 119309428007061) (lf 119309428007061)) (node (lf 70922862534705) (lf 1044920334828765192) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638241449) (lf 1130533263338471512) (lf 15638241449) (lf 15638241449)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 1144001175226966046) (lf 9445777908613570691140) (lf 13356032135)) (node (lf 828755251310133384) (lf 954857689606094878) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449747471) (lf 1044920335634071572) (lf 7449747471) (lf 7449747471)) (node (lf 17249001705) (lf 9445615746041636225032) (lf 17249001705) (lf 17249001705))) (node (node (lf 25840603750407) (lf 15032975427) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638579237) (lf 123159664984150) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384981) (lf 1130512369127571492) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 7305793436785970806798) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626117) (lf 7084360451406527102992) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 963882483328925760) (lf 1564861) (lf 1564861)) (node (lf 7852564549) (lf 1130512371275055172) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 9445705825730765193238) (lf 3293509) (lf 3293509))) (node (node (lf 846763051944411276) (lf 123159530635288) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 1130493675819008012) (lf 1614019) (lf 1614019)) (node (lf 1067481769849749676) (lf 1130534364192292972) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 774708755769425936) (lf 129757942218856) (lf 774708755769425936) (lf 774708755769425936)))))) (node (node (node (node (node (lf 90119) (lf 878307490117713936) (lf 140753327095916) (lf 90119)) (node (lf 157234323775502) (lf 774706007795662878) (lf 157234323775502) (lf 157234323775502)) (node (lf 1459221259681833026) (lf 828747552983023628) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8523735087) (lf 1130538762373087342) (lf 8523735087) (lf 8523735087))) (node (node (lf 40133852274697) (lf 95668786454574) (lf 8781587036667273412678) (lf 40133852274697)) (node (lf 1044936279962452104) (lf 7084333437505344225310) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 183625824387086) (lf 1130538756333289492) (lf 183625824387086) (lf 183625824387086)) (node (lf 16577667257) (lf 9002902895471056437256) (lf 16577667257) (lf 16577667257))) (node (node (lf 87420906365063) (lf 14228750403) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 7895990184446622285868) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272277) (lf 1062939682415673380) (lf 15101272277) (lf 15101272277)) (node (lf 3195149) (lf 9445669792535699652622) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957885309074) (lf 918839886764048400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 1144037463540351040) (lf 1564851) (lf 1564851)) (node (lf 15638241477) (lf 1044942876092203076) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 101166076067876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 878307490654584856) (lf 8707836071577133973542) (lf 1597587)) (node (lf 1351717) (lf 783720903631814700) (lf 1351717) (lf 1351717)) (node (lf 126457193447558) (lf 1130537656284774412) (lf 126457193447558) (lf 126457193447558)) (node (lf 17248886993) (lf 8707529810309797806088) (lf 17248886993) (lf 17248886993))) (node (node (lf 756683911430455428) (lf 783720897659125804) (lf 9076843033735778336848) (lf 756683911430455428)) (node (lf 90671650296583557193433100) (lf 963857187447832606) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119311307530437) (lf 1130531059885998102) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089211) (lf 8781713103371979554824) (lf 2089211) (lf 2089211))) (node (node (lf 44531361898505) (lf 139653010710654) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 963882481986748460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114603743) (lf 1130517866820010022) (lf 17114603743) (lf 17114603743)) (node (lf 3473695) (lf 129752305074196) (lf 3473695) (lf 3473695))) (node (node (lf 10671546515) (lf 92369446961176) (lf 10671546515) (lf 10671546515)) (node (lf 499765) (lf 139653010849918) (lf 499765) (lf 499765)) (node (lf 7449927719) (lf 1044943975603830854) (lf 7449927719) (lf 7449927719)) (node (lf 3162467) (lf 13153894448) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221568645) (lf 107215269888064) (lf 1108004263508508720) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 105563585839168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745221) (lf 936833944174329870) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564533) (lf 118756383326216) (lf 7852564533) (lf 7852564533))) (node (node (lf 86321394720907) (lf 878307492130979886) (lf 86321394720907) (lf 86321394720907)) (node (lf 91276186993368266130636814) (lf 116559776645164) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426915254295) (lf 13288824902) (lf 65426915254295) (lf 65426915254295)) (node (lf 9408965512754617893054) (lf 118756651761676) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 936828446616682632) (lf 7084261372214724771856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515577) (lf 963865983540854830) (lf 1515577) (lf 1515577)) (node (lf 827427) (lf 138001863180336) (lf 827427) (lf 827427)) (node (lf 3359023) (lf 108861718052886) (lf 3359023) (lf 3359023))) (node (node (lf 48929945329673) (lf 92369177870360) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 137997836484616) (lf 1581247) (lf 1581247)) (node (lf 1621353597059760200) (lf 1130533262801600592) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3482023) (lf 135252279214136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 783715955963707422) (lf 7969930296323065118788) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 139653010391166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 1130493676355878932) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114783959) (lf 7231952413996934955016) (lf 17114783959) (lf 17114783959))) (node (node (lf 7526974222789667537028) (lf 116561117995072) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369121227842879504) (lf 116561118822464) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8191327264458147414166) (lf 17181139072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 107761669537806) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190675) (lf 774698305577123856) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 1144013269854912564) (lf 12953526453) (lf 12953526453)) (node (lf 1925283) (lf 882806692436803640) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 7674728322658879438870) (lf 3375425) (lf 3375425))) (node (node (lf 7969822186296669536392) (lf 7896071238244798824472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11806492703664705568816) (lf 1130534357481406472) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040943819) (lf 1153040262265569368) (lf 16040943819) (lf 16040943819)) (node (lf 3383707) (lf 140750776959046) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 112163273441296) (lf 140753863966836) (lf 1138821)) (node (lf 999886538786652302) (lf 963857192145567774) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 1130512367516958732) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911023) (lf 78074452492296) (lf 16040911023) (lf 16040911023))) (node (node (lf 9740205143286557491204) (lf 107215269986368) (lf 8560262136579375169606) (lf 9740205143286557491204)) (node (lf 11611234443) (lf 7895990176750040891422) (lf 11611234443) (lf 11611234443)) (node (lf 15101206733) (lf 1130493676490096662) (lf 15101206733) (lf 15101206733)) (node (lf 16443580633) (lf 8560226073697495678984) (lf 16443580633) (lf 16443580633))) (node (node (lf 96217938911367) (lf 139651667968067) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 954862088592195628) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1008925627905638552) (lf 1098968479434702884) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3375377) (lf 8707908115977032499214) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 116557896810512) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 15034122312) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 1071964473856475204) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 127554355527716) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409359877) (lf 116558433640472) (lf 1044936275599491120) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 112161730035756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 698140415144149006) (lf 48933166964805) (lf 48933166964805)) (node (lf 140753462198480) (lf 7305586267904576503816) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1006739467) (lf 864785697394393132) (lf 8707908156658962727000) (lf 1006739467)) (node (lf 130303739076749) (lf 963882481047224350) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 1130537656955863062) (lf 134704738771141) (lf 134704738771141)) (node (lf 1056885) (lf 9445831918823750402056) (lf 1056885) (lf 1056885))) (node (node (lf 44533509398541) (lf 684626313029550096) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819308711) (lf 1008923975818592300) (lf 12819308711) (lf 12819308711)) (node (lf 17114587295) (lf 1130531060959739942) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 7674674278363839266836) (lf 3195173) (lf 3195173))) (node (node (lf 118208171532423) (lf 112160656261144) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 698136016694919176) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 1071965573368102982) (lf 16040927463) (lf 16040927463)) (node (lf 3178857) (lf 15570108464) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074183301) (lf 13691805852) (lf 8560172056890246201400) (lf 11074183301)) (node (lf 1324083581831888902) (lf 13691486280) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 48933703852041) (lf 1044920335231418382) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547861) (lf 135249057988616) (lf 16443547861) (lf 16443547861))) (node (node (lf 112710479093899) (lf 123156979802158) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971431) (lf 810743601713020974) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748167) (lf 14496784472) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105599) (lf 7674584201973245181964) (lf 2105599) (lf 2105599))) (node (node (lf 114358941221000) (lf 7895918111459421437968) (lf 114358941221000) (lf 114358941221000)) (node (lf 1405158271937314840) (lf 123159530815534) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 106994141370981130044981282) (lf 138002668585008) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 129752439291926) (lf 3211569) (lf 3211569))) (node (node (lf 10330573028832560971784) (lf 123156577845272) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564847) (lf 1130511267736879112) (lf 1564847) (lf 1564847)) (node (lf 197919140266056) (lf 1130537660848177232) (lf 197919140266056) (lf 197919140266056)) (node (lf 3162487) (lf 118760409858116) (lf 3162487) (lf 3162487)))) (node (node (node (lf 11208302727) (lf 107212987498526) (lf 9002947964452679057476) (lf 11208302727)) (node (lf 101716168335497) (lf 92369580523550) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062963875027697860) (lf 882790749048438804) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114783987) (lf 7305793433487435923464) (lf 17114783987) (lf 17114783987))) (node (node (lf 7527046286980976582788) (lf 123158187761728) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482931) (lf 14228455496) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 90170355744804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 127552879132686) (lf 3293443) (lf 3293443))) (node (node (lf 117110136283283) (lf 1008900884195016720) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526441) (lf 1144037462735044660) (lf 12953526441) (lf 12953526441)) (node (lf 7315726437) (lf 936849887965347896) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 8560181045397803286550) (lf 3506497) (lf 3506497))) (node (node (lf 1302683) (lf 963853888912949272) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151800) (lf 1153059502443986952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693613) (lf 1071984265065775208) (lf 7315693613) (lf 7315693613)) (node (lf 3178881) (lf 130855843250256) (lf 3178881) (lf 3178881))))) (node (node (node (node (lf 1138823) (lf 123154966536208) (lf 9076689887159191650340) (lf 1138823)) (node (lf 303139) (lf 98967322066996) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 1130522263121756172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17248936173) (lf 7969633025762309292040) (lf 17248936173) (lf 17248936173))) (node (node (lf 92918464454791) (lf 117659019796566) (lf 9076843028238220197958) (lf 92918464454791)) (node (lf 1417261) (lf 918833290633707550) (lf 1417261) (lf 1417261)) (node (lf 123159329734800) (lf 1130511268676403222) (lf 123159329734800) (lf 123159329734800)) (node (lf 17248886969) (lf 9076734907762302648328) (lf 17248886969) (lf 17248886969))) (node (node (lf 783713206245908618) (lf 15034122435) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973625493) (lf 918839888643096620) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826971) (lf 91269867372582) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 91269397528596) (lf 3277077) (lf 3277077))) (node (node (lf 87421443301523) (lf 963882480107700240) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056363) (lf 139653010145352) (lf 2056363) (lf 2056363)) (node (lf 9003074085041038983332) (lf 1107993270875504708) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359063) (lf 140748495257636) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 89620802142238) (lf 1044942872669356080) (lf 2483134469)) (node (lf 95119098552453) (lf 1144008873822109740) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874311) (lf 738675560569667598) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986913395) (lf 9445408580458776805384) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 112163273670700) (lf 9445795934007196483672) (lf 13624270987)) (node (lf 1062952877763674252) (lf 1008923974879068190) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098997070630109380) (lf 11141341222) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093889002893308969022) (lf 7969669056758351577100) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 10035389090457605750796) (lf 85771571232784) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12013854871) (lf 810743595270570030) (lf 12013854871) (lf 12013854871)) (node (lf 141302345490641) (lf 1130534359494672422) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326245) (lf 8560226080294565445652) (lf 3326245) (lf 3326245))) (node (node (lf 1253401) (lf 711652308840333336) (lf 1253401) (lf 1253401)) (node (lf 864795044384964764) (lf 698140414741495816) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16577847527) (lf 1130538759688732742) (lf 16577847527) (lf 16577847527)) (node (lf 3309929) (lf 17180917808) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1006706695) (lf 15033720988) (lf 9445669815625443835960) (lf 1006706695)) (node (lf 11745435815) (lf 139648446742600) (lf 11745435815) (lf 11745435815)) (node (lf 15772262603) (lf 1071941932995690510) (lf 15772262603) (lf 15772262603)) (node (lf 2023543) (lf 8707610875103090622472) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 116560313475124) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071952929991475342) (lf 963865989043896366) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 15838961772) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249067201) (lf 9445705820233207054348) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013707411) (lf 864783497096069136) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 1144037462332391470) (lf 1515701) (lf 1515701)) (node (lf 1876163) (lf 138004279394352) (lf 1876163) (lf 1876163)) (node (lf 3178809) (lf 7969732112650693017622) (lf 3178809) (lf 3178809))) (node (node (lf 119307280507017) (lf 1008900884731887640) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325167) (lf 1130517864806744072) (lf 17114325167) (lf 17114325167)) (node (lf 15638257833) (lf 1153059507275825232) (lf 15638257833) (lf 15638257833)) (node (lf 3342711) (lf 140750642741316) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13355835527) (lf 963857187447791646) (lf 8707836088069808390212) (lf 13355835527)) (node (lf 128105521160357) (lf 6641602572536254922782) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062963875027648652) (lf 936833944576983060) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577896681) (lf 8707745983091911983112) (lf 16577896681) (lf 16577896681))) (node (node (lf 25840603766799) (lf 13691805768) (lf 25840603766799) (lf 25840603766799)) (node (lf 1990835) (lf 117661435756630) (lf 1990835) (lf 1990835)) (node (lf 1549287205854838808) (lf 882795697320525860) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3514795) (lf 135249460641806) (lf 3514795) (lf 3514795))) (node (node (lf 99516071190661) (lf 954858788178214928) (lf 99516071190661) (lf 99516071190661)) (node (lf 499763) (lf 123158187802688) (lf 499763) (lf 499763)) (node (lf 7852630117) (lf 1130537659237564472) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 9445669796933746163734) (lf 3195205) (lf 3195205))) (node (node (lf 86321998758028) (lf 123158993764376) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 10403020812) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 1108013062084804712) (lf 15906676941) (lf 15906676941)) (node (lf 734173610343907344) (lf 129756868477016) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1204363) (lf 85772108062744) (lf 8707908128071660404772) (lf 1204363)) (node (lf 1351843) (lf 14228455580) (lf 1351843) (lf 1351843)) (node (lf 5839069255) (lf 1130533258238197772) (lf 5839069255) (lf 5839069255)) (node (lf 17248936145) (lf 7231790284410349322248) (lf 17248936145) (lf 17248936145))) (node (node (lf 92919001325701) (lf 15033761859) (lf 8560262142076933308496) (lf 92919001325701)) (node (lf 26941055082509) (lf 954868684722536478) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309215443) (lf 1130517865746268182) (lf 16309215443) (lf 16309215443)) (node (lf 1153056760913395896) (lf 9445705818034183798792) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 9346855575561) (lf 1144031961552699459) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 112161729347628) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 1130511269750145062) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 108861583835156) (lf 3424537) (lf 3424537))) (node (node (lf 10671562903) (lf 1144030863249358864) (lf 10671562903) (lf 10671562903)) (node (lf 4362575925) (lf 123159665279062) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 936857584546742342) (lf 7047274567) (lf 7047274567)) (node (lf 3211609) (lf 134151559610406) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630814725) (lf 95668451639342) (lf 1044943972181000240) (lf 4630814725)) (node (lf 99517413499013) (lf 123156980531246) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 85221681004558) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880275) (lf 101164197019656) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740152582149) (lf 123158389948460) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941189316623) (lf 810742502201393196) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098997070629994644) (lf 12349300792) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445881521099734106334) (lf 101164465455116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 114908697059469) (lf 756691608480759824) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287270038) (lf 7896071250339426730030) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 140752589668568) (lf 1130538757541249062) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260711) (lf 8707908119275567382548) (lf 3260711) (lf 3260711))) (node (node (lf 31337759301641) (lf 9371657641756916432920) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523358271) (lf 1130493675550572552) (lf 8523358271) (lf 8523358271)) (node (lf 16577781927) (lf 1130522267685158992) (lf 16577781927) (lf 16577781927)) (node (lf 3260781) (lf 118759604551736) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1543626759) (lf 139648446742595) (lf 8707755023276515573828) (lf 1543626759)) (node (lf 15503532199) (lf 117661972529238) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082829) (lf 1130485979774369812) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783987) (lf 891787497708060680) (lf 17114783987) (lf 17114783987))) (node (node (lf 112710479093893) (lf 107215269199936) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622125) (lf 116560313516084) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068487) (lf 16375832692) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248821441) (lf 90169483231246) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 963862688898400272) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 9371810779537410097204) (lf 12416524441) (lf 12416524441)) (node (lf 1892547) (lf 138004682096688) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 7674674279463350894614) (lf 3391803) (lf 3391803))) (node (node (lf 119309428007049) (lf 7895990173451506008088) (lf 119309428007049) (lf 119309428007049)) (node (lf 11806208975238779568176) (lf 1130531058946473992) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908905) (lf 1071975468972752984) (lf 1908905) (lf 1908905)) (node (lf 3375485) (lf 129755660517446) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7305658333200028598407) (lf 1144021518340046878) (lf 9445795923012080205892) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 7895981169550786134046) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449665551) (lf 1130531059751780372) (lf 7449665551) (lf 7449665551)) (node (lf 17249001689) (lf 7674737322161552801800) (lf 17249001689) (lf 17249001689))) (node (node (lf 3154370575) (lf 15033983048) (lf 3154370575) (lf 3154370575)) (node (lf 31339638579221) (lf 139653010489470) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441764505) (lf 972867689868099620) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 7969876223440722624526) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670533) (lf 810727102596153360) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 123158994092096) (lf 1548467) (lf 1548467)) (node (lf 7852564517) (lf 936856485035114564) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 8707908120375079010326) (lf 3342661) (lf 3342661))) (node (node (lf 1302559) (lf 1008923974476415000) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 747682759690207244) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 1099008061853302892) (lf 1957999) (lf 1957999)) (node (lf 774698305241579536) (lf 130857453863016) (lf 774698305241579536) (lf 774698305241579536)))))) (node (node (node (node (node (lf 286739) (lf 89619861930000) (lf 135255903092846) (lf 286739)) (node (lf 1288063580368977934) (lf 86871888166942) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11953940559313576148996) (lf 882790748511567884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114718443) (lf 1153059509289091182) (lf 17114718443) (lf 17114718443))) (node (node (lf 9739988966106397196292) (lf 107214062026798) (lf 9002947965552190685254) (lf 9739988966106397196292)) (node (lf 3154485291) (lf 783713201413275678) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 10403102742) (lf 1712209) (lf 1712209)) (node (lf 17248985321) (lf 9076689871766028861448) (lf 17248985321) (lf 17248985321))) (node (node (lf 96216999387271) (lf 117661435084867) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 1008901985585709100) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622493337) (lf 1130533259848810532) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244301) (lf 8560262105793049591822) (lf 3244301) (lf 3244301))) (node (node (lf 7822230218758660702340) (lf 7896071233846752313360) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 14228750408) (lf 1564843) (lf 1564843)) (node (lf 15638241445) (lf 1130531062973005892) (lf 15638241445) (lf 15638241445)) (node (lf 3342663) (lf 107763145932836) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 112160387129368) (lf 9445705834526858215462) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 810742501396086828) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 1107970729880502284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153052362330144976) (lf 9445399573259522048008) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 756688309476966532) (lf 878297596391964716) (lf 9445777915210640457808) (lf 756688309476966532)) (node (lf 90673421238059478307651620) (lf 123155906101278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307530389) (lf 1130533258909286422) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056435) (lf 9003074032256896827400) (lf 2056435) (lf 2056435))) (node (node (lf 44533509398543) (lf 756688309945827344) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857884217955877012) (lf 123158993928236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321375) (lf 972868789379727398) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 134150351650836) (lf 3490079) (lf 3490079))) (node (node (lf 118208171532435) (lf 774704908015599640) (lf 118208171532435) (lf 118208171532435)) (node (lf 499757) (lf 1144037465016746070) (lf 499757) (lf 499757)) (node (lf 7986798663) (lf 1130531063107223622) (lf 7986798663) (lf 7986798663)) (node (lf 3195235) (lf 13288128560) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10000375941) (lf 13087506504) (lf 1153040260453302320) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 116561118724160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 1130517865209397262) (lf 48933166948361) (lf 48933166948361)) (node (lf 1675403390463279156) (lf 127552476479496) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 95117487743115) (lf 95668450951214) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 963864889532268588) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426780905495) (lf 16845946950) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105473) (lf 127552744914956) (lf 2105473) (lf 2105473))) (node (node (lf 936828446616682632) (lf 711647910793822224) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953542169) (lf 123156979843118) (lf 35737953542169) (lf 35737953542169)) (node (lf 876647) (lf 108862053597232) (lf 876647) (lf 876647)) (node (lf 3457327) (lf 114359276273686) (lf 3457327) (lf 3457327))) (node (node (lf 48932092846101) (lf 112161461567512) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575599) (lf 828747552714588168) (lf 12953575599) (lf 12953575599)) (node (lf 197919140266084) (lf 1071971070926241872) (lf 197919140266084) (lf 197919140266084)) (node (lf 3178869) (lf 140749837434936) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4765048839) (lf 810737553727979550) (lf 8560226106682844512324) (lf 4765048839)) (node (lf 101716168335525) (lf 774711505488019486) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724033677) (lf 747682760227078164) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089207) (lf 7305739390291907379208) (lf 2089207) (lf 2089207))) (node (node (lf 7527046280383705464964) (lf 116561320345664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474381430800) (lf 963875884648546368) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9076798002144061571222) (lf 17181925504) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 108861181181966) (lf 3219847) (lf 3219847))) (node (node (lf 117108257235091) (lf 918828891647606800) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973658265) (lf 123158993993780) (lf 101716973658265) (lf 101716973658265)) (node (lf 1990819) (lf 1130511270958104632) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 8560172038198548529174) (lf 3408193) (lf 3408193))) (node (node (lf 972878684850667656) (lf 1008911879848329240) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11806492703664571351088) (lf 1130537656016338952) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16040943787) (lf 1153059507812696152) (lf 16040943787) (lf 16040943787)) (node (lf 3473791) (lf 118761215164496) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 116559172468752) (lf 140753998184566) (lf 1204357)) (node (lf 999903581552459926) (lf 123155906789406) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 936833944040112140) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718383) (lf 7231763262812585050120) (lf 17114718383) (lf 17114718383))) (node (node (lf 9740205143287027277830) (lf 11275624520) (lf 8707836089169320017990) (lf 9740205143287027277830)) (node (lf 15772000427) (lf 1008901984646184990) (lf 15772000427) (lf 15772000427)) (node (lf 123709085556881) (lf 747682760361295894) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443580601) (lf 8707800026287440527368) (lf 16443580601) (lf 16443580601))) (node (node (lf 6420178585566483398790) (lf 139651668533374) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 7896017206044386557996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 1130537657895387172) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 82473304375316) (lf 3457297) (lf 3457297))) (node (node (lf 17044108140563) (lf 963849490866438160) (lf 17044108140563) (lf 17044108140563)) (node (lf 1466523) (lf 139652204838984) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 1130534361507938372) (lf 16443547845) (lf 16443547845)) (node (lf 3457359) (lf 129753378816036) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483101701) (lf 123155503407128) (lf 891820483057057840) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 116559776546860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 1130485979371716622) (lf 57729259987013) (lf 57729259987013)) (node (lf 140753462165712) (lf 7674521149379438624776) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 9597722763) (lf 878307491996762156) (lf 9445777919608686968920) (lf 9597722763)) (node (lf 846771849111306380) (lf 123158993813534) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307415701) (lf 1153059503383511062) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711438234930479164) (lf 78074720927756) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 44533509398537) (lf 918817896531165200) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416508055) (lf 9371909854331165917228) (lf 12416508055) (lf 12416508055)) (node (lf 1144037465621446814) (lf 1062940781927301158) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227941) (lf 7674737328758622568468) (lf 3227941) (lf 3227941))) (node (node (lf 14429708439) (lf 963856092365504536) (lf 14429708439) (lf 14429708439)) (node (lf 12685058221) (lf 1130481580922486792) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 1130534361642156102) (lf 16577798375) (lf 16577798375)) (node (lf 3211625) (lf 15838576688) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221666949) (lf 14228414620) (lf 7674737348549831868472) (lf 13221666949)) (node (lf 1324114368627269666) (lf 14228357192) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 57729796874249) (lf 1130531059349127182) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547829) (lf 140746616209416) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321394720901) (lf 1144009971319816227) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384938639) (lf 864786797241565230) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 16846094424) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249067233) (lf 9445624755439914237964) (lf 17249067233) (lf 17249067233))) (node (node (lf 1204243) (lf 1008893187613507600) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 1144030865262624814) (lf 12953526453) (lf 12953526453)) (node (lf 1892581) (lf 118757658394672) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 135249997512726) (lf 3244337) (lf 3244337))) (node (node (lf 84122774184073) (lf 1144006674530418712) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564831) (lf 891797947497889800) (lf 1564831) (lf 1564831)) (node (lf 197919140249672) (lf 1107999867945271376) (lf 197919140249672) (lf 197919140249672)) (node (lf 3211639) (lf 127556503011396) (lf 3211639) (lf 3211639)))) (node (node (node (lf 13355786375) (lf 112160789782558) (lf 9076734940747651481668) (lf 13355786375)) (node (lf 128105521160359) (lf 116559508127774) (lf 128105521160359) (lf 128105521160359)) (node (lf 936861435992506508) (lf 1130511268542185492) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577880279) (lf 7674728314962298044424) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 123158390112320) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 117659019165768) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 137999715532836) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657349) (lf 6641611572038928285712) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 112163071524928) (lf 12953526425) (lf 12953526425)) (node (lf 7852597349) (lf 1130517868027969592) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 7969930271034297679894) (lf 3522881) (lf 3522881))) (node (node (lf 1269907) (lf 123155503448088) (lf 1269907) (lf 1269907)) (node (lf 140750441922748) (lf 698136016963354636) (lf 140750441922748) (lf 140750441922748)) (node (lf 1639370194860933164) (lf 1130534363923857512) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 734170311808974864) (lf 135253889826896) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 1204359) (lf 123158389719056) (lf 9445624768634053771300) (lf 1204359)) (node (lf 319523) (lf 105564391833664) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 1044920335097200652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960209) (lf 8559928836122088685576) (lf 16040960209) (lf 16040960209))) (node (node (lf 92919001325703) (lf 117660831776854) (lf 9445777909713082318918) (lf 92919001325703)) (node (lf 24741897609229) (lf 1008905283181117470) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 891797948437413910) (lf 14430150867) (lf 14430150867)) (node (lf 17248755897) (lf 9445669789237164769288) (lf 17248755897) (lf 17248755897))) (node (node (lf 783713206245908614) (lf 139652204838979) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025317) (lf 7896071249239915102252) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 137999849750566) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 9932505108) (lf 3162391) (lf 3162391))) (node (node (lf 10268893331) (lf 123158993698832) (lf 10268893331) (lf 10268893331)) (node (lf 2056347) (lf 117661972922454) (lf 2056347) (lf 2056347)) (node (lf 1892455) (lf 1130538759554515012) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 11140464678) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 86871888125982) (lf 1153029265336860720) (lf 4630618117)) (node (lf 125905692598437) (lf 95667981189166) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453641) (lf 1130493675953225742) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986896947) (lf 90169080578056) (lf 7986896947) (lf 7986896947))) (node (node (lf 7453250302387237781643) (lf 963864889196724268) (lf 9445804941206451241048) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 9371909846634584522782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972894631594852500) (lf 16845684774) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1720445434923499582) (lf 90169349013516) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 10035389090457605750792) (lf 112160656195600) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16577257623) (lf 1008905284254859310) (lf 16577257623) (lf 16577257623)) (node (lf 141302345441489) (lf 1098969578946330662) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 8707800032884510294036) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 918821195602968600) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 10402988040) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 1153030366660919366) (lf 16040911047) (lf 16040911047)) (node (lf 3342697) (lf 107764488110136) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1543577607) (lf 15033663555) (lf 7674737355146901635140) (lf 1543577607)) (node (lf 96218610196615) (lf 14228750492) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 1130534357884059662) (lf 13758980235) (lf 13758980235)) (node (lf 13798732086116386390102) (lf 9002758780282980319240) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 112710479126669) (lf 123157382455348) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176664260750) (lf 123156980629550) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 16846258284) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358772929) (lf 8707908114877520871436) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14161191059) (lf 92368640999440) (lf 14161191059) (lf 14161191059)) (node (lf 12953526441) (lf 918839889179967540) (lf 12953526441) (lf 12953526441)) (node (lf 1876131) (lf 129752774836272) (lf 1876131) (lf 1876131)) (node (lf 3211577) (lf 9076536757075279380502) (lf 3211577) (lf 3211577))) (node (node (lf 101715094446217) (lf 9371720692151699734552) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325151) (lf 972862740790706184) (lf 17114325151) (lf 17114325151)) (node (lf 1908965) (lf 1044953871208480856) (lf 1908965) (lf 1908965)) (node (lf 3449251) (lf 114362497499206) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 123155906060318) (lf 9445705851019532632132) (lf 11208417415)) (node (lf 128104447385737) (lf 7084324430306089467934) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747527) (lf 1130517865612050452) (lf 7449747527) (lf 7449747527)) (node (lf 16577896665) (lf 9002893888271801679880) (lf 16577896665) (lf 16577896665))) (node (node (lf 2080514063) (lf 14228414536) (lf 2080514063) (lf 2080514063)) (node (lf 16308920467) (lf 15034056872) (lf 16308920467) (lf 16308920467)) (node (lf 189121973256216) (lf 1130511269615927332) (lf 189121973256216) (lf 189121973256216)) (node (lf 3547567) (lf 140747018862606) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235077) (lf 7895990169053459496976) (lf 117108257235077) (lf 117108257235077)) (node (lf 417835) (lf 1144019866924679232) (lf 417835) (lf 417835)) (node (lf 7315693637) (lf 1130538758749208632) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 8560262110191096102934) (lf 3227973) (lf 3227973))) (node (node (lf 103364630364308) (lf 1144026465739718680) (lf 103364630364308) (lf 103364630364308)) (node (lf 565315) (lf 16845471756) (lf 565315) (lf 565315)) (node (lf 15906676909) (lf 1153059508886437992) (lf 15906676909) (lf 15906676909)) (node (lf 711647910458277904) (lf 135254426697816) (lf 711647910458277904) (lf 711647910458277904))))) (node (node (node (node (lf 1335435) (lf 878288798956634136) (lf 9445624769733565399078) (lf 1335435)) (node (lf 1368227) (lf 117659019739222) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1071941932861472780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248919785) (lf 7305577260705321746440) (lf 17248919785) (lf 17248919785))) (node (node (lf 92919001391241) (lf 15033983144) (lf 8707836094666878156880) (lf 92919001391241)) (node (lf 59926672416805) (lf 7896071241543333707806) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 972862741730230294) (lf 14430134419) (lf 14430134419)) (node (lf 1108019664322756792) (lf 8707908112678497615880) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 26939175854093) (lf 1144031966183538774) (lf 26939175854093) (lf 26939175854093)) (node (lf 6936804533563976614036) (lf 123156845625388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 891803996086911014) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 114359142055956) (lf 3359007) (lf 3359007))) (node (node (lf 118208171548823) (lf 1008923973939544080) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 1144031966787518550) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 1130517868967493702) (lf 7047274535) (lf 7047274535)) (node (lf 3277145) (lf 135251071254566) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9463472261) (lf 107214061928494) (lf 1153030364848504880) (lf 9463472261)) (node (lf 125906229502117) (lf 98966516072500) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 882790748645785614) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224480056519836713138) (lf 107761266884616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652990688889487364) (lf 1144008874291871788) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 864785697729937452) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 16845832248) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106302) (lf 107761535320076) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 114908697059465) (lf 6346391609265000529936) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107986675349635222) (lf 1008911881324724270) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 140752589668560) (lf 1153059504457252902) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309863) (lf 9445831925420820168724) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346057) (lf 774711505085366296) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243487) (lf 747682759421771784) (lf 4228243487) (lf 4228243487)) (node (lf 15503777959) (lf 1044949473161969744) (lf 15503777959) (lf 15503777959)) (node (lf 3309933) (lf 127555697705016) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2617368583) (lf 139651064234110) (lf 9002902928456405270596) (lf 2617368583)) (node (lf 127004935774343) (lf 15034122396) (lf 127004935774343) (lf 127004935774343)) (node (lf 130305886871749) (lf 10403086356) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880279) (lf 936823494652854280) (lf 16577880279) (lf 16577880279))) (node (node (lf 112711552835717) (lf 112163071483968) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189365777) (lf 123157383282740) (lf 26941189365777) (lf 26941189365777)) (node (lf 122609976533143) (lf 16846323828) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248821441) (lf 91268994875406) (lf 17248821441) (lf 17248821441))) (node (node (lf 29138736029715) (lf 123156577779728) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515689) (lf 116560312729652) (lf 1515689) (lf 1515689)) (node (lf 1892515) (lf 138005084799024) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 7969822184643240591382) (lf 3473723) (lf 3473723))) (node (node (lf 828746454143238280) (lf 1008901984243531800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96718788228421268288241712) (lf 1062934733338279944) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 1130534362850115672) (lf 7449976939) (lf 7449976939)) (node (lf 3391869) (lf 130855172161606) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122313) (lf 94569275613228) (lf 7969930297422576746566) (lf 1122313)) (node (lf 1044928033423917192) (lf 1008900885134540830) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 183623811121166) (lf 1071941933398343700) (lf 183623811121166) (lf 183623811121166)) (node (lf 17249001657) (lf 7969885227341442498568) (lf 17249001657) (lf 17249001657))) (node (node (lf 81604190059559036492267526) (lf 139646433034307) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 29140480991253) (lf 6641611587432091074604) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272279) (lf 1130522264732368932) (lf 15101272279) (lf 15101272279)) (node (lf 3260681) (lf 8560172033800502018062) (lf 3260681) (lf 3260681))) (node (node (lf 117110136348821) (lf 918833289694183440) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 123159530963008) (lf 1548459) (lf 1548459)) (node (lf 6778560549) (lf 1130517868833275972) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 9445804904922567524374) (lf 3162439) (lf 3162439))) (node (node (lf 1288063580368977934) (lf 9371909843336049639448) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1663171) (lf 1130494775330652172) (lf 1663171) (lf 1663171)) (node (lf 8523735147) (lf 1130537662727225452) (lf 8523735147) (lf 8523735147)) (node (lf 783715955024183312) (lf 135255500439656) (lf 783715955024183312) (lf 783715955024183312)))))))
set_option maxRecDepth 524288 in
private def p35442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaec089522787f247a490791ffa3fe1e12912c3fd0b02488e025846b082911862308520a443135c290442787fa16bc213465d8cba15a290fc05b2411195e3598656a43b1d8c3ea521b8fb61e9c2a652138fb21f32048c21700b2484a047c08f0002024290cc3f700621022908c3fb2421460e14983988eeb460c3ba5217806245ca90ac217242716a41295211809e105a907c2170b56094a8c6c217037a4634047520d857a0942905c2bb023148261fc85a70982107a903c2f906911ede3db8740a40b0c1c8af91e2a407002c00d858f095a105a900c4af030547fe3d0873ea3fb1e148fbd1f70b8947ee2b685caa3f3158430851f78f421ed28fad16b0f5947ce15f8250a2e70fdc2bd840889d70ff48b944e989d2143c27551f180f644528f7c49709cd47b631c858f0ad147ae2c784ad22e943761fd90dc8f6f1d8c3db85c69d9b00bc0158ecca3d3169c263841ea3cf0234380c7a10e010d060ea806b014d0cfe19f83850681479601f813b2355458e10a9162a3c7085c8ef470b842e094c8bd85cc81ff03fc39d87d10e15478600581b2a3bf167c031825288430ff421051dd842e05440dc82530326476e39e87198f861c628ecc27901510ca603a8424864b0ca41be8324a3af148c29d51d582e612e28e9c4d3084147463648afca39f473c78c81c51f79473e0e181c91e41452633391488cb31f643e686589c97386c72583091c6d473610e80490481472e0a98180a393007406690e2a38f16742e551c5850e0b1a8e1c59304914706255852084230e041bd8527042146fe1e68338a37b054c0d951bb8db2150286dd0db058d46e63b187b6845b085401a82a3045946de0a98186a36b0db48d9c6db015546c60bf8322a35f02bc08951ad815e043a8d5c0af01cd46a60b583e4a34f0db405541f983d607e28d2c5270a75468e0f881eb01c9126624c863e8f931f6c3e451a1815e04428cfc221051a009a8cec3c707d1466e00c8568a3330fe4033841ea32f1cc43e5c7c30f9546561768398a3270e041c982aea323013c0c1518f843e16e42b4518d84a6462e3b786f8899f056426784a2a31309b42dc806d04c9461e0348148a30b022c396c72d23071f6c37d51818f621d3e3e8874ea2ff17248bec25122f71dbc3d647938f421e4a3a5c7d90e951dfe3bf87d90df145e600b801d022145de227843517a1320e6ba8303190545d61fd9173808a105a8b8c5690d4e18f429043df87720f7a8b7c3a10d5d101e1fb8406a2db1cac8b5c7d90efd45a610a822ca2cf01ac051463b8d4e18ea8b2c3f70ae21104203463b8c7614828b1c3030ae600e411751618ae211142e5515f86921cdc3ec8754a2bb0a2c059810ea2b7054c0c140ed8a5a0f5c36140e981d2003407650df879e437a338c6a50a5219c43605159877e03f4102513d877244f2107c1ed041d0fce29286a50dae0f2c361418b8de21c8a0c2c185001e062a1f8c21d0086164418b8273048d02ae1f9837b07e102a6055800b0151455e0278412a2ab1bec373c0090dce1b922f2c5e508b11f5e058845d01cd10a603c84288e3b1a9432e86c10a1e18fa270c7d70e3910a61fe84e10b7610a28a9c3d50d8945462c28410a29b016c094914d1f4d453e2b9822ca2530ff4894514d8252016402991151f2d452e1b086a0a2930f4435f442789a6109a8a3c4a90a4145162cc85cca2870bd41cc51418ca21a7a89fc04f030d44f61d083e2a27744b43ab479f803a06ca375c6eb0f3e13d2362c6a50d891d663e1875888470ff4211513987f608740288026a26f125c2905125a24a13d289ad1330b951c4e3ed871298af315c62a8520a26744b43d751318b26014420a512f8f421dea896c7db0e59108e26a8422a25716c488f512989aa109a0aac1550731449e0a98735809a0c740c346ef8dde1cd205bc1f1016d44963d991238f861e7a890c3fd0845447e1fe8424a23b16dc88dc5bf05a544561fe9114a233440461e51178bfa0b5a86cc47f0de61c923c7d0d90f1d44562df8424a2270ecc0fb511182fa05ac013510f85160b5a886c3fd0851442e1fe85bf08511dde3bb87078fa21c1a884c1eb22111e363f2878c8ef305843bc87158f861c523ddc7d10f751e5e3ed87748f2b1f943ca46f38de61e3a3a1c7e10e851bc63788796a2130eb40fc51078ef61e8439951058eea1f6c3ce46bf8d4a1afa881c7750fb61eba880c1ed03e2044287fc28b05a543f61d583e886c70d8c86450fb86860e3416d50f981ba07e287bc22104460e6287ac28b056943ce03480a5001a0442388c07102211bd637a8710a1e308cc1d782aea1df043410847538fc21d4a876c3ff08021482875c2ed21d30a2c1d78398a1cf0ec40b883e4a1cb03f44a350e383f207d41d88186a1c30d740f350df83da067410750dd8b1e105a3d2c72b0edf1f6439b4135817204d208bc0f51dc1045608a8015022d1bde37b876e8dc71b8c3d2854ca1b7434c35c50d98f8a1f9a86bc0970342079a86ac2c721a71f9c3a3c7c50e8d1d163f28744a1a3054c01350cf83da0842866c49709711f7e3f087dea1971d9438fc7e50e3d1e8e3f487278f461c9a3f1c7e50fc543261d483e8a18f0ebc15850c587c6430e3f187e50ec943060f580e107cf0ecc0fc41f783d605cc0fb43e583d607da1b9c3e706e60f9285fc45508d942f62f483930a41) (ReplayFast.packedGroup 6 0x43d20ccc19902b54c5e941862aa62b0af4568531380d6074c053531184ee010c0369306a61f161c122530d807a15fc203830326171df4377822e8e97017c15e859f0e954c2689a87a0a60f16cc2c3930584ca091c8758244a607164c12346e1831e1b82980c98f125a06444a352ff870e0ad23c1c59304891bae93384c30dd61e0a97ec04304814bee2b99134a5f3458c97bd12d25eb1ebc2e347158e2a1cc2979c04501494bc61a2833ea5df12c40c352ed87620f92975c03d0ae64ba694a85c8a5cf15cc2e552e5807a101a8bdc59f22f54b8e3b7920ea45316ac033876f24520942917c5f90c551f360a987cd23794066167922e9eaf3d5c2619018a5c30f3c19e52df8f5e1e5c8b252d18ae24b42933c06524cd4b760a9913ea5b716f413252d9852615a296bc15b004d4056262865a9ea740547a952d587920fba3bbc577015a00dc15080c10eee101a969c37f03f14b463bd92bea2f745ec93245cf8b9e4992967c797259b1ebc2e652cb87ae4b2629690cea58f17843e152c58f6a17322e7c76f0b9d4b0e3cb87af22c11e4e3c985cc82db05b40ad52c18ade172a95fc03722c94af64e28aef032229b295dc57122f94ae613880a6a56f011495ac58508294ace288853ea5631dbc12652af875a0f9280cc4c720313d5e7aa84c11ead4ab6138806d01494aae2848416a553087c01392a785e6056a80ac4c3098a4052944d2891db94a961b0833ea5471054209858f0971173e3d685cd8b9e150c2e652a18a4e0832373c151006602b43735289a53e4a247c544b38966437294fc06f22414a7603791eca537115c05b529999f233ec29050fb879a43ea8bdd17b251d4a5e947857100764a563d792938f2e101a932c05f24c94a462cf82508f271e4c3da528f8ae21722946c5b722194a2e35186390d414a2623c8f8886370c6c25a52878b16105293cc0c5004d497629390cea46b1b74055522f8b720992913c571238d47fe2b685c680131c5400451ed8b6244328f4c1bb246918ee876863aa2ff01a488f50e383d6438a8bec59f22fd453e2cf917ca1df167c2e650bd8b3e49e23f0c06723fd1f6e35490bc8fb30fec91747d3887249723e8c05524c91f1602c920c8a8b018c2a247c387f647b23d5c067244d1ea61fc91e88f4308548a7422b842a08aa118c215046108a610a8228845f0854117440587ee1012205c3f70815093610b824c883f0fe420f4251842e0942127c217049d1dc61e990ee8ec7111494347298ee21ca2381c7630e051bb63d086ec8f0b1e843c247098f421c223c5c7c50f151c3e3e2870e8dd31f8437447918f861f4a3b0c7d10f211c163ed87048dc31f64370454d8f5615323afc7a90a990de63b083788ebb1d7c1bc46e98eba0de2004c6e900111b8637080088ddb1bb4004527d8b6e10828ebc4f923ad47660ee91d8a41f019c907521f8876487a194c3fd0651470e10e91c2a313087c8c444998d4e1262116c5790459133e20084ce8bcb0ffc2f2515787f6455a87ec3c721f9108e03c8422a2a30fec8a8512980f244a21f3c1eb07cd056e0f7815a8c7f1a9c31f46bd8d4a1af2360c6a50d811b0e35286c284cb087c132445987fe11620fac1eb03e907ee0f581fa849308741244247843a091a121c21d0485091610e824488270fec209441987f610622f4c6a90bd1128e20084a284830874120420d83da0832109c1ed0425082e0f6820a882b0fec20a441187f61042338c3d10ce103b635280eca2630fec898522f88ce10528efc38d070e0cea8edc49709c544160ca80268f9b040401342b9888a49f2129c59f042e49dc12942b385660dfc15c44f7a2e6441427b46e580c6085c91791db23bd152e3d787ad0fb61f6437287cd0012152c32d528780761022942c06f250716dc88f52238b16488a875c3cd21d51d063b18740a503115c238527f86560e628bec217228a0afc8be517f842e0afc8bf51f7808a0d023bdd1f70ef5454e2949152a4fb00ec8b0927ba206102293cd21524ef45ec2e55275801a044a939c6350cb61f4c3e187b30b8d474e2dd91d2a4e30be40b0440987ee15c4204526787f2499a385c59f0e1549be03c910a8c7718ec2908159094549b603d910aa4d7085c1295269823a022a933c4c3083d47ce10b91f2a4cb167c906526380ea4432930c5710b32172292fc129011549762b791c6a4b7440c8e351b98e0646e42e45259a3721c0a926c775011948be0a881bb032548860eb924ca3bb462c04347d589ba48823e7c079245d129e25385208f4f018c8ee471b8b6210961fe806f08490d2e1ed834a800f16842ef865b0f9e1f543ed87630f4e1c6c2a6800703251ee63ed87b8a4af01142c291750a12029a92ac2a10aee48ca929c73705c9494608c82bb05c91d2e10b874aa49f0764926c041014d492e2c287e4a4931b4c908c5250a7d1f9625792108eb71f943ad8378a48f176c2b4524587961b541f7524382a206ec01d8160a41b085c90651ff89860fe42d591ff241d49060ec80410145487632d921d0e8148fe335833ea47b073c053523b8206009a91cc66b09d1105e1fd8416a3ff47fc20f5237871a0b423a5c25105ce1cde3a58736a46b00ec0a8840903261dcc38bc7d90e2d15162a2854304a5488e1fd9222a467177c2f7523182a2064a917c5b1225148b624d8520a45715742af8026a453)) (q (ReplayFast.packedGroup 6 0x1dbc628d20d04a2482c6284dc39a5e0ff46d483fb1b1200dc21785711bfa370c89784069b87019c2d581f103da1cfc3da926504a24cb462882bb1b86529609f810e9bfb0fec6c483fd1b5210bc2e18d2f00ce00dc5ef828302520c5c0458dfd0df61e5c8b954a18a3e07bc0f8821f004e0fec1fe855508e6528460d8d891b5200dca528d05048a09a41358bdf1bd204a4224805b0b3a529e2b89354a94b0a7445a54a38c3637a2a50c51f07f611cca4e829f1169527e97b87a0a93b15541fe83fb293a0a8445a549d980e302c5fc8577048a09a41358ba9182e00c4224859d25d1526e60f8c1b0ada0e041c982b5180207bc1c481f117fa0b4c15f88a7053e2fe410e9139004e301c1fe8c0b00ce10bc8be48a783de07c445388a3004d526614f8bf8a92f07c40f79139180e166410f9493004e0ff42aa8c0b048a10bc23e82690b922fbc5d487b50062016c380808b292b046c880549383e207bc89c8c07008601345d48bf108924a5aa48c1f103da023c9cf811b02222fbaa47c25b05054da62df807b26d1523612a835d0505522e306911ea91317c42fa8568a90f14ac33581af09cd5216110821f05a1520e18e82d8a9030a4416b547f87f60ffc2365475850e03e4a3a547d879e14ac0d7820ea8f70f3c0ce820aa8f314ac0cf820ca8ef14ac0cf820ea8eb0b7ca39c3c10c0a436aa38c3cf0356082aa37c1fb096611d2a36c0dd03f551ae8338e8d08624202a34c42b0886399aa33c25505a9519612d833ea8c71444238846f009e502a2f1c5e308b1518627f93e6a8bf148c27f853aa8bb14142a0545b813e0532a2cc49108e90b662c8824885ab0b641c382d4a8af05cc0fa543f876250faa2ac255067d513e369860f289d514e12a9451a3be0b4aa27c3d50d85513630282c6a187430c35b544b81ae07d286ac60521aa1aeaa24c49f02b5511e02080a4878f0f1c1d6944586de1b741f6544387861ae2a20c5250a7950fe0b881faa87b163412252118dae484288bc0ef222d50e6a1c82c684871634121543b8cce1b02a1cc7270e9149262469248a86f095416954358c0a1aeaa19c5250d9e14f2a18c249285f164434f542d8d9a50ae3079148a853027c1b894278bba0a12a12c50b0a79508e249853ea84309848df541f8dda1d7a2f9c5f70be615a2a0ec0990299506e1de86b6a83314149f353f5876603540fd816302de024c04f919f27e9504e0689412a82f142c9f3541584660c7aa09c0c7004d50461768322a81f1444238540d89260532a05c58b082d502632a9407831a0cfaa02c25b0671500e28b8470a7cf1b649f3540182f212e29ffc3e707ca011c0658163004d4ff62c78414a7f7183c1ea82d300e60b5a9dbc3b3276d4fe624d815aa7ef098408382d0a7eb03540fd82b5055e05bc2c68246a7e705c419153f184660c829f7c49709c94fb606a81faa7d71b6c9f153e986de48d29f3c4930a814f9629185010a794f8e1b780aaa77f09cc9df53e18bf2036415a53df81fa081a9eec3c527b70d6c1f453d98a4e437a9ebc3c506b60fb29e1c3d327854f561e186b727a71e8c10253d18b7610829e7c6050d714f360bf83e4a797148c27f853ca7930f1c1f753c78dba4f129e0c52327814f16282853ca787042492e53c189f214f29dfc043014d4ef632a86b6a777164412153b988b214829dbc0d503f143260279286869f0f141a790c8a76b0d6c05553b3809a09029d8c35b24694ebe0c6865506794eb612a82d0a75701e48904359878a0d641f653a98e1e1c923bfc059087616ac046877f083d4e9e2bf9328a74b073c8de53a38b0e010c12253a1a53a068c053513ba67a0c1489d539f80aa048c043539d83864c9c396808ea5df054c0e8804725dd4e6e01e933d220e45ca9ccd2e30df1434603890d0a72f04bc04753958b5609429c9d329025246129c8c701011d1cd62588734a71f00bc094918526c54536046914d011d1d7616387470eb94e362cf92e6a717022c38087b5238d4e261ed80ab15c14e1e03a9282a49b49348b95385829a2562955c58700a24aaa9c1c5930fb140660399018a703167c2e5537f875a0fa29bec59f00aa4dee37c93798ede49aa9bbc02d088e101a9bac04904894dce22785cc84530c0c11453578b264d5a9b8c57d0612021c9b7c72d045d4d260269348a6db15fc972536b829603a21a6c3db06994da62c9805126094d9e0268591063a091a9b2c04b08254d8e2b993288833164c0288418a6c34b14045535f8b3a10f4017935d8ae64d529adc03101194b1638092c4a26b15cc2cc9135265146e68dc926980560154934535989aa442a9abc051082d4d568dc808aa6a7134426685208e2b1c5411753518e021ed48a2534f895e455a9a6c5850fb14d2e02893068967013c25947d980961f62983c26b260d47ce2d291f2a69309d42c39347862a091a9a2c07b22554d0e2d287c4a67b0c1499e534180f244aa99fc5b106514cd62d2802b023a4cd299ec57d045d4cee2bf8406a67311542f4533785da0cf289dd13b06911c5638a8160a66b0b0c999c08b23160942998c077260d4cbe2df8264a65b10d42e4532b83aa459a914c069027602bc9145329806a0a748b4532780760c0c1175325808609dc1a0532380c649aa990c4d5253d4c7e89985cca63b0bb41e6833ca3030b948c085cca637153c88f5319875e) (q (ReplayFast.packedGroup 6 0x1d42686c07f04f61a3c6c48d0ca6ef1dd404552318542180c1c08393056a147c30d84711585362635586191a2528b63018a2d183707c40f682cf023128b63018129054201fc30d838107260ad428f8471028e259a3a8c51f03d611cc51646c586122c32301c3930712180c16b82bb114e0e0415a81f103da1b1460d80290ea236245d480450086301c6828bf90aee0b948b48df9a25a1d326c4c2a105ca1d343dc912d24aa08b46c48051008a2eea6c4cbcb008633d23a8c51f183e2f8c150804508e62b0c04d89668d8b0e4c1c4860305a60b5c15d88a700521d4468286c50af245a4397874f05ca0e4c1c4949505ad1d461c983890c060b4c16b88a707020ad428f81ef03e207b489c84730ea2306e08d81108ea301340f881ef22720aec0148c1b1bf248c46c482a105ca1d343a887b90e0249540438c6d036e070c923cc93065e35926c4cc0708623622918c1f103de44e404586fb0dfa1e5c3a782e50542301c5f8857726ee45cc6098c23292e1a3460b4df98576307c6c682a1158609ac6f684492301306e0f881ef2272016c6c48c1b162636b26c4cb131815306e15082e50e9a1ee492a8d79162716fc19446c58052147c28a851b1a0a2fe4684812916260b943a687510f721c0492a8cf5009e318c362808700b6306a362c1c3036e33c41978c8a8c071b143018cb098370ca494c4b138b2e16fc2d98cf91a02016c2b6843d26a922ae92c808a8c07180c3628cd91a0a08b4397874f165207c40f681191861180e60d838107260ad445386c519b2341428a851f0a361f6c0148bf9175215e48b4872b0ede36243018bfd0cdb01648f946038bbe2fe42bc802922d244b43d787330e021cac38b82150022004c6fc8c170b6609bc6028603180e0fdc33686e30c66491a336c5a10b46309c6058427267e304c5f781c9273d180e6028bf9042a00440098381071e013c2c28bf1063e15a4181863311562bfc37185a10c06309c3368b129bf316642e48449087a11446038c0b1826013c9ac910b17e22fcc25f8de980ae36a60db92309b130e041c982b503e207b4a4c8aba9aaf07c40f694a49837147c453804508e60e041c982b50d8a34145ef4b298582047c17248cb8232315a362c6c519b122d62d982648d8b147c0f881ef227211cc453804d008600a41c08393056a232c3628c0717522fc42bb88b517fa09942cb85b32926305a362c1f103da0a8458186c5023252e2362cb030a2a0e2413285bd0d8a181459448cb9836232a697c2bf0b4a0164172873704a13146269833c98370a845efc1eb1459232e026804303e207bc89c8029180e2ea45f88577116a2ff41358c170b32524a45ac1f103da0afc2d2805904a21ce439f87970e024ddc609811917de11f49cf8c0b036e108c5f948a787020e4c15a851f03de0e240f88c51116a08741129139294252cc013847307fa229c46582a1293a307c6038c0b17fa526c16982bf182e09dc5d484311191232e1fe851f08e60e4c1c48c1b1bf236246d48bdf05a634bc15f88ca97bf168c01b826904d62f7c6f481290862016ca5348a799aa0e041c982b50a3e07c40f788b5227211cc10e8027296608946288389293a0b4c45348b587020e4c15a8d5729463414a5448a7914e07c40f6811903de07c4a5c821f11695266160811917dd341668294991835528e6ab8c5107020e4c15a851f03de0e240f8847307f6009c10f82d3296e52e44538d052946306a682c29d05423412a5cd4b905820af469954b98a3e145428d8c39057e315aa5bc1f103da04626abcc5107020e4c15a851f03de0e240f881ed1aae30046ad8ced296e0a8c23983fb004e087c1698d15114e0b0c08c8c3c98a30e041c982b50a3e07bc0f881ed18a2355c60094b319da0a8ca5b847307f6009c10f855f10c6345488f822d1a8e1cac2d580670ede094415d811901fa30f2a5bcced054652a2a59c38107260ad428f81ef03e2087489c94a1004e11cc6a183fd1a8e23d421784311aa609dc5e154ad9a360af461f54a397fa2fbc5fc82bd053e229aa50c1ef03e252b2628cc5107020e4c15a94a10a3e07bc0f894a3053e0a845fc821d2272009c2398c0707fa302ca598c0f296b10ac47a54b385420ff460581f103de0a7c5fc9139180e147c2398bfd07260e24a5982d117de0af446554b380ce16ac6e18ba9006210c4a58c1f103da046488082bb02364ccaa57d18b0115528e1c08393056a147ca518473295152b6122821d0aaa009aa55c3bb07c122d645a8026a95307bc0f888b51166009aa51c38107260ad40f881ef07f6009c2ab913918a2528428f8389082a11c4a55887f29462ff430d827f1b865214a548beea95707c40f79139196152a615e88a6a94707c40f783fb004e21fc0f6886322720e242bc822d0e5e44b43dd87af0c3609fc6e19485114e03f42f78c4d1bfb151c2e34dc3827e4402628c38107260ad4a50851f03de07c460d8d2f1b86009c10e85570abe34146fe8d89223e36a420a847118a21ce48969363294537f6697821d1a0a306c2af93a70e561dbc628911f1b5131460f881ed0b56019c6284dc387020e4c15a94a11a5e306c0f881ed07f60ff46c48da9006e16ac0338dc31a0a0a742bf91691bfa1caa6e1cd2f07fa36a403385ab07f6362401b855503e207b412282491b8637a413b8bdf025210c404586f91bfb) (ReplayFast.packedGroup 6 0x37e459440bf87260e2488d82d70b8607ac05f829d186a284e1608bbf142502fe094802b17621c148969363186a02b405f4bb1825200ac37d874d114e2ca41728c2d26b252e2361c51f0a2a146c94c86c31b59233e2a58cb917522f8c5dd86c38b3215cc97b93628a9722ac0f781f122721b0c5d48be3179616642178445179e2f5c88d8bad03e207bc10e83fd004e01345d880ad22722f2c01b857107ee474c211912117d22ed425f805d02a2152c2e346c383e207bc89c821d1972180c1c9851507121144224843d1b02301c6c68d79005604a41fe8027009a31b488d82d7187e02b402a82c10c461b0c6cc83fd23a6108c6ca8c930d66229c0a888d1119e455288dc393071207c40f6811922360ca26d4c47d187d32a663f8da91951377602a8057189244a46164c8ba50635e25dfd11504fd22ae65c8bb7177e180c0f881ed11564d44a48802b19163774a63859d00b64d7c7c5847708f2342461a94b102320b3c67454c78b86147c28a851b25324e3c89a805900aa015c6d68d1f1882325c80c832f05094b3e6bc935f19e9377628f81ef03e244e423781eb1499322e5db860319722efc45594910a3e07bc0f581f11916377467e8e03a27211bc5264ddda71e44d402c80551bba349c60d8c489917180c65c8bbf176e22aca489351298e32c4455860319722edc5df9491299e4d44a6383fd03de07c410e9139004e01347018d8d18da451401587af0f6a1e5c380914d114e06d4a5e8c8a9c070ff40158e030f5e1ed43cb870129a64afc8a688a7036a52f464d4e03a4c24a3c2cb859b259e380aa67d351258a533aa69c1ef03e2087489c8027009a31d495f8c6c991707bc0f88c8b193644e495f8c92a99f00ac8a69269011606d402c8057297a323c60d8c2ca98f00ac14e9363271e1cbc399805500ae1d3c38082e5229a0aec0da94bd296e30b2a48d3511826531ca678bf9005e4b14a48808b036a015ca6854cfa98e0ff40f781f1043a163489c8027180e00a40268bf1299e524445381b529a352f45f954cf8df61c043cb87b522e649849478c23183e166c2cf85e1184e2ff431c918ea98f07bc0f88c0b299a167402d9139180e00c4a535351825e04a460748ab976e32e4a6388ab02522fd2455c6030c2e32e428f85150a3622aca669351253244d46d653518056016c9af808b26a23422a66cbf918164d7e02d935e9157180c30b81ef03e244e4a668c07183e302c018926100b622aaa66c1f103de44e4a678d8d1b5a1674a6654cf83e207bc89c859919825336015928f0f6a1c04a65c08b00b63312a63c6030c2e531c65c54c9824604a45f754c783da0e4c0f5838903e2447c2df82d3023252e451b54c3829a4402a60cbcf17c611dc5e9531f80ce45f2967c4d322192efe65c81ef03e22efc98f8ba9179644e49678bbaa63f32e498f8c070b9a04a401587b50e02453404581c9037e01646b28c93065e346a98fccb903de07ac0f89139263e2fe42b9802f0b9a1ebc3da912d0e0208bca4882f9036a06fc0e28bf317e2013c8e5531fa59e04a40f881ef22724b14015914d011607240df805919e2322c1978ce8a59f4c7c9b14bbf977e32e25e3c05b083d2efe5df92cf006210225dfd4c117522f1ca61859b0b3e2fa41988bbea98700dc2b892e8a98315c4a6185cb0f5e1ed43cb870129822ea4a62c037080d530e966859f0b3a07bc0f88797225a1d8c2e687b50e0253045d48bcf177e2ec49d3821f177601341fe8026a98300c40e4914d292152fe2f0918ea97b07bc0f684d5036552ee2b885731a86014467654b38b36172a11ec23d055d52962c594a388ca1052a4ec44125a1526e02d949983920232915c1ef03e248aaa4bcc3d08fa356aa4ac47d187936c66d88d46a92715642fd548b8c42180a9c5cd4708ee352a6d8cd4b08f230f2516c72d010d289e516822c8c07180c65c4967825a259a301c60319a9229e02b81b7010d1b16056811f0181180e1c08393056a229c3018a270d8a2eda3a8c7a504591b16362804505421d426c4c5b929160992682ccc5085e3342591c09b12ce04b466446c58052147c5d48045008601042398c071a0a2fe46c48c170d8a1a3428d84b716451b165f88bf907020e3c28d8c23064e12ec3624d898aee1e8489687af2506302c21791c6944f2fd430188a700520e041c982b50252289c6c4805b1b6246e462694b705760b3c69585ab04a252c439c8431225a361411680511a0146e602d856d087a4e2a6d8c129054200a40568db1237236140288d01045a48c63978707017d46e609484310eed36c62b6843d0b3a46e26c4c029250604a41508da51b121bec39c874d05ca0aec6d8804f18e252dc6209265273e347c0db81c3192e36de1978d689b63147c2398d7908922c726c4c56d0a3e07bc28a851b03e21e5c896822d253244e46bc8449080d28b639987012299289e1508603114e00a41c08393056a07ac1c78a2d044a15e46c492311b62016c9c98431086e35f46e5804f064e31d41848a269b63147c2388d8902520a8403f838107260ad44b38147270e36c430c86ab1b6d48c630d86029b1315e4994872f0e0e04a41508029018200149c9861b02520a8403f838107260ad428f847112ce051c9c3868d1a1b34346ce844d1b41343621b843b1b7528b630182a107020e4c15a81ef03e228b49188d0d2272)))) (q (q (ReplayFast.packedGroup 6 0xe4c1c482e70b6602fc138826505ae45fc645ccc9198a2efe23b8cd8864f33941ed8cbc85cf0b9c5da82e7064e4e1c66244ed8a3e145428d8c0b053a4a62173c32709da332405f8cb90c062efc17394b90c2628b401a829d18c64d8c39787330e0e44bc64592bf2959322e3628c41008a2b4a631cc4d057a34aa516cce9057a30d2173ccb9177e0e241c982d1064e0e0427682af05ce157c451829d223e33e2173ccc919722efc096838907260b4419380bf03de07c41738a2d004d2f8e4b0809b15752f6e0f781f107f601140134bbf87120e4c1688327199202fc65c8c0b17fa2fbc09382bd145a2b4e915911e945b147c022846f12e6026c5694327864e332423c8c30910311e461a432791020e041c984ed055e332405f8cb90c06147c5168bb519fa0c9c2378bbf086a10ac6c24bbf825a2efc4c5809b15d52efe0f781f1177e009a193c1ef03e201140138327177f22c414e8cb0864f0e041c784350866502c6808dd7095a12bc14e8df118f60c9c18488a8976b0e4c1c48bb4945b106c5fe8bf9145a305c3098d68945b16ac03381f103da10d49c687ad0ede482c128488189da332430183fb1102301c5fe8bf9085616ac01e8477183e184c60b88cfa5be4a3a440c381072613b4157851f07f611bc0098cc9197252a4a5a86fd853a33d2276ccc903e207bc89c851f08de087405f8043004e0b9c0f881ef043a010c0139139296a3302173c3fd1989030e30a82e505ce374c14a829d07b63e2c6b6804304e6528205fc393071207c40f68bbf22aa030c6ce86fd1b8e02fc169811908fa311205fcbbf01862f4c8aa8d9d00b62f8c65c9351181e02fc5ed839303de0e040f8821f1d9a0abc7c5829d09da09bc6b68881145a009c1fd8d7d0862233a516c05b1916013c2188d7c910335b463a8c63145a08a2276cf8b053a367410f81ef0a2a146c0f88881004e372c197833109da326c6e784c7158d372e7c5829d1b3a016c1c0838f1ada322c686868d1b960c848eec3051579322e14e808b27261bec2bf912d1afa08a46454ecd99722efc05f915517b616cc37e8393071209ac13294c305ad35a67668c0a97c707bc0f887fd22722eb25e7c7050181030e0619155179e1bf423b8be28dfb32e430180bf177e45543098bda8187180c65c80bf177e45545ed851f03de145428d81f126a21bf421b8443181635e489c9299053a030c6b486131b5935a60f881ed16520b949058c40818700ac061874c8dfb32e45df80bf22aa2f6c37e8d6918153b3623b8c1e9ad3180c465c4771d991bf66b486fd07020e4c11282af03d628aa37eccb9177e02fc8aa8bdb0c06147c28a851b0dfa4a6423b93848dfb35a40158cb9177e4d4430180bf22aa2f6c28f81ef03e244e423786fd15d609ac68f805901161bec37c87050ede1b148f988ca81871c1406146fd80b62efc0f881ef227235a40158cb926a202fc8aa8bdb0c06022c23b86fb0dfa1c143a786c523ba232e13588caa3bb147c5df846f197207c40f6895924a2051a465c6130a3e0e4c28a83890a3607c40f682d31195380e23b8d8c9ad335a437c876f0df632e414e8bbf0c0602fc8aa8bdb1c064d6423b91dd270b184c68451dd88ee1e5c015851f03de07ac28a851b03e244e423786131b1a101c2a1847918ae52c48ee8d32a6b30a7428f81ef03d607c467c913908de184c6d691f31a3e47761358a1a9c0732e45df9351017e45545ed851f03de07c402d80591a3e33e489c826b08de4e126b4ccb9053a0a545df9351017e45545ed8e0300b6016402b8d1f19f2325c13594a1065e01346b48c710386023a701ccb900562efc9a8808a97b7147c0f781eb03e2305c5ed8dbf1b4a10dc8ee829d1c05477660b8bdb1b7e36949a884370a3e07bc0f581f123ba380e7018d00a3bb016c21b802b03e207b423b808b272637b437d85430e0a1b1462694b102320b3c6955155817e44ac6684ecd8c26307a6ccc08b231647ca67ec6130c05322e0278c7498c731d40e18d6c97d301648ee91f297af371c2218d8c9797050c4a94bbf817e522c66841db83de07ac026831503b606025ddcd331a3e11f461c4bb585a652da5d6c02b0062301a5d4ccc108623312467c57f272522ae455843b08623602455cd79088e36823fec02f00562fe210ac04d290502fe30180bf0c2e0852370d2830dc2112421e8c8a8dc32f3c2178bca842b02fc4558cb903de07c45d89139042a2ea45dd8bd3053a00d49b184350e5e2f3c38393870d8a2eb210ac381072607c40f788ab176244e415780bf197207b4228844f087a4d446dd8c0f1d9a3e2c6ce8215053a4d8c9c3928d0e561ccc0a38c4509aa1c043fe893f015a015464d86e1273d02fe45581ef03e202fc467913917632ec4224844f1af92ec65e984411795233e05f88ab197207c40f688cf17522f8c5dd8bd3053a4d8c096872f0e9e2ca41728bad0576053408748cf83de07c42288449089e10f49a88d7d1b76303c7668dc71f1636741fd829d26c61cbc399874f0e020b9415f8d23043e4d640138c9b009e152e4538c74817f22ac65c86030a96233c2288449087a02fc6098bf9180e302c017858b08ca4324208911b17e212b4a648bef184601549b881b5036e534205fc6c319b2446c5da80bf19fa2ec46244bb599ea2ec461f40bfa236529402780bf18c630ac5d8c29d26c6) (ReplayFast.packedGroup 6 0x1d403c80530016180ca7194a91bae31342278c449baf01fc66a8dd7089e2ec42288c9b181e348ca058dbb00560af425792b118ea1be44534dd7982e328c6958c631b7e00ac2268c7ba562375c37c81db114e31eaa54c07500f6014ca728c17189a34ac63194a8a94731146918bf5057a528aa72c07500f201ec02994e5187230b45f7802b29c3538404554e580f62fd437c876f24ca32d25fad26917e9538e05f807500f601e468a8c3d1aa630046488d4b089e49a4a70c6f90ede478aa6ec0bf00ea180c03f94e11aa6538c0a394dd1a09538e60080bf00ea30f403d8d1500a601fc66a94e3266a53746ad54e38892537c6a154e1817e0e2403a839300f60b44301807f29ba52e45e554df88ca44c2a6ec0bf00ea536e66a8617028e344aa6ccd23057a3112a6bc47d08f237b430b8dbea9ab185c6a554cf8092533a5e9cecd17a5355e0278d56828b011c0a254d391924a62a68c1cf0141533e2c682ad0489370e6b68dc308fa371aa66c4692345532688094c7827602faa61c00b007e02fa41fc1ef03e220faa5bc0691a96370c61e54b5817e01a40378db08e2b15f41848714a95b1a6419154a9a94649a2a53c2bd037a4e7ca51d18b049952860258467234552461c9838103d607c407280e900920ac2a45c141007e0292a41c1ef03e2087c03d8026a70b15fc01e9185a30a45a29acc31509714d462808420a65f113c2cf935ca5f711e466252df80ea52da968c00b02314afe0398118a4a72ec4a538d7ca4a3352c6e391f31a45489e8ac920ba1960f82900c14d022945fe6a9843d1a8d455622484511b01445656880fd14d93b366e18d6c9bf301ec9974dc388f6362623c8dac9adb147c28a851b188a315c23b8c40993f13c40c88c9e9aaf07bc0f592009a27180c4af86150a2a14fa682c1ed127a147c1c985150712146c16b895301fa30f46228c57297211dc03d8c4099fb533460b4cf1a6c632f66fc82e494cf03f45334be3857a2aea591c2bf24a647ca004c00902c11dfe21d87e08e6f06fc261877e8c0702fc65c8bf5023e04a46188069176d0b9e0338252818700f42bf8d69274d02fe061860307020e4c05f873700860abc30b880d05ce32e41c48bf519b22f8c16b82d3223609c45fc8b2297c7010c658829d1aae30c408f82c117c52c8e6688bf5196244d466c48af964622bc21784451b412c8e6bc8d8508723602457cb231b4920fe2aa8557004d1cde30180c30c422fd40f881ef197a009c1fe8603017e030c40682e719720e041c487370c2e188c41f826d04d20fac45786fd09da0a746808cf11a2610bc1ed88dc915f0c9c45748c99a1211f461a483f872607ac1c482d31aae52e441f473797ea07c40f78cbd004e0ff430180bf018620341738cb907260e041c48295055e09a446487371af2185c1698d8d1aae36a2464c61707fa36941c9838905a637b46ab847d18991cde1fe83930712185c1698d57297223242178d1f188236b49328737165132f630180bf018632e41c981eb0712087c30b82d31aae52e441e480d8b160114a5142e7901a030c05f8cb907260e04173821d055e21fc37e8cbd053a370c10f8bfd071252145f782bd110532f62af821d223e33f444742e787020e4c05f8cbd00860abc40682e7197235b45fa8cc1053a4d8c397874f15823414941911b19b22ca46184d6d808632c265ec1f103de32f40134cfd885e33e265ec3fd05ce22445fccd0519812c8e2168dd6901b3344173d48b0187180c5fc880d0186184c6df40c3817e0b9c10f8bdb101a35f40f781f11646030c021802707fa36742178890818720346078cb905ce2fe45919019188a047c2dc8265057602fc3018f8b26c61cbc3a780c2964702fc173821f17b620346be8571181e147c2378cb9072607bc1c081f104d20abc67e8f8b265244b43d78b23004e0ff46ce8967885e489a406c51f017e0b9c10f8bdb08de32e41c981ef070207ac0f88bf5025a20341388269055e32f41fe80270136262c4b384410dfa24ca4b3cd01053a259a65eccbd1b0a34046d28037053a15fc8b4842b1ad3441c2034cbd8a3e145428d8c07197a4afc968877d0b3a1bbc9b19298997b35e467a859d17bf4bec9b1480d817e0b9c10f8bdb17be32f44068c07886a11046bc480d83e207bc173821f180e009c65c8bf920322fd4096851f017e2f6c23781491019301e65e8cb917be0b9c05f821f17b62fe480c8bf507260e0402182af180e4afc3be86ef26c630d423c8cf8997b0b9c6c48bf8980f010c37e8ac097bf180c173851f017e087c5ed846f17f2184c80c8cb917ea0e4c0f7838103e2301c1fe802700860abc680829d17bd301e62684791b492fe605f82e7043e2f6c65c8cbd1ad209a47668d6d17f2305c60f8c071c0700f42b98441252a49826b6ccb9017e0b9c10f8bdb197a35a41348ecd222a380c6b684ec9c07147c65c80bf05ce087c5ed846f197a35a41c0839304d20abc76691151c053b366078d7d1b8e36fc7c593a70b3215c497b4d69999202fc173821f03de07c46b48043004e0ff46454d69997202fc1738cbd1ad2087c5ed839307020abc88a851f08de380e6e78b1d085611046d24dcf9c0635e26b4c2951b9e35a467e4dcf808652826e5cc17053a34026b4cd69222a13b26b4c41b1ad235b614e84771a1133f6607829d1f151bf637e8c06997b)) (q (ReplayFast.packedGroup 6 0x1e5c60f840988122ff260fc05b01161bec8968cd503d607c40758295055a1e8430b8f8a97df33540f581f11b3a11a4a66813d01d6310414a82ad00aa33e4045872d0f4103a609780e90df6532a074c79701d2459466040e9a4463352068ccd50016012c023804901a203a40698bef0f2e10246bc8bfd19ea305e097935e81a30124023800b052a03445f7912d0f4232c25f7cbef03de07b437d87810116023409181b5198a167420f84bf220206cc61581b718592fbe0f881ed00b6016402a8d1f18820b3c08740e98092011c02581eb01d2046c5f786fb0116016c02c80571af231c467c8d1f192e15c49ce8db697df2fbc96747ab99aa07ac0f88d4700b61eac533808b0df61c043cb912d0f6a2fcc60280eb2976471a602c46908d6352c8b28d4297e7335414a82ad0f4233b2533c1eb03e2299a3d5ccd503d607c408d87ab005200c4072846b1a851eae08d8cd503d607c43d580e5299a038c2358d4b052a0ab46a1916519da1df4467c6ef0f411eae08d81eb00960124a5d8d4319da1eac07482951ad21e823d5c04b1a86167466a8469119e352a12fc1db19aa097c08d87ab1a8e356c602802917e530166ad94cd27152fce66a81eb009601246a18ced08ee352c23480e9052a1e84399912f08111eae08d8cd50a3e145428d8123025e1eac5f98c571b8e5334005910097e7167466a81eb17e62ff48d180e90052012c024829519ea15cc9844bf3806230125f7c79708111eae66a81eb1b5a367423494cd294203a401480491af20a5467c926122661e8212fc1db04be087c5f98bef1b5a16643d58c05a4f649823d5ccd503de07c46bc83fb0096009c3d5805326b92fbe66a81eb03e2016c04586fb0e021e5c89687b5180a305c2048d8d17de11ac3d0829501d5305e02580491b1a4cec6844c0599aa11f423b926126be30140258049259d30165fe81eb03e22f2c07280eb027a30061568f8a97fb11a42358d7c97e7087c66a81ef03d607c40148031005e2fbc3d5847d179601cc01383fb259e0ab4075846908ee35f23d5c51f03d6145428d81f125321eac6bc4bef83d607c46c687ab1a112f2e0f581f1187e1eac61a4a678052299a361c13d2201097e0ed839307120b4c12f8d471ab611f43618c3c94cf00c40178d4319da1eae23586fd855a03aa361c1ed271604f408a425f84be076c66c805919aa07ac0f891f322fa2c8c39f8571052a1c04045802901d611a42358dcf1af9097e0ed8cd503d607c468f8d3326be33a4156804901d611a423b8d2283b7335405f86030016014c0ed825f00e61bf436187ab17fa347c699802b08ee022c69187010f6a529463d47ab817e097c03986fd19aa076c36187ab00e2014c301859f14ce00ac6008c0b17e6309c60f931f231a15bc60286791845299e05f80530b3e180c9bd808a8f5702fc02986031aa6305c6958ded00563662361c0bf00161b0c3d58a671b491eae21e8bee8dfb33542f080bf04be01c403981db00a6002c30186170f56328c37e8cfd05762f2c30180bf00a6076c12f807300e21bf46808c1717fa309c2ce92910c721dbc61187ad2581340605f80530c0600ac04586f90ede02fc12f807300a633449488cb4994702fc12f807303b6006400d807f19aa07ac2b4858d0d8609fc50c47ab99aa185c2da87ab1b4a302c68f8c971b3a00ac22794e08f573354613802b1a02299c6958ca30f5637d2680c43d26c1309e60b8bf317fa309c21e87aa99fb097c66a861700fe07b490046fd9b4a302c6ce802b089e4d8212fc1db04be1bf46d28c41181633545f792c524d13136872895704ae25c25f7c44f1b3a1124a6f8d788dfb1bf466a8c4d00562fbc23e8479183e185c6074c4d817e10f4029860326c11ff62d587c48dfb3134a6b8cd484bf076c05f80530c0633541c983890ffa1b0c04586fb225a1bf412f888184c20b4237ecda51a8e13b43d08cf884bf1bf4301825f11024d7c464488199aa185c9af88811f15097e05f807f04fe097c03b860300a61ff466a81db0d86022c37c916b0df644b400c8d531a02305c6268ca3274e4e4c23e87a91b0a15f46f68df5258e37c2361c0bf001645fc3618bcb887a299e67e84371b7d1b0e6d28c0b089e367430b86c28dfb464c0ed80bf001601fc66a81ed0dfa34146898bcb19fa13b46208a67157533f621e8431294a36125e5c60303b6341428f851500fe146c5e594d31a26464c05f80530c0607b467e938f053a299c6264d13a92e351a682c07f29b5315630b8cd48dfb180c05f8c5519a9076e30180bf00fe335403d807503b609fc37e8c55828e344c68246fd80fe02fc03d81db04fe0e2403a839305a2014c0058cd50c2e529437e8d2b19d234545fe8c551a351bf605f80530dfa356c6f68d09183e363462ac449271d1bf63fe9193017e014c3018c550e7e1c0404594a905862aec6eb86fd0892372a6ebcd530892350a62ac5a523e609445fac2c31879076e05f807500f601e4029860300fe3354a6e82831bae185ca6f81db1ab6350c68a8c3d1aa63004224933483b7076c5fa8c55189a30e495d8c3e97eb2fd437c87010ede1ed463d87d1268637b263dcd2b1a66498468d41db99aa537c5d694a918f611248aa8d1b1926076c3e88c6d0e7e1c044534c7b975a328c6958c631b0a111c63d54a9989a112461f4dd780fe02fc03d94dd0506) (q (ReplayFast.packedGroup 6 0x1dbc20392510a86094461c847b1a65232e6498d1b1b1a35942d2918c8dfb1b0c37e88cb1afa494401894ae8dfb342437e8d8c919723248f9873f0e02022c23d8031187d23266748d1b0dfb00bc9bb933a8dc3102465c81db017e1b8437e47d1871e0e2419c46fd80a6006c6ce948300ea528a370c0bf0036180c65c81db19aa034403f839307121b84a41807505a2051c4b8861329711b8605f80530c06102465c80d119aa302c015808b0df21dbc30980531b5a47cc68f80731d9910260ed80d119aa102401586e10dfa232c60746fd881200bc6588cd503b6102401881eb03e20ab446780ea8dc300bc01881eb03e252945d68cf508d21bf2204c05b03b633540f581f114ce1b8420494a508d2533409e80eb02360a5415688c9270a1f42204c6e114ce106c65c81db01a210246e18cd5145a087c0f781f103da01cc8d0802702360fec5df805b01161bec3cb8d7d26763e2a516c26b299d102602d8393071207b41698409022a046c04586f90ede28b2204c41b1ada3b342048d228d8704bc3614bb18036466a533c05b0c06022c37c876f017e32e4068807f19aa184c5dd8a670836180c05f81ed028e2ec46268d6c9777335431080d09763106c5dd94b92729299e0398a2d99b247cc65a4a13880e441c8b447d19b5236323e2c25f0386479c39941db99aa03440ed86e10c42322a370c0d10c263352204c0590496048c04586f90ede47cc6c49250862b0c5421884431b390c566bc84371af9097e2bf932683b7002c89580d180fe33541c981eb0712076c06892231bae334421e844f08922ec45fe8d7904be002c02486e11b1a446c16b8a13187d097e1fe8cd503d607c4a4194cd01d6346c09e8295055a167c61f8cf50f8a00bc3d287a081d30874024802681a333440ed807f19aa07ac0f880d107fa097c18a8029006200bc016948317fa03a40758a2d18010c5612f80d103b6335418a84090fa22fd466a83fd2906012c30b8d7c8fa3076c068825f062a10241fe87d12906012c02380491a862fbc08d8123220230fa3e8c1db01a2097c18a840919aa07bc0f887d1227228b47c58dc71a96348c2b98bca8fa3346c53380591a8630fc09187d1011528b62c587d88fa3350ca5c8bf2881333545fe800b00a601ec03a91a30fa2046ca52808b1a364df461f431584be03440ed8cd503d607c42018409062a002c02980750fa211a430b94cd01d6046c14a82ad01164e146768a2d17e51f466a587d11a450c56204825f19aa0c545fac6171a4601645fa859f18aa52c43e8cc45024652bc3e84bf5a9aa335218ac4090ae2100c12f80d107fa076c03f839307120b4c18a8d151a96356c02c8c1b009209fc88d8bf515a1306e66a846903de07ac0f894cd004e03ac08d821d052a4e14676431594ce52e418a805517e63016091808a97e71be4380876f0f6a4a4463d431598720c545e5c05922f9299e03f80ef22020c5408d813d0b32348c02c92528813097c06883fd03b601eca4180470812046c65c812314ce44046154a678f5601ec09183150b324a5a3d5c07b25051b0e0918c448813076c06883fd2906011c2b8825f19aa4a542048c7524c2185c63f440981a20ff4a4181db009215c494a807b04be01fc66a81eb0f561bec37c8797225a1c5c20487630d86306c62a8f8b0f420a549b546c380f60ff4a418049008e01fc1c983890d860b5c6fc8285065e16fc6ee807b24c232a425f910a8d8703bc36147ab8ae24a542df807b0116023c02a81c51bba306c361d261062b147c28a851b18ae1b0c6e3425f81a2076c18a825f0016012c02380490f56299c5e58c1b17de15c494a85cc97df33d463685731b1a16642e487af0f6a44b43809163114e491a5e5c00b0096299c024804707fa33545f78cf518da30fc2b9805501161bec380912d0f6a08bc2e483090b3616646c88d95179636325f7c00b14ce45943be87970e061ebc045928f00aa015c2cd8c2d066e31625e5c5e10c7216248c74a6783da046c0978125234230f23d5c25f00161eac08d812f024a44623d5c1db04be011c005831501a21eac045808f00b2015c0da8c67191e52f40e28d268f57076c12f80490096004418a80d10e021ed43d58a6700b24cba533c7010f6a1bec3cb83fd19aa346c63d85e10b6e45cc9478d370b36162469d86390ad11eae67a8ce90ae24e0212fc31501a20ff40ed8cd503de07c4a41825f08d62fbc3d58a6701161bec37c87970ede30148b28cf51a3608743e8802700ea2f2a533c1ef03e2014c02c8027043a33a23d5c1db062a097c5f780d107fa520c53387aa97df33540f581f1023604bc0718bf3220e3012533ccd508d61bec38087970f6a45949c68d1a84bf03441fe9483062a076c0f581f101d6468c14a811b04be1e8439987010f57022c2e7c0591969097e8d1811b19aa07c40f580eb055a0ff4a418ced19d201642cf808b0df21c043b787b50fa24a44947825e862b03441fe81db00fe33540f581f1005200c4017802d14ce520c09780e908d603ac14a82ad19d2173c8c0825f97960aec96f40e999ea31b42c694cf055a092418a828281a3076c66a825f0f5603440148031005e03a4467c46b198103a60f581f101d60ab49118cf481a333540f581f101a203a45f7811b01ca53340718409052a0ab43be88cf1f152fbe07480d119aa2fbc02d808b0df6) (ReplayFast.packedGroup 6 0x146a453c02d114d1dde08f8776989b0ec49f94c4980564532622c3af27e108a601c8228988300d499d4c3f80be483261ec1b9240930e6037948a986b019c9ca4c2d80f252f2615c447242d309e01d9172984701ac9d24c1f87fa474a3d4c0650f51306e0f590f88ee307b43b84c15875a07da462c58d1189304e1fe94828f0701443c14c0f84ee4e8a605c0512385301e1e1871f0fc62fe41018655031a139a600d13124460aba5fec3e503f202bc8884bf987861ada5fac255237d2fce330866929112fc629283d10d812fbe246853897af0e7c17183dc97a70ecc9ff4bcb84ae09f413d861300d20b525e1c0d5287d2efe12c860d21fd2eee06b9456919717744654bb58cce0cf25d6c60f168b1b340764ad5982a304c2904ad3840a4ea409b4009815a00cc0044a678322080a516c3cd2759284e29683d70d81263e3289400925306741e78338919f0f5430786be8cbb0f5c29680ed0d82182c32e48cb81aa0ecc119836921e20a141c6809501360c7c0b4919e918f18145a248c580920ab4124445f88be1482457c589297d22ae2b891c700624a52443c3cf041d1bf602c92908dcf1e5c9b646c380da09c492b451f89224ab2074c1ef03e203a228dc309045d13b6005911e864f49dc128431580e204620edc571088a45f2068c0d1176e0c540ed8069298d076e0ed8cd5064e147c03784ed19aa076c193851f00de146c6d08c491b02203423c8dba8a3733540ed8315064e147c036809500d601bc28d880d0a95146e28a851b03b613941c4839305a21b9c6ce86c31936130c56a46e799aa10cc2258c411b4a184c23d8dac8a3f530c05f922b0a3e488c88f86e71b42367421f8d788dcf1b9c6c084331af91b9e216842b1b75152e66084ed999a10b46624327862a530c0ed8cd503de07c419380bf0a3e30c466484ed004e0ff497d44ed997230c41c4821f290a231c15e8cb4864f0e4c28a83890a3607b4037806d00d6025404982d109ca2b4495e86e719210c560ed8cd5072614541c4851b062a02fc301806f00da01a403582d109ca0c9c27686fd1aa6351c6488d4f0a96130c4c746fd83b60c5405f8603071201b41c9806905a213b4193806f0a2a146c03584e519aa07b4631854b0dce255c04b93008dcf323c15e8c2c8a9722bc40686c3086a112c6d044ed80de145428d806b09ca07b44b8895312ee250404b8c9f12510c9e18a80bf00de145428d81db00d613941c4806d072601a4168860319aa184c19394b909da09dc4a9432780de0c9a276c0bf00de01a41c4806d07260b4430194b90a9625c44bb841d09d90c5666a94c30629173e2bf803d0df9076e2e781db00de530c56946e1814602940ee827c83b703445db81db0dc233146648479299230c2370c1db2986231466a839307020e241c781ed00da01a416886e10dce347c6ce8c4124ca0af4093873b11961d3c60382e50b1647ac8ba9223052a13b42578245049209cc19146e780d230c446281db0dc20e24036839300d20b440358053298633540f581f103da1b9c88a88cb012a180c093922301c622ac6be82951f1615c444346e787f2335421784351afa348c64d858b22ea488c10b9265095e303c39c86e718e9232e88a8095119343944b846e180d236c20edd4c303b633541c98389101a147c37080bf00da01a416888cb119232e2465c069186123260368bf9196a4c5415e809512e123160ed8cd0915707ac0f882ad01c5221e01e8a128dfb45cc184930a8d8753646a545cf81a22eda2a5c60307260e044b0895304ee0aba28fc1412999102601e857f22d10c9e6a38d5b00d252520edc5d119aa184c30f862101a2076c05f832708120c5401f94c0864f2ed46898bb507260e2416980bf03de0e040f894c1297200fc1f7851f04f20c9c46188c5004d147e0f781f11106221c0134409a98202fc1c98389027609c416b826483b7335430986210c3e034400581db062a1024036807317a5102620494b7178510261c9838905a6530403494b907020e2404a83ef0d320c9c567431583d607c407185f901c9076e66a86130712147c31080d10726180c5db806900da0b440ed94b508de52e48c3897283b70064005801b071e146c8f592870dfa5222068ccd5071e146c06881db0812173c361854b043e16cc310831507f64a1ca059489095a1bf6340863e8a973354068861319aa076c20485cf0a961b0e45594a51a19152e66a81db0812173c361839307120b4c65c80d100fe2eec18a9223249602fc30180530dfa051c03888c90e7e1c042a5802b005a2fc2464d1f324a210dc68f454b8a9610dc63888a7192d152e2a58c9a8dfb07b408a8ecd1ada11f46ce46e18236533430146c39b5a10c421b8d8d294a371a2e7c1db01a2145428d83fd0b62520c2e780bf00f2108436184e707120e3c34183388d870e241c784d30685173e068933f19aa0344309840919aa488c5dd8bd71992110c23d8c3e8813335406886210812331437081db01a233541fe9483244a1b0c37e91010236173c66083fd290607c40f78027043a2324018808b0df61e5ca588543080d1bf61fe81db29061bf402c805518711bf61fe81db290632e40f881ef0d86009c10e86e101a2335491286130df91b0e37080d119aa48941fe81db290632e4029807900ea1b0c30994b90dfa533c13a88cb0062022c37d86f90f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x146425b4dc78196371c01347b18f761ec2963c06900da0b428aec1a1284143f607a8d2a9a13342457450f187920fb26c0c3c305da0cec9488d698caa06348ae40df81be0f3406f83d101be35a419683af01be0e1487e8233063e0e1c8788047056235a46c0834f170a2cfc47588ef149605a4065802700e601b4142861301f2181477850fd9b020d3c5744d6986aa36041a78ddd15d1324e2e886a087d3127432f864b05e1037e6b48d8121fa23ac47783e904c2098c64980de9ad3360487e83e921fe4b1c3078aa121fe23ac4778b852402324c6b48c8f01a2192c3558cdca58f360487e88ef11d60fa487f81ed1ad145561e191552885037e06f86a70d5215a295dc50309d14a5e2178e7ca1fb0d9487e52018786480287ed0fd07d14a46176833887d30d541f452698142311469bc04103f5311601f80a08ba7174c2b443e99b0249a41d7929104b60fa459f88eb11de046c94b8aa11a6e03d46188c44a52f0ebc6c083e911d623bc0f68c44a52337749345287807e028a934c3af07d22ba292bc5bd00e60992869c6d107d90c3e187839885930f0430282c921a61aea929c2ed0cce0cea928c08516e9491e01f82ae81bf046c8758dcf03e2034430180270bd6037ca48520185160b4487f80ef0bfa491c1024db184c60b4a296c52d1b6135a664986090c1a323c3538d68988b0bb462283af21ca192c90052478f46510a900d1010ad2325c12e833aa39306aca024c938bee324a6c0d201239248046c0889b113e07ac1aa919aa457063410942c98c0a0b2290bc66b035e0cf2900d201046636041d780b302360da42ee8ddd050a01b405180db008243c41c6831ea41b0e841de920ca40334241d08ad707724804906c6c907c648163b287e3279d480644d889f05da36040f583af15fa1a941e88399051e0d546f686cd21ca182c38e8568a3cf03e48e9c489026d0b2607c82c8a3370bb487290eb0d4e466a8e4c3cd05160ebc119835104aa0ac487f861304f936061aa8d80a3871b247da4d8185da36046228a20a36303dc5695197a32e191a8d1ca01010a2e528d0c0a91c9d466e17690eb079a1aa465151938bfa189a8c6c65102f20c928c3c5f90565197607686070cb945fe11c831e81670dac059517b80d201c40f0516584aa0cea676cced0fd502ce87380b2a217177431751078eca1c7c68040b38166442c883511987763402885c6c90d8e50ac5325107a23202cc1d0910b077a0bb41e6910707c60b8c6a9825517ea0cec494818d0caa29fc8aecbf922ab1e8c1015107879a1d9438f87e3220e283c8a9cbf9275e080a883c7650fc6441a8a6c5dd0c5144e61118d78a237183c0765119875e02cc88c81eb02e20bb41e690eb189a0c7c35386a90b220874119889f0ad2323c13190fea2330ebc1768a21046609545fa831f039e09ea88bd443222e0812883c3cd220d44560c6833ca2172994a1680b2a20f06749de833c8167439c0594b458d922e82059ca3d01662d14882c6c914c94406354828f073143961d7823f0c9e0c825a2c3b905c20e841f187650e3e1f8c53290e5168a4402872c2ed079e0674872833c8edb1db409b5101840a283a87cc19b220943a603480a4a1cb195430286b49b7f03840fd4b45941e03d451e40b3823602cc5a283d105da06745da4b45822a34546a58ee0816702cc08d8dbe816702cc5a24ecd87ae03bc96440b3823602ca6f6c6cd22912d165a28d151bd937d639286f31be137b608d8ded168a352c6954195832a4fe26f8c489083a11fa6f6c11b1bda342436685dd0c5218bc2fc84949bdb046c5a28d1a9baf34546eb4135891204d26eec5dd046609f26ebc11b1a55373e0f782ef21d136360868d8c9b9705eca364dc784fa01b41424dc381ea0efc1024d2b822a3b82059c3d70a5a02cc6954dbf9a2a045477186cd1dee0f6c68d4d2b8c16181c1d783d70a5a07b48678d131a5602bc1d785f7047e0ada6ddc07704c936de29690de9b630e64059d0cf0166344a6d6c16902f6009a6d4d0cb07c536961d891b09b430ee41dd8a8e9b3b17841584d99a27a1d9438f91589b2b199c5094d91871a0dfc1c98d4e9b1b042c0134d8982ca009a178c2f10c7d36161908323009a091238ec2f10c961c726c0c65114bd35f633291529af30bbc0134d6d8c9e1a6a6b4c3af21d243dc17885689acb45641df94389ab705a40134d5385c62b223b6c6f50ed9350e1f28d4303f1353e87b92d90731352e17082e3160d351e024930e9a87011c0734d3b83f20f9402391aa9a6f45748d690f09a6704ac75d4d2b8d4a14b41eb90cf1a2643dc01080b30ad20bc41cc4d2781ea0812691c39921ee347e14785689a3704547708d1581f203dc5474d13841e433c03881129a1b432c1ee4d0985c22b5a682c63d0ad1340607b820499fb05fc0fd4cf985c244f267ac0f91dc133b637b83e099d30eec1024cd98766038415a4cd1831a078a666c28f0bd132e61d893cc996b145c2364cb1852228b2654c0b903f1328e2b48c9704c60cea64bc661192d327e17692e09937323c3144c978cd215a2649c3af047e324614582b0991f1824306856899172f0c9fa4c7f80724dc2455c42f115531ee02c94a698eb167c8fd4c7180b25262636c43b2935289e01a8a2698cf16749964c6384d64cc262cc44122f5315e02c918c98ab00348e4451b8afa) (ReplayFast.packedGroup 6 0x53bca76493d927a29ac1708a689283035c0fc493f928229cc170893e92830b741718940a9eb02bc01f80e6a9e704a45f454f185be25524e0c2e1138153b6a768952a9df0b8c1708aba8edb1db41b954ed85ba254288bc7e30e3e0a2c1e691168313005c0058188a68719249a154eb813e052aa74c3bd07762ae2121c7830486473423a54e7817e0e62603c497180d53960d08261067d538e8838bd6a9c305cc0fd47c580621f12396c08d0e5a45a2a6ec35f04aa477c51654db80e206caa6cc58d04911d76143875ca9af05bc0fd54d59d7638ec08e8ee0a2ff00348bf54d383a6083aa66c00d00160442682d0ed1a0a1482a65c01f022108e61b38239013a09eaa64c5890ca5531e0b794c6a75b065c9d653bb807e077a6dfc3b31b7d4ece8608b66a72b03d45694d278782349a154c3cd2729037e9dd8243239a302c9d980de851319ac0d940bb851202ec15454c781ba07d2869c2f321a5530e02591aaa9830f2494351718b7645c2a5ec28707461ba296ac3ad25a952ee2fc8cd8a3f3156c8fc50d386be2fd26b4c00d003a061a357c3cd04aa0f0c5fa8d6906750c0635782a78e861ba418082a6858b1c8439286e90e8e0ba486982c4a64f007c00c9326a97309541ae8928a96f08dc15954b5846e09f22e9c5d90ba54df6326937ca9630dc4a57c5dd0505043e00f8019021d52a600e8017022519963329400a94f1c7c9d154a38786441aa4dc2f50675480612a83cd2401526612a83cd21fd4cee1de933a8943128431f54979d7a3eec0968fa2a92b5254096812f1c15525676881291d2d524635382f70731520e38f87e3222d51b69c593d48a5714aca004235846a027414247b18f6217baa26c21d043e09f2a1dc28f0c2150e601f80e4a80b0bcc19e540189f647ba9ffc50903c94fd632a93f386be0cea9d2c27d274a0a0a9f8c5fd05a54f4e2d88568a79b03dc9ea53bd945a0e345fa53af8d9a36529d6c2f317e94e9602182d8854b0ddc17d82a4a4af51ec0ce925712514e8e1e18d00a73b161c123449985ea192424c53958e3e1f8c68d838d222d4e362c382b2a7171954350537d881a16529bdc64d0d45445e1e19116a6070144981535d801e005c05053438c9a15a23edc7db17614b660248047063d479e0928e3a9837002c0c148b98646013419043c9802a002c073434f8786080a188c3c3040902ce1aa80b281bf11cc28b84ba8167037c8f388b901660c44176834f26ba046c1e4825518361774051828287930d3c0f6831107a60ec41718cbb21ee0bb49ae889f07922bda8f3c31105da0d3c45c935d26f6479a45cc0b306220bb41a7935d0236288412a85dd04fa0a0c11c80a281bf4b6406f88b9117a0c44176834f26ba2b245fa8c1b034a36349a152d981be28ca8f3c8ef11d60f245be5167a20e0f72626d2d900860c7a1a7c355062250b4059834f062209541768bf50236177413e82830472459a1a7c34f06220f3417680df1aa62bf49be91e706220bb41e68cb915fa037c6a98c4d074e4e1406f8d5306220f341768d1b0eca4c5457453858d922dfa9beca0f189a4e149be8d1aa70b0e9c3b2931514954df63648a4a989b2c64598937507420eec1f18d1b0ec902ce1a780b311d623bc18883cd05da292c0f583b1189a460c915537b86220ea48ce4139827211ec098529b8522033494d537789e22e029bacb1926e31b245984d539aa62ba29b5c5fd01de0b529aec1ab28414d0e6588026a67733b435c5331a8860f0c9e953278222521296cc31f124a0912915c2ed0c9e192c65151838d52460a8d1c1ab034a009a188c355062145fe0058112a2a71b9c3d7513d8d922ae26e5c0ef2455356e1d88dca98370ec40bd917e8e930e7c1f141ff8e3e1d140ff82c5031a092c19c43c999720ec40f590e7183631543a4431187921b3418847499ab64bb21e4c3c906221b1c3a482df22a64b645c280b3227a2e548d19330a5b30c441e492d90e91485e1e79216a5bf19446d25251924a4dd418f47498792037c59883c106221b1c36d8d4b0e922c621e4c3c9240b0ec49e68b4ca3cf32e455851538db60c4268dc3c30e3e1f8c8a9452d87a250ea188c3110792046c68d81eb07621a941eb82ed0a59249618f859106451bd62cf85c6862302ac1e483110dea2e1405983b115fa17749e6869b0d4619ac2864749a40a44f2188cd1b07920ec40f5933b19721bd4490892515fa2e8462a8c1b07ca0c440b491c9004d1bd69a183c901be02ac6a5935d26760a1c99392df0e921bd492891e716e94d7665c8b2aa3930f3c8e4437986f2349a9a1c0df0156352c59f91c316a9375e32a869a9a97352c6eb8b3e9a37037c05583c9023632e45a68dd71a354cee87383c886f31c9c1bc5335864216346c2532f8fd21aea996d3a90261375e17082df16310f261e48a4b016626c451e83b901be28cc1d382df265a294c0428dd7265e0f8c998c76b0e1e479a997c6c71b29375e51e8a3305be375a996c3c9149628f406f8a3314ca4c9e3649474a1a7092c19d43c98752434c1d48a3d01be28cc532932707924b641f65327947a0f0406f8a33050e0b7c5078d270e4a1d1c96f5315877a1b241f1530b89f64332980c5fd1bd9494692889e6a5f74de439552e1850e4b7e1e080f928994b663639474a59f17743185257a4ae0cf2869c3cb21a51afe30586bea593)) (q (ReplayFast.packedGroup 6 0x4542319c67b0d0254e400184d7009e01143e086750d060144192804b0052002c2d789510c42186c15986330dde254c7568ea91cc60c1414f8abc92a7254c21d805b2172411c79d8ed5025231fa4a9d03f203e3b3ca79909a92a31f6c335910c8fb71f6c4a89091086e42824a8c43b089a422a3edce9d1d2e10cc74447c18f823a740e38e268f8307240e18f3a8ddf394c80d843b202d197e76d908b20c610fc84844d78006135c02186750d0601041928681097a002ca9c867b0c66374c56e8303060a3cfa319c5af223d135e2d7800300161a0433d87170dde447c3de40038bae16bc33d86810006135c33a86330dde197c3ded063088e4242377c67b1d12197e33593d089af19ec34085af0cea175ca9c80030c66105432f8e9d21224d1421490271ef606f437784d7090e06f402c90470c5a4e1c78582bd18f60934017873d20361d64903939c8ddf1194235861321423b5482390b7025600ac5f4465f8bae105433d86810b5e19d4a9c80030c661bbc22681c909ae1194235861321164104a4a8ed121524d140158be92045135e2eb8417082a54e434186750cf61ef49a6861b0922116c26b903f21323b3c84d802b054204a45f4901f066e254449382b327fe4e7226bc5d70b5e4f44895865f09ae13743ed47bda1163dfc820862d08524d149c38f7520460d2478280570eaa0af495846ef8cf63a2433d93451cb210a471a80630bae105473186ef08ca489430985f91c165254755943d16460a7472946ef8cf6396473184291c6a018c2eb8ea90dde4e1c30d8e191d2e2ec415e8127049a1cec3a782e5052a0a7c6a38e528ddf398c72c862d1d561f6499f8491057e382c70c82d5023e254a319c71707f610546f2843308763ab474b934d294a186c7058ea91cc63aac15085750bbe17bc3de87c10f961bbc9948e53043a4e7412282f9075e191c15a86331a3d379638b8e9d1bce379421b805b21424d34a52861b09223b5485a9047216e0a840948951164611f415990271e1601cc9a547178e2e3a7421890768e2f10b421d8e7a80071a0433d80030e2e3fe4808c42d1fa93b6e76d90770856428276dc41b086654d26e9d0112035341606b84748007000c38bc67b1fca19ac94e40038cf6000c38b8433269a3fc238bc6810cf63fe2001c67b0d02175c20a80031daa1c5c68283fb208e3b6c81380671ba6184c2fc90b7181e2c8c14e901a9ba719ec34085d7082a0fec238851108aa2fbc6e94edb843e01b496d866117e6323c3164dd38bae16bc20e8afb1136197c2b44d05901a147c30d9047216a409c85b82a100ce2c8a38bc11b21d23c2c08f90468007175c20a84170b5e1a0c33a86810cf610cc38b800302364ab497980a921d200647f8880d0c36116c30182d51a0a05e412380ab056629a47da4d058972143c28c8d0526720e341c383388e2f175c20a867b00d64bcc2488ff0800754e433d8edb1eea0704261867b0cea1a0c2eb8f7f1eea42aca9c80651ba637541a487570eaa44b43b78717241e064c811800326224cf47c54f7f85f2091c82a4edb8bae105433d861b092243a4aa08f7f08fa3b6aaa0c4c30cd62572a9fc06901452ec62eb85af08e24f4489584550cbe2ec292fc02b24bd54f6017808aaa77016404551998b564662a9cc67b0d063f1aa9bd04f085a412aa9ad071085a422aa99c29f045554c632385492645511e1de90c3262906260c49446a0ab3e2c855830520a954be335926c9837005c60d53cf896a143c29e5011a02e10b480850cd89f243329d6c5b10841081e1e18206a4a70d549294ddd86d23772636c02f18d931560f58c54a1e30d749d6451b875a43c20cac167032912861e093ce872700e428d42f785ee12821c0c39301a217ac1c082b4aa5b00bc7c552f1831a4bc23e6c0710f9947a61fb91e8a92307bca48550787fa087ca83552b9ce2110474c5529864212cc18f5527834648e2a92c37b0679548e281910ca31b0dac8c6419982ca0662a90c3bb14cd547e03c910ca9df16fc2b454d5a9aa53bc70681291d5d53f60258414928b2514a7e8e0d025e3ba2a86d50b1ce2543474c551d8a9e4432a8dc517097154660e8915a96370b7c58d4b0985c20b8c5845517870a0dec190551580b21c2aa89c01d001e039aa88c15703054ffe0bc93fe99fb0ec467e449b889e44d20b6c49b02d9543e22490649b5b36b41f2550baa1641cc218908caa1b10bc73f550b887a112482c531587424c52a84c18d09d1066624f819896070b8458155078b7e522299bd2db266d160e2c1858706413b0e7618412aa0b161420b550390fe0b8c4454ec3876205ec02581fa9a673b0c6995139876244e41918321043a36b2a80c3a1295553e610e94f88fff105400885688ff754043ff82dd0ff5540617182e1114553fe069802685df0bb41e8833882db0bbc0b6419985de0662a49c54f292553f64a28123024e390aa7dc95715a20b845704d23875e348aa7cc21f04f553de83f909d087a3a2a075c01101d553c62c584109b1301046c480a6a9df048c08f8e08a3cf01bc02180a4928b3b848f38fa8927f24fc4a24ec3a9de3b0c0948e42a9df04b40978e089a673ea46998e3aa9db156c2514d7980e201cc9484a6b85be2cf2534ca6914d52b3e1d881eb157f43dc6bc8398950b01bc0a5494594ee2a1416f894494d72b3ca788abe94d3) (q (ReplayFast.packedGroup 6 0x1ee670c85970b8e01641268783052a1ebc3d687b90ede48cc20d92b129be376c8f18423194d1ec68118d350bbe1ec48ff40919b0602446c98c6f1a3a01ec9369283097e134c6c78d970b3249ca637c59f00b2171c604d3790f5902461fe841b0d521a9c10e8591115615a482a8d1d0b2e024256ec54d07fa1aa428e83970a260e2c1c8821d0ad622ac8b88c091b062b74348833a9813093498193570ca248f23e4c54d178e09345ee8bcd26064d5c3e4856f0ca22f9a3e4c21d0a9a2f342c9851307fa1aa428e839722e22fac1268783178e2f741ca83830f922f54a6f8e588f934d5c70c8597049a4c0c17c844b17b212b45f386350c8e1f2497a454d87fa1aa428e83970a260e2c1c8821d0a9a22ac8b88c0900f20d0a604cc09089208742a688ab088a110463786a907fa144c28e839722e22f641c5839108460d0a637c21d0d4e1aa41fe85690b6e165c455824d072a14741c885190086479c0538245052a31bc1a0924f03ba056c0139413016e04fc94f8d25193a31dc6b784bf0f4d31be08d8dbd1bbe04fc6258d511a52314602f8b228e83493c0ee83228a9b302422284490b2216342a7857107ee0e2c1c883292636014c03c807b00de2f045ec8be117ce2ebc2cf90b717ca177c161854d17d61a1419c454d842e18d42a6874104a106661fe824d072a14741c1821d1872029c05b82b5004e06641204c09978e334a004c21705f2029c0da83f7072a147409f8141189e306405b805f004e36240a7800918f92f1e10e858721352316628926c8deb015c0de9016849b1bd48f8824d198d22ae35486a707fa53ba18ec337194d0936126831d17711e1e23b8be50b721aa435284790c220b3c5d7431d863a1bd41358cd2863b1bd418e825d1c310c7637a8267063a22ac6b3431d91560c723c2d10326b50c768138d93063a06d40e481c3037a360c6378c950962449a18ed0271b2610f42ce805b063a42ac5e3431d8f0e1e1438187b5011a31248fd802d1812362c637831d118942ae8138d930dea10f402d90ab192a0cdc6cb921f1b0643bc60485cd0f6a1c04046802d18de0c7497750ef887a4b1462450ab89861ea46c186771b2d409e661935b0ade10f492d46f5996e093437a8bb8a0372f542258bd88deb42ac903876f0f5a1bd421e915e8deb481c3b787ad0e721e5c85590270dea4cbc20190ef1b7a406c22791448deb1bd4997d32f26b715c42249218a65f360c877c45121dd1bd637a856d0b9a1144a6f8ddaa04f481c3b787ad0e7e1c04855859f204e1a4499785c700b215b42b7923d1abe37fc227925f24463092997d0270d22481c3b787ad2156167c56e85c6a563353493291f31b92367c9c38c46a16b01441ca8383216948f62b6856f1bfe537c6e644078ae2101c8819380a44b172492c953aa40f42ac2cf805924d5457e2e690aaa17316dc6d350b78d520e541c586a50b6e4e1c1688610a16b4e0ca5282b4a157409c13a8cd2a1530a5470c859300b235542db8def215230643ec8dc1025e2c8a854ce190b6e37bc14a80591aaa42860948b22a1371aa435383fd27a54156354851d072e144c6cb8d7b07fa45c2048c7b70121411e015812b0115409e12694aea047349468e94df1a61407e02c90bca037368c6c18ddf0b6e386280bc44926b53dfe21e84491af53dd636494469e7f376421e8bd88e971d2c6c184411b793b466b884391ad50936126827304d232961c8838b06711d2e222844b1afd0936768826904e609343a58ca49c6b38d46634f0b885e331a3a5c38b07221d2c19d4edb9db610d42208d7a9db7367c2178d7e8e971d2c76a86691c313b5676a842f0872360a76acda3088a35ea71ac439199d1d2e021932b1c6a35ac6a48d210cd2046c70c8d7b0cfa11046dc8d9f07b604fc3a58c429c6b374c21784350cd2386468e8677241e38d43db4e598fb20ad271ac56d0ade2b746e68e0b901a37fa652c27719a5093613b8e59194a09346d34ca59cb209dc71a876f04d2483c696424d84ee09a472c8d551c6a1dbc696824d194a382c6f785a51d570afc1274e0b88523aaa126c6a90d4a018c99191f30b2e09347058dee9cb309cc134838b07220ce41348e591da2374a72cce350ede39649358269196d3b461c8838b04d209cc767c4290675396672c842904d2331c0338cb69d5b34940338d9e9d5709cc99083fd04ee1aa4353821d0b6e50bc2b44e5987220e2c13482730675394e2db86109c6b09dc3d685cd19a5389e2da86109c331aa4353821d07f6164c2b445758aea1012705c2bb0c2137966fd92611b15374e2ce859f1a4136066d5880d1b3d351e6ed880d1b79347e6948d5124ca312a5d8cda71b0e10c45ee4add8ae215bc6c9495380da09b4052495180ce0c9a0ebc1d701451f6e14f91688f831edc93247bd80be0af4193479d80da010c13480a48eaf163c86643278b3e0c9a0a2c04102891d561e091590c0a1c9c997472d8bf218b238bc6c91b0108c601c857d04611c1e14f872c8a931bac261854909ea191c3e4879c8ddf01ac020923c8a8b1c5c3de8e8886930d243aa86ef0ede1512377c7570eaa1f243b795308007177400144dd89ba4f42319c5490c8d17a661f86c50e0e1cea26bd15f241d000e2eb86750b5e1a0433d80030026002c00884d7009e0114319952f04ca1f6c64b86210c360a4c99c85e92a36) (ReplayFast.packedGroup 6 0x16745709367198615c48b082b90f5a45ac9338c5d185e321419b82e718d130be277841b0a26146432a84c109c62bba570c06109de146425a8091049a2bb23d4c3172592194a375c1c10dd501860308cce8f0b4744574406181220934030853715e11dee36d8ae080c301843bd8091049a0e0c1c586a507da339c8e88ae080c3142c27f838b07061dec1f6806100ca15bc048824d0f0a339c65f8091049a1ea47bf8c4b17891ea6289838b041e4af464447858b3a1a942e58af315c21ebc36487972432366a030c77b00c21e1466f80610f51226602d802d038602323d4c67719c51e16048824d07060e2c6b88de31bc219cc6f38d5107d6312a3bdc06119c61a1403088911bb2378c2ce86791bc2360c6ec80910ef631e4048824d0a324d9c25a8aec8ef715c43bd46e3a6ba061a030c0610f0a330c37185a708091dee3bd8c26880b02442b885c50f5e1e5c20246e391221ea41268f7f0d22169c1fc80910a3237cc5ee857b0c6a22643b98aed09763c2c2c6832f1bd634b410b86e30bbe37bc30e8bed8d5637da44cc57b012248623d4ccd30122169c2b885c50f5a45ac3d48c888f0b169c44880911bb2360c2b88785194247f43d447859b0622446ec80610122169c94787ad0ede483c1978d2880c3333c03080659122334a030cc2f012209343528af30122169c94787ad22d61ea42b880650f6a1c0403086b319ce169c048928f0f6a1c043d6916b0f5215c4032806117da0fe431185370f0a22625f6c24d1efe322244cc091251e1ebc2b8824d17c222643448be68f0b169c3c2928e80c3405c030861d19b50186048824d1c0e32bc69f8f7f2032358c5f68c5b00c200c46025017812209341c1838b0d8e1b241f68ae0985f024412683830716359c6178d9b07d63514625c3db15c130be4488d871b06169c1fc8091049a188c30e85371b16363c2b691fb0f5e22643448d929133177c31a88992435019603390bc80c3093402d806500c2312c5d78c2f1eff010c1a04f0b809a4d1a640ce0126ce3202448c24d0b0e024435486a7043a22446cb4925996e1f2615f8ad08b5f336c23e8c32847f0e541c187c8812316bc785824d26064d5c11f8091124a492c6638bb90876333a785c23f01223ab66638bb90862330a637c24d0a3a11bca67846c924b0e0c1c885190ca252b425c45af8b5e334a3a0cf7f17a210bc5e645af812208fc2a6ccc7087a2ee2120d17717aa10f46cf423f812209341ca83830086153411f939d04824c0c123858d0b5e369c76d8ed50e8202a43e4c14105691d06036806b07160e440ee8c6f1ad516be126823f2606010c9ce854d00d601b404885af0f9205040548cc3085e10b46ec81dd194916be76d8924847f15340348091047e006c35486a7043a1d0476d8ead1b3e310c6d385870b5e15a2756c54d012208fc3a08edb00361aa4353821d124a161c6cbc5d10ad11d062a6806d047e09343c191311d5a1d04034806b1b2e02a41c58391188e10cc62581dd0671365e3a0824d0a9a08fc3c18e1922623ab40548403071601b4035839108f211f46e485ad19a631bc6cb4741849a02442a6823f0f0638648988ead015201a46cf8c430e82369c2d7c5ad0b5d3ab61ca838327c116be23d8dae847f02441268395070608fc0548141198e16bc2178cc30f06203415a4e59849a42d43c145af81221534034806d00d6006c1c586a90d4e0e4410e8e590b5e313a72cccc70d521a9c10e8cd30b0e15a42d6847d19b508fe1c5854d00d601b400d80910d521a9c1c8821d047e1d046d385af8b0e15a42d783428e831534035809100da0e2c1c88c6f1ad607743a04c6f868a0ce211fc54d036a0be4036823f087210bc6cb834509ae0e0c1c88d291a3a07646374d9787060e443a081dd03b2359c637d1eb06451d0604885191daa3b449ab83f126b108fe2a6806b00da08fc66985af07160e441a1436387220ce211fc38b072a1534034806d05a2024c00d824d0d521a9c10e85690b0e08fc6aa836314d115360218091049a0e541c180a70a9a0fec2aa8245048e31bca4582b50e823b543108dd91b4e10b46c34741814e0e0c1c887410d1a334c78583fb198531be1c1839115ba3b6c3a0868d131f369c492cd87085637022a6c24d0086029405383950a3a0e0c1c8854d18fa24944c78c6f2605249628e8395049a010c052854d18fa0074053809107060e4410e8add249e0774492941324a20902492c24d0086029c048851d072a02942a68c7d15ba077492783411db6046c35486a707060e2c1c8821d016e040c3e49337189a249414a85691b2e330c2158cc69b2f37046a68d251d5a16b45918dc898fb522c09f80b68a9b093402180a70722146410e80270a9a263ca4587c91b12065c0ad498f849a010c05380910a322b74981898f26ad31de22584331b4d2b7656e8c771b4610ac6de4c77887e10b46cf4add9af635fc2198d828f9309341ca83830482091c2c682b48a9b0d04927815a8123153466180910f9209348f3839507062b72637d1eb0e812b763c193e1226102462a68bc70122361c3dccbc7043a164c4558d2d049a42a43c140918a9a113c2288add01211ec68f88d1c81230ff412686a90a3a0e5c289821d01221e0c2c993031c324d5c14a88ab22e20be42cb85b70f621ee46ef8e05095a380431a86470f8e1dbc8f184231955)))) (q (q (ReplayFast.packedGroup 6 0x14823d2c3fd1912000c202453587fe100429a852087eb001c1fe8fe518ea10b46048ff8800f2fb41fe83fb19863f547e48cc10866312c7e6400387fa000c7eb86251fc9000e65583f50036004c218842d195e3fc47fc8e4f00061a3434c900f201a15ec31a87a50c36188405280a706824024802813f036a3d4477b805d098e001a3d2cfc704ee09c47ca8fa1007a483c3d2933c995f32ac21686930c4a3f9a655c3fb1faa18947e54c89887e10ac7ec4c8187fa0fec6408fc9086a3f3a640c42b08823f6a63ac3fd07f63f542158fe498df112494b4c6985da0ebca0a4c09981233246658c4b1fe12fb662b8bed07f614d46618cc121d9315e1fd8fca989714cc8764c138d4a14948764c098a6e339429b853119ce43b25f6c3fb1fa91c1e2bc8706978f41142638f58865b0cb493f4b8b80da4882462c11d010d022e02a8125089e022a3edc0570fb5224602d802f23091f6e01781bd01191de661383070ef11f261d693c88f73149c29e45c58aee5312202c4051fe63f9c21a8fd8862f04ec0e981dd0b8a05048f8833109d20c5c5c587b18f623d142628fe28f63130c2608f4e8b8b0d842e246f588f23bd22e2c5090dea078c2e2806d043e00fc57580c9032e009a2e2c13b028214242e247a98af21f6a3c1c36103c51c2e28484bc8deb05cc50c814103b204ec2e2d1f1062e10162028fe908723f5a202c44b08663f6a18bcfd91dd611e47f3424d8b5610dc0978c56825701440048c1326d102462de869e801300240488cca8013396400440918122002412693030f0644c49ab8317072a0e0c2028179025510161c183910ca20c8a18bc00926ae44c4048824d0b261e0c1ca83830a320fc478584b903ba04ae9f080a8812317140048593049a1bd43d48f0b0f6204ac3dc80091c32165c048824d1b56369c63994cf0b5a16cc0168c0d1a9236bc2028d2082571ec412680090b261ea47859303062e1bd470c859701221c2c6d98c730ade00b40958d49080e171c69087b50e02229c1978c988e1708740048593115632dc3d880590e151ec612680090dea17143c182951c3202445f08bd1299e2f1c2db8bab178a2f745f2812d18b646023d4c6f50012164c1fd86a90a3a0e5c289838b072208743d88bd111561ea23d8c6f5001238643d885bf198d1ec609586f5049a00243c182951c321ec43dc8da71a9234842d68059164636ba3d8c6f501221ec4a8a8d208f6300242c983fb0d5214741cb851307160e4410e87a9a2e20cea37ac0091c32164c1fd86a90d4e1bd42d9918f049a00243c18487245e44c237ac0091c321bd42e2824d0f061ec42d687a91bd51ec62e28009049a1e0c23b8dfb0f5317e4898412b8b8a0934097812b1ab2533c60146f58b86171412680910f52016c3d88d311a2e533c09786f526c11ec602d870b81221c2a37ac09100561bd23d4c0911782019c38545c58bd6171237acc192a2a2ffa2e2c24d00121e0c1ca80912262336450c45919e1612e22bacda708ee37ba203c59f025e4892202c2bf185d06668f88d3080cb1a5c6d1406183ba029a01bc4070ae90026004848700c9002601b8061001222446d34009806e2f1c6aa80091bde02441268395071647c43e48d2c801300dc5e38ccb00120ff435486a7043a16dc2b485910c3a2fb46f9403780c200dc0cc8d7b047f2b846c74199806e066411f43eb80d6534211fc061198e08fc5708be4847f4a1466d4199806e332c0048061047e36bc1f581991b661aac30e8db887d701846d78091049a0e0c1c58d6b0c3a35241f58c4b1b7108fe01b8ccb001215b4048823f03321014700856d0b8a34d42cf8059181231d22e2c3311c0a166c31a85c50f5a484c32d84bf24d9101635486a50b6e184415d91f1012232dc02c8326847f00dc66580090ada08fc570809107160e442029129118a0ce2202c5bf0b7634d480f8e04847f00dc6658091080a167c2cd87a90f2e17343da8701047e35c46948de30dea0cdc65047a981224b32202c00901221014203c7970f5e47ea202c0090ada02442e487b50e0208fc5708dde847f02440188c2b0ec608fc638840519bd00de01b8cba880b093410e859126ce101a11fc24d1ace35c46ba876326ce31aa0ccc24d0d4e16449b387a8806f332c00485eb049a00dc202804300de479c09f823f033254741224405999600dc2cc80090ada02442028bcd0b921eb43b787b118bb0afc37e44058b32101262dc2bb057e37e45e04407915631a201bc061198d002603080091af636ac3108da7012200dc93086171b5d00de2b8824d299e303401b809125290026048824d0d521a9c10e83fd178e101c6c38deb299e163460c88ab0ad2355401b8d2d0b2e16dc6f782bf185e2f74021806f23ce00241234c2f825201649994407880e2b868f890b6924b4b0c8b94407880e02441268395071608746c58d8f1a8a16344558d1d0f930b4c3e444078122093410e89251bca4984a67858d184222ac01b84071a6924961fe8091049a1aa428e83970a261a9410e89251aba35642c691711ac2188c6b186b315e524963d6876f0f5e1e5c048824d043a24946fd94cf0b1a308445580371a6a478c65584231bbe1d8c8b98c80924b47c41ca838b05a6024412689248f531a443d447618b721842173c76109150186030806598de02441268aea80c30244126806100ca) (q (ReplayFast.packedGroup 6 0x239c35e8003000e1fc42988c810d320ff400d801307f617740538d5d122a110c2158e408fe3001c36394228d7b089c2a5850511f114d629286bc804b1fc4012853490bf144c29f484d81aa0aba423c3ab27b9067e0cf8226908b0eb49ee48338786299a414c36d284d209600d80130145146e36d851a86f30f0c1bc45358a6a3fb423e8ee88fe3009429a847708f23bc22d7c5af198d158e36d92d48abb00247c5829f1a99067e36e819e87eb0e546f343ef886a113c736419f8a960fd429883ef0a16067c1ff88468a6b00941fe8fd71dce11ec7ef43f5804a0fd42a543ff87fa0fec75688d921d90fbe0f583ef21da152c298802507eb18bc34c80aa87df0eb41c583ee804b158c2ae822707ea223401286df1be50096113882507fe0094363853e804b0ffc01285350c2a51fc470453587fe00941fa81eb104a43b41fe83fb1b3636e46ea842b11b90ffe01283f503d620948768f51108a2372012c3f503d62094876802507fe1b2462b822707ea0e0c0fc888d1f1200241ca80130042187430a82b128fe039a1ffc3f5044e22340f5882521da3d4429a86c70a7e21144804025844e0fd40f5882521da3d44446854b07fa009400d83fb07fe1fc443e84ff120206cc48f88450322327464a842b1931207e36c853e8fe31b2429ac535044d0ffe1d08f51044e0fd4446854b0bfa20cc40f86c9077a510c3f487eb0e4e1bdc1ff87f118120c4409383e287ff3d441fa822709260ffc414482590be089c2918f51004a006c29381b30a9614c41fe83fb109a23a44358825117a06447b18f69088223844858f6c91d3089c2a5884d0a620fd444688e9121e242c64048e9844e21343648006909b089c1fa888d11ba2134480485f844e148c1fa888d123e23a4426c6c90a69211611383fd0036004c1fd861b0926028c5d843f59f422134113848d28fe17ac0688c130c2a211442f86c907e93e864268227091a51fc30a93b49f2b14142a54f8d832210747a24f89844e158c2ae93c30c213e1e29286d30a593dfe7d783db1f813d461138e598a16152a3e4c6db0f91386604f94b09a1b3434a904e07875a4f5a6fbc3ad0d8e4f5a6f9c7c90c213556077933087ff0ffc1fd8d549bcf002415848d987fa0fec46c4bb18e822ec26f2c009072a0e0c1584d61aa42432ca554d1d86be5152640cc8107fa0fec7e58fd7085e3fa2124c3b304912f1e21e8e6e97531a4c3408a12922b0ff41fd8fd71f9610c4721490b87fe0fec30d861308d923f61708ee091df0f5468e48d997522eda45ec8e9083a237244fc3ad248921661df9394902f0024982424981aa43d2113c89f122a089c46c8cb910b1089e12482268aab1b34338424987fe0fec48588590bf22f1a113c2f90aaa0ff400983fb0492379c2ee82271f123e1c47e8f8c844f34fc47788bd05c6205c2b1855507fa0fec113829f10b235842fd8fdd1fa237947fd4de785f2004c2aa82491f060fec7d2857f07fa3e9c2ee8fad1bcb10bc6ecd153238d363e16e82871acb03f46b24d6187fe0fec2488d5581ae11ba69fc35b2365347630782d691fb10bc47e4ce581ae07ea5dac2ed07a22ed2662c4311c8d330620e8fe499570f1419c43f587ea211a62bcce719ca43b25e3c0e108e523d61e89252912f09dc123488d83d6304a2a5c6d90006152c2a048058ca61a8a32fcbc72075100629184e48007000c47a86db27c6067e00d8013234e029a001c00311de22340018c57000622346558897087210b432f88f507fa006c00983fb080200842728493014a028c402819f10d6044407b85dd1dfd32ae2918c57883a23a2446c88d18ae197c6628caa911b315c00185dd111932ae31280aa98af0fec1fe8fc9112e11146aa465f912e32ac1fe8d61112e10cc62b40038cbe1b1c44b8d3f086634746c780031981363e44b8d3f0872347432f83fb0c4a3f3a6bdc371014535861fd8fc89a7f0fec68e83fd1f91347632f86c7112e10b4222843f07fa000c7ed4cc591ea09e46b0465f912e197c69f8d1d1ac233126b1c3db1f4d35767db83db1f4934766ae8d1c9ac323d400d9221002602941fd868f092612f448a4d5d888a10b46aac3fd1fb534fe44b88f507fa331413c8d1d085a11147ed4d1d87fa0fec7e784391f913316662889707fa3f941fd90109a2f40447f24cc5912e0ff46628fb907f633262168fb6998b0f6c1fd8cc5085a3e92662c3fd1f4d197e44b865f19570ff4216843f1fad197e1fe83fb0cbe225c47a8cc1198a32ac00d88f507f6488434784bd0a822452662ccc107fa0fec13c8cab99560f6c8178433206133061fe83fb1982416c2259056998310e4219906699570ff41fd95370866412244bc8970bba32aa204c29f081132be1e9947699570fec7e68cab085e3fca655c3fd1fb1225e1fe8fd90026006c47a80a707fa1074a9388969913542c21d8451088e416a5f6c42d087239ca47ac3fb11ea2fb421d8c75885a38fa625c4451d012fb647a8bed07fa0fec2238fc897db0ff472048f587fa0fec436cfcd1fb210c472247a588ee401a29ac7a50db23fc41fe8fe511ea001c29a83ff0802304c2908527120221b423c8477266123d636c8ce68f4b001c2a5c48d11e914d60f58846800f0ff41fd80070f4a14d42a58cc5085630223d2c3fd198e10bc215800319a514d61fa800707fe100429a87a50a66) (ReplayFast.packedGroup 6 0x32cc6718cc7199e15cc90f91f5296515d62ba8bd080cb114421e80648aeb10e448f455d8cfe09b45c5855d0aea02a40ee8ce3199e3184661859b057115d6136806d291615741ca838b027e15d46fc9189064e173634b8ed48aeb187416b455d800609b45c5806d043e0e5428e83910a320114979832f18fa4b5a202c0090ae615bc6874317a702172c2cd8d3c8333406c22784511b7901861368060800b001465d40379db6263a002c91519ce146401b8199008a0c5c911940b0c2a1014002826d00da2e2c05381dd0d1612e2002c51d0a2614640028c191822112c6044005801215740028f8b1a06112c5d84005806a0a742ba8dc11a5a04b415f8b2305ca00145e7874c8aeb32dc9b1872b0ede1664755455d801237bc6858d350ae613969b1859f25ed101648a8037062e488c6738615064f304c66d8cd3226a2fda18bc003006e066402289150a3a10142ae84e5064e09b44a98b8b014e077418b84710ae9139602285130716534c05190cf000601143a58513071604ec08088f1041e22c48d14327880a245401b8c130e960e541c586a5064e0aec16982d10bfa03bc9c384e5053e37ac6d58d310ae62542272cb21266229e2193c915006e0664609855d080a01143a585cd064e139498b8787057a11e4580829f1b551e1e23c8d20864f4c5c19345cd8a3a0b3c23888f116390c9e3528c4f1876314c6218573053e019c1938b2107f629e22aec405122a066460983950a260e2c352806d00d601a410982d111ba025461984e5024e2322272cdc11a4a15cc3de440599ce245401b819918261d2c1ca851307161014036806f00d601a43c3821305a213942e682bd1166157414f84791b5522ce4b080f714e517364598c4e89cb304c037806d0f0e0e541c5806905a2144c035874b0a32025434b85cd09ca2aec48082bd1885101667389150d2e1012459cc47086a310a3c3cd2d1a4210d46924405a62e10122e6c55d053e31dc6ed45758a324a8a167c513071604ec4594199806e1d2c48a8ce70012066424d85750b9a3e2c6818bbd19f6113c560862b04fe11e41678c368b9b00244858241158209fc2e687af225a1e840178bd50f0e2f42487c59d25cd242e6e08deb17ba369c0978579112310dc448457589361d2c354858b244617ec30a890b0aea3702485c0031216002435386a5048222c45908ac1291209fc2cb825925ce2c043d78605225a4d8c610490b8012243a24dc0090936488c30a890b121f3e2c67d84771a15242e14e8c1918222eac60b8c0c893700242ae8be3025e126c6838deb26be36aa24dcbe300120a7c6818cfb0ada319c2ce805b0f5a11dc4858479186e0b3c9bc8cea859f1aa435285b9059e18420ccc037122a339c004849b121e2f8c0cc8d03053e37aa5f1c009177a0a7c5f0419999ce245401b849b121e1574004844f17c6341c2b9802f080e06625f1c55d089e00242b6829f23e233ac3de862b270e30da2aec55d1b89243e004890f17c63e2c5ea8573005e1e8489687af0b8e166c6404be389362f8c9c3862a97c7243c3a5849b17f647c45d78009072a0e2c13f82d117c62f025fdc44f025e259431593870295243e24d80090d521a946818dc11bd62f742bc812f005e45a439787bb0e9e0b9415d92331ca637ba478c00911e2243c68348f1853e0a7460e449b8e96002435486a70b16488c2fd86152a0e09fc62b849b1f162f546088dc91a4a04a415f87f089370e541c582d311e200245e08ceb1a6a126c5ff48f18012167c64a88f1177a342c5fd844f057e00ac61748f18ae60a744788baa992b2b0455d844f057e2f9262bc0091a0637045ee8c191bde34b4097829d1a5d1d2e004839507060abc91183f4806f2454669803719ce002462b8f8b1afe18546e485990e964baa640c67f1ba1315e01b8ce71986185466d8e03182700246594c098d2e2b5248fc69717b123c6227802f080d22ce05194d3235900de48a8ce7006e361c3a5800919ee362c14f851d08da0e541c182b116391d2e34b874a806f1474236891519ce002448f85771812165447888b3006e3e2c2ae803d293d00de45980090882249401b8d0e97631a5c67f48b3800600241ca838305621aa43538d031b820a7c58e88b3085618ac85c856891e3000c28e846d00120e541c182b10d521a9c2cb856911e2340c14f88b291e3166c5d888f098131a2c6734bb188821d2c3428dd0924b15dc01e829f2611247e6e28deb08821a2c0018deb00121aa435385951bfe247c2cb859f0ad2087c698491f8012341c01e89250d2e376a48ac69519cd243e1508bfa92170024685829f1bf52406560841d158d23e63cb92e491d3163c45548e782824a1a470c11f0fe123765798ad107f629b246cc04100d622f60e780a2911b0e2c1c88655067522061a38d6090fb125c27c84b490d733e48658d26904b000c1e6828b05da43ac6e781f107024b640138d7911011fc614e8cf08d7b000c06494fe8a97000c067927887ff3d0471e81b71e3105160018145004e0ff6062818081d3000c2c694be817f000c07480be844f003c8f040038006089a1fdc4a10f464562012c35326390086171874880370424a3d40039cb2089c1fd854b0006006c01085310a4e044401243fb800620947ca83ff11f1067e3f184a080270e741a383e0800f19ac68e4003844e1af40018505033e))) (q (ReplayFast.packedGroup 6 0xb3e1678d768123000c07580050332162410f85c30d521a9c18e858b012215a218ec00501d615cc0cc8253047e170c1fe8dab0b3a471c3d6916b0d3e499c18e43fd80120e441c18005064203ac2b9819904a6162411f861f0ba617342ce91c7009e1ebc3d687b5225a45ac380822d24ce32fc001821f060a31b46128cad17ce01dc0a981cf004e0ff4051461f80120e441c18005064208fc67386d916c5094e2c4823f01d60014004851d0a26146467f8d710ae6094c6d191c70f5e44b48b18c790966378430f933d045600d456a92231bb60a7c6a84589847e03ac1298c131986331c236c5731bb1094e8f88198847f0664075877519ce00140758199047e1904004856f04a633fc30f91f11b46167497b8da3086a170c79f800919fe08ac32d8d5084a708fc32080090ade114421c844b23e233ec3a68bd11b3e20346d5861d1b5e16648ff87af225a08ac14f8d48847f087c11f8d711da235d422288ab0b1e359a11fc46d04a6087c3a584390896111411f877b0f0e16244558d811da916262c785891b151e1e6e68e0b1b2508fe2228439043e1e1c455823f0b1e2b84700478780061aa43538ed51b6636bc2c7918e8ef71d2c21c80090b3247c476a8db319f612cc63991ff2266458a3a5cde10e961dd68f88ed48e97000c0048cff0ae6087c35486a70b1e12cc2b48c790b2e4be2236c21f08a210f42248de11b4623a46c14253843e2f645f38439088a2f444748bcc833303ac2e1800519ce00241ca838307221e1c140825303321d2c3ba846d0f7a2ef45ec8be7088a2f342c784b30c461f6418f8bb317c22eac15b877a8f7b00241ca851d0706144c1c8851908a2112467f8de11b06163c25986230fb20c7c63c8ddb056e2b543bdc30305462af23bacd7108a22f223a5cbc108a234a2236c39107161d2c5ec843908da2f4421483388e970024228843d19fe368c017933d08da1cac214876f23c63282129c0eb0b860014004878705020e0c1c885190ef60c842028adb0b9a1dd43de8aed096a1d2c5608253001233cc5e48d19005e0a7c2038d731ade1194864425380120c145de8ceb00b2094a3dec405001235d45f38d0f1bc234e4017938124b231c23bdc00507220e2c3bd8ce68f0f03ac002838b07221e1c6528ecf1c691e1e1c58005001203ac2e1827d07221e1c37783388f0f0014673800907060e2c1c8831f15b617343bdc67306751d3630f84390ba5187e6b883051bc1177e65f830519bd174e6d983051ad511b61c58391067503ae6698ce701d61a4c3538ce7000a11b434380090d520e541c185190ba6187c2c28581096a0ac42ef8d510eea2f146a2844716bd177e28c84b500121d342ef877b19fe33dc2238aec8bbf146425a85df15d91dee3bd829f1bb6362c6ff844727351dee5608abd060a364c2238de08e9b00245e48bbd17c647745f3461f8cf60e2c1c8861f043e0cea30fc0030d4e1aa46cb45d3800653e42e945df9ae2359c2238bc888db00241c1839108d903ae669800519ce00241c1839101d611b6343832081d7339c0028cd30e9a1a4c0358687070614640758585008a4adc20b84b9039e028c4a091ca81d7000c1c186a70ef6002435483950a3a187c31285d70bba1744158846d0bbe1bbc2b4855d07ca007c075474d99ce001433d874c8ef71a4c17c86870b9a01041c185190cf61d3403581cf02a6472c051818712824adc25a47758012350467783051abd1d361c8838b0679173600485cd19e6343c1838c648bbf2c2c454909b15b917366418305061231aa2aec00911e233bc60182a31ab10c5e0368271249d0b3e0048d1106063212032cc410eea411a002c005122a334a002c55d19760b3c673868b0cfe1a5c202800508a201946f18d2915c2166c6ef87b718b90016673855d1976002448a82cf00fe09fc002861d072a0e2c1698ad1062e1dea2bac0592a790c5e1c182dd1582188c1fa42cf8aba32ec002891519ce0c5c16744e59a6e028a18bcae100121a2c33f8405062e17342ba8c291a7a1394688457595c210141ca838b05a600242cd85c70f5e15d4896874d19d515d62cd839507060024157806f080a2b843d787ad225a1dbc8f1862311e215d42ef936322d2308400091f28bbf085c0048d0b1a1e0afc2ef8635114a486a2e6c06f18720dc447345758012329c68381d326c6239c60e4317880a0e541c582d300122f0413f8beb17ca2f9c10b859f18b618d42e388850f5e486c31185df17c10b3e65d855d000a339c18b85cd0d161a5c20285751daa374c0048045059e33ec69085c70f5e1eb4896876f26c649946068c430282119c8d542cf9daa01146e980090a3a144c28c843919fe34a42e387af0f5a44b43b79363186a347c56a82bb00d20b3a32dc00919fe0a7c32d45cd8e96173232dcd471da90c5e65d855d000a2454673868b0cfe1a5c20283170f5a1dbc32d8d3d241e36d232dc5190a26138c32d85190a26138c00483170f5e1eb4896876f0f0e33ec690936324ca478c6068c431932050401f806903a6028a3c3d16b0f0e4b8c6944787801213049048aef2332014c1b88ceb11ce1d369b18bfe8cb7002413f8bd117b21304577455d9976001448a8ce7001219fc2ae91f10e9a2ef45f58bd10ae6166c2ba868b0d2e471c5f38bd90f5a18d426092130cb51d3667391f100ca339c33f86970012) (q (ReplayFast.packedGroup 6 0x28c4588281010a392471b8e39045a1cac3b7920f1c8247b4a3e80fb0852109c71481c11c8903ee431821f1c720d14111833b1c9a0f3490a88a3021e03ec706427b84f6087416dc2a11f1e0a747d742a185460a847c1427b85b602e417782fd025234cc1a2821f043a188413d8f971f063eb4410808507f90bf610e8e37053a38ea177c11b0022006405142db868a087c111892917a220d416d82fd25220bbc8df83c510b620f4435884285fb20e410f8223125220d410e82fd063e073ca7c42fd843e0dec1d488430e2e0bee47a885a85b72f441a2821f044624a408d821d10822f641bc818d039e0edc19d865505f60b6c333885a85b720d410f82210786080c39087270fd21aec2fe94bd107a2f5416d42fb85fa0bec78943b786f206341d1883502360edc1e68203021e20f439080f5050e1ba417e8ed886f30e8c41a83450236087c111821d067246fc1e8810f107a216c07a82871dba0bec1bc4bd997a220e41a294f897ab0064a654bd197a202e41a2821f044624a40da80bd0236006410e801f22762f4c71b811d02223b725e9c21f044607d40fc81cf06f60ce25e8c0b9287e155c2b394570ca608747c8829d1f612f3e1e283ad21ed03a61e6828b05ae07ac1d9839905e60bd407480cb01b6009a5e6c77b25952f265e48e2f1eba070c7884bc9979238840de8f2c979306e40db8e688cb70b5c32d82d0904b02cc4c8463397da39b21fac2ed104a1a9c00483f50c660c825e2c015001603925e0c66b29b92ef6905820297670bb4a10420d802a002c106432385da0d4c1914bb18a4e23c25d5c3bb05c236a46e14b5f87a64972241c489083a120a591c3d30212082a590c3d300052c760c685fd22a90f7e16e83de961b1b3c2859440841b149c3e6810504192b8600e801711652b760c88f5881d30a2c0744ad58516443c074c2d121ea03a415746c18a4a1b5c1e586c095a30b849064acf833e1d92435c6c910d52afe17193148007149c92e8003041d2af604f81e8957719ac0d192ba81830a840604a73815e011c001498fa19e0dec0fc45df8ab20d54176855b0a9e177a4b0c66717e1254e2f085fa80ab0154602495180ea448248fd26523164e7a462c0550056231248acfef1dea0494726490b8cce452a480c6d9221523e629191da91e3123c29f48e9832e068435e48dd827a46aa465c437272d000e00190d08fff000c3ff48c7800636b2459c003227122be0018d229157000c55f48a580062b3a44bc0031b1122360019342910b000c8d147cd800643e23dec00324551e1e0018dc68ef7000c6c647758006353a3b0c0031b211976001865c8e9b000c8cd474b80062ff23a0c00317e5196e00194be8c67000c45746238006232a30fc00317a517ce00185f28bbf000c65145d38006323a2e6c003193516be0018c968b13000ca444569800644422aec003282515360018c8a8a3b000c3e644f380064aa2261c003233d12ee001918e8937000c2b440278006009a202c44326d90ff62cf8059064f49ac2cf831d8ae649da129d11f0ab21162120d11f2242156426f84d908be1054a78800d08b2451a11fc13f21d1084e2b7863325810666026930682b7010c44b40eb81d631d472040eb888e10ec7e44091895e074496e4037895e44fa002c005006e0244673888d0cfa338a01bc0eb0b860014004823f050a00dc0cc8dbb0b72056c3528af315a2181466d419981d6170c0028009047e0a140ad80370a260e2c3528391033201cc10988dc847f056c01b800501d602448f885c307160e44036831d047e094c12091af0b5d0c76036815b01d647c42e182530482239c6638cdb08ee332a129c03704a509061938cba847f01b40ea809f0331056e00480050122339c344823f01d609048f8815a84a71aa435287608483339c07580910d12101433e861d0c46094c2e387af225a002465d8cb32a66335a0adccc7086a332a01bc0030122339c34480eb23e21aa43538255006e056c8c782411975056e0758ce7012219f41298689080a00242e387af0f2e056c3a08cc326b623e45de415b99ce03ac2e1800507160e0c004839101221a24190867d02b61734257804f22ae502c3158467067a07e4a8c415b81d6153456d403780060e2c002825500120e440488ce70d1203ac10f85c30d520e54353851900da493c18e82d70db200dc8fb804502b648ec0524037870601b4048924f000a173400483910642339c28c84bb07fa188c131803687fb0e0c07585c300120e54158862b29161574586431d80061a2433e918f067a47dc30a85948483170c00483950706185430e82b10b2a090424d8ac0806f000c07591f10d4e1aa410f85690b8618ac2c5803716c50b3e022841284a7166c2cc8e0483334b6c19e4091833247c4048423f8bbe32ca048c00304a6162411f8199043e03ac2e1800500121aa428e86a70a26146404892990b3a0c742de85690ad6471c3d6916b24ce0b3a18ec0030a321474004851325320c7410f86a90d4e1a942718aef17261a7c2c7918f0ad2342c12c88c6863b002426084c31a220b3e19b8c8c8123000c00281990b1208fc10f80090d521a9c1c183910122163c2598569063e0b3c12e8ada859f000c0758573000a066411f86a70d52087c2c480910b1e15a42cb85cb0f66448c25985bd04a60b3c18e84c109e50c766b5830318e5) (ReplayFast.packedGroup 6 0x6405188f703fe021408941ff843a392c46a40eb8236004400c80a30db215942af85570ace150424681ff0ffe03ac447821f043a088e2ee827e81d703ac436411390560446177822302261b64285811b0032007c3dc886102220bf607b8ef685df088c17793e911150bbe36382230d922584450422386e2045a089c113282e4fa440141d786e22af2089d41703ae1fd411186c91032044c965422383ae1fd4293850b0446155c00880190db24f1440380a5082e07fc2a2422383ae1fd4293850b0aae159c1b886d90bba4f1440241d78742142c0eb9417044652ac1b082ee84471fe41a2811683af1d9438f87e305fa505c1a283bb043e088c101818d06720cfc1e8865503ae206217ec7650e3e142c1b0941705de3f1c367880f0fe620640b98cd1069d0bbe7de855700221b1c2a0848d03fe3ee4403841519910a2610f80190046088c1e28289043e088c65541ff8abe006488f41d78d922fe2089c019003e2eb408941c18f623f647fb84c71e91068e7ab8f53202504760d1923e822f1774a26410f843e0874140883881f714a433240e38236087c0088019044608740e080e30c82045c08e833901f622f419240fb8382043c08e8223043e03ec08b807f1152075c49482ee83af075c08d932683af219c11188c105fa0a1c1df82df026207fc386411d821e045c03f80e30c82070407d821d078a0f441e783cd2a2e234c46d886705fa230445482e3265a349a087c1170382046c10f80110032088c00f80a3125204440e08223043e038c08b811b002200640518929021e088410f83cd05a1043e10e811b021e047407c80f710c9047677183051db9045e0e094f9022d038e0e08117043e087407185dd0501038e07d81c103ae0bfc1e283cf079a046c087837b0abe155c10f80110032159c00f80a307520c0c19f81e3247e19d4259910d023a0c7c07181710ca50c7e75c8ec51d823acc7638ebf088a1f82181c11b0022006405181b501f6070417f83cf079a0dec2af8223043a073c0d1831f221a0de41db8ebd1d623b0475b830309ad0ede008801f07ca038a1bcc11b021e087c10e8f991f023b7c1bc8f148753087c008867726560cfa08ec21f0022006400f80a303ee038c75c8eaf023a3aea1bcc30305f90bfe0eb821f0382088c19d81170cea51320ebc1c101f6046c00882210032088c10e801f1d9233747e18cdf1f22038c0eb88b31f620bfc1cc81f31e4e0c0c45482e311a50bfe10f8f9d079e0f34087811d1de50bf643380f5118107061af8116823b1fec15e88c2822f21fc07d811717ee047444581d71071047607d811705c63aea08bc11d0236004400f80e3022e07020ebc1eb179d07067d182e311160f149bf41178236004400f80e303d604742af8557044200642b38223043a070444582e319763e0c0eb82fd022e0f343ba88a503e622241818f1685fb00441108019003e0f3c0ce88a510420d1c44441179106046c08b41d78236087c1118339237e0f3c4418117821e045c43041c183d60f141d683ed21ee1b1c002411d81f6047408d801100320d84050882103ae382208ec11d0236004400f80e306b607040f983b111060d84444888b0236004400c821d01420bf472586790d16233c72786c911410bf641081d7810a223a0e0c11b0022007c071835b03d604742af85570ace088c445888305c60f3465d8774823b0d6c08d8011003e03ec16f8ebb01c607ac14383450442088c65d888b073e0ee45eb87650e3e1d6c08e839907a20f3c4508d2710c1047610e8f8303e60ec478b82ff111103ee08d8011003202e407d81c103ae0474449888305be3e8c44d8361091a0284699411d83ae070407d80b90236047435283d10c0643dc1bc883d075a230c17e92cb10ca0e6e1dd94e286f3075c0e0811b05be33d417ec019003e044a16dc35f1dc504760eb811b05b607f408780fb0172004400c835f1dc6047407a8e3d107a2f4c05142db83ae070407d80b90236006400f82db02260bf40f68d1324ba144c87b839b06f220f413d80f91dc50de605c910911d60b8c490821f04460ef41ee87650fc61b249fa86b685fb219441a8879221251d4364886885b70dec1e781f91069075e1e681c101f602e408d821f0022088400c821d05b60b4c30b94971a6609ec0eb81f484f70d7c41c41c190fe0d7c07d811b04f6228c0e083cf10c6043c07a8ee28383087c07d8f99043a3e14111833b06720bf4395876f03810bf601a91690f4215f47df86751f8509ee10e80fb1f0a087c7cc887f04460f345fa833b03821ce4896822d05fa3f020e0d20f08523ee207dc34504f621fc07d81c1079a0bf610f8221289a184c16941c184f621fc1a2811b043e004400c8223043a070443183cf12520cec41182fd115a028c41442fd8caa087c1a387fb115223d47ba88be85130a2419d41c184f6228c07a811b03fa043c6188c33038222b41e290f7075a20ea0e0c11b0ff63b8207dc27b068a087c11180fb1252218c0e0833b078a0f441e688ad117e21ac45141c184f6087c33588b70abe0064458910d038210747cd41c1868a09ec07d821f044624a443180f7068a088c13d887f043e03ec49480190abe19ac88681c117ea06344588863116e37d410041c190c6046c10e88a3021e03d47778ee71dba1d4490740fb84f621fc1a2811b043e004400c821d1046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185e30b8fee845b01640968fe3045a3ffc37e91f324ca401c9c38ef48dfb00bc39c912d26c61ea42a1cecb2446400a116c02f00b208b437e8ef5057a015437d86f9225a1dbc3d482512006150c91193291d951bf6096866da67e3f8a116c12d1fc608b42f4d33f1de908b62f48ff7089a08b47f745e9825a3f8c2d8802f22523d3c63d83278d323f1218ec2bd064e1ea4801831d1ffe184c31090071fde110c336431d8b3e112418e86fc8aeb1a647fb432780b21cac399876f0e0247cc9328055200e3ffc221861b1fdd08b60968fe3267e3bd438d934d29aa3b2c14e8c510ee504b6193812d045a39340178437086210ec7f78fd31fee4d349258ecb1e5204a434c8e4d1f8a070c30d8be9200d08b609683270b56019c1168fd3007a10ac2168fef1fee17a48ec8fc50aea1ce438ad12d267a1b9e346900a8aeb094461f932305763bd47a7806924ea4caa116c12d064e16ac033822d0bd23fbc2198ff723d6492c8058f2925f60e4a116c327025a01141168fef08663fdc99591d923d6492c7a78fc520163ca401c815103721c52116c32700ce08b2096c32700ce15d4726812d1fde1b9c7e9822d901a4d348018ecb045a20f439545758aea21047f74575805e0c9c23b812f200e15d437d912d10752106017832710821cac424c7a910871884801484180ce20f63b791f30ee7186c80343279ffe0c9c7ff85ab044a092c21e8435085e10e47268fef1fa63fdc2f48773008a1b849b180690e563bd43b78c3e8ee73ffc112824b1d960c9c21e842f087239347e98ff70bd200fc23386e1178a0f249b283b3095e0f92193c5ab00ce0c9a13cc76f2452499477a412d8b5611e477a812d1ffe15cc6338bdf0f5a48a4765412d88f23bd4034812d1d9648a409d872b0ee64db47e9922325e6400c13c85790f520a7c7e2803904563ca418282e78966402a096c477200e04b441e82e70e5d20f601a883b8f52184c80145e98b56050409f8ecb1dea0a7401a85e8905711dc23e8fef027e3bd2373c5ab00ce1b9c39c926a90531c6c415806b014a028c13c81cf10523f12415c82b04f247647fb883589d21ec4577482b84960cfa414d30d1e51208e037822504961c6c7ff80a5014615cc8be827d03a6018c7a7481b88ee20668958fe28cdb15d48c5866c8b33166410f812f089e11dc9aa85c91fc6015c3da8f4f0e0229cc0478f29038a49bc26a8ff680cb01943e28ecb14e63ca2408c1c5037e3ca45398f4e901f198417a833c900f175c9bd480580164482400c0b108ba17923ffc48d23751fee24b94868b23105420b845b094a14821fac031088e49321f8c3f104e616421d5c1ef0aba0e02074c3cd290a0a2c16882610ffe03a451683ab278628821d5c3cd290a0a2c16882610ff61ffc400838107320eac0748a2d142e201414588ef100e0eec1e6948505160b4413087fb0ffe03a488783f5145a28545118d1b0eca004c4d294171441201e1e6948505160b4413087ff01d228b436488ef144520161e6948505160b4413087ff01d228b45014803a60611d2400c3cd0516521416882610ffe03640748a2d14351ffe1e6828b05a2443c35386a91bca17dc25d47fb879a0df417982f50aba2b521fac3af07e91fd63059148823b2aec8f8811c8fe71b342848ded06c2199c303860b111a1a723f7c4911a0919d61aa86748fc30e74440419980120662205c03b08151ef621d8bec8f0f1104637477580b2497a3b0c59923fd1d46004934a8e9b0024631471780124c1a08ec36102390fae02083ea8e1b13e447c46e9801e2b82367c3551769161e1368b8a84630c241184557870e155a1d1c0092621056e2c3815a854f0e8c153467981b61e1a33ac3cd0f79199612592f086eb0ec446342a586ea0a9232ec3550e99180e1e090d48acf00d49c9456599723b0a2abc3950ec11516366865c8a730bd431f452985521d9226bc1731b7d10a614594ba884f0bcc0cb91be87fb1b7c96a43b781b2461a1d4c3b31099043e08794aa85830c44160944286f300d49189168864b018c8f991e31ff90bee25193b884f7129426740a1879a0d0a00fc525289d0046008885507b2087c00f884905f61b645d8883507b2007c36480a107f620f2050c21f0142043e3b2871f0fc60c0a050c3a1043e52ac1a283cd0e2d0046192827b0022177441c401180220064087944d01410db636c8bee864b0f6410e8855003e463442742a185423adc14f8eba822f0d7c08b431f85ba0f72181c31126d6510a17fce9d1ef606dc79d42ef8a4613e429c4111843e08841e9811083ff0f140ff42898bfa18b20ffc6db27b602ac1d6836d1071044608482d081d712440a64023803e0444008802301d60bbc9579419030d03ae00f81110aae004400c80230ace03ac1d681810512141432980a311ee07fc40d80850fe50a2600f86dd0f72007c088835b051103ae00f86dd27ad007e075801f10065064471401f8222004401182ef003e061c17f944b12050bfe00f80eb101d007e17f82ef074203ac0888505286650643f78819003e0d1c36494ab11021d944088523180d0bfe075880128322352177c84f01d650643f9401f8022008c08882ef0a0a061c27f880f07ca0e0c2b38023094607ac2b2801f289621c429393b885df4f9c3fa81138db21ee2075c5570022044407585050046061c2b386530236) (ReplayFast.packedGroup 6 0x164c02884a9201615bc34f82732626091c0538f4f05f206d42a4408f805a08a47c9859300f23bd40298fff1e523384671938709d6401c0478fef024e3fdc225929f1fee12fc24b83f11f8a071c8929144824f164c21285bf1f3e13ac2cb806900a2049c4a880a7097e13541398f4f0f4e3f12047c59309d644c40348051047e04fc22d827301464a7c09381e309be125c8a384b8805b08a47c980791dea014c7ff8f2919c2338c726802d011e09147f18241089e11448988fef1fee116c9a9895084833e7c7268fff049a0ca412085b7200d09367268f9f00b209347ff42459c9a023c7cf805900a63ffc794802d087a0914126cfef025e4d82122c0531ffe3ca401682291f26537c80191b902520912120c59f00b2014415f917d185e15b4765900308d60ab446e408f80a63ffc794802d04523e4c047900304823f8c8dc812f02523fbc122d3831d95090603c8b131de9023e0298fff04523e4c04787010f6a537c9b98fee811f014c7ff82291f263ca404794df1fdd023e227812f114e023c7a781c3065e3f12114c0791dea014c7ff8f290072030c2b98f9f0452393412290030b1609043d7912d26c61e847658295009611ac46e89531fde166480342419c9a3ffc12682411fc509360618b131f3d091672680c31f3e3ffc01c87a9225a1ebc1208b131fc5090621e890e8453030c7cf8fff045244b43d78b1304823f8a114d3630f421ea47658295200611ac8f2407980f23e4c0618f9f1e5200e411490030f5244b43d780531ffe022c120c5730b3a171a114c0791f26014c7ff857324463b2c08f80ad02db0a741bc412b865e3d3a060c7a9053e32f2045d1f11fc501e60298fff1e52164c03c8033005a3b2c72680c11f3e49943b787ad01163f8c23c87d91fdd03062c9805119c204aa03cc59300a2338403c8e4d018204ae134806d025608a440b40c180f239342c980531ffe3e7c93287390ede1c143d6808b1fc611e47f7880d0fb2400c765811f015a0302045c0531ffe3e7c2cf859300a2338467184eb084a01bc2db9131200e022c19f85c70ec215bc80182412015022e03782732626091412391e702da130c18993e080f3164c02880531ffe3ca46708ce3024601e40e181b7038a3f147a78ff7065e3e7c932873f0e02022ca9d8fef087a16447f184d1275508a67f185b9010d01e648f8f9f024644c48f88fe3237211e480184651fdd014e79480531dea3ecc1148fe30e3639340168123268a3e7c0618f9300a244ac03c8f4f036e054463d88a71f8a1bec13a871324e24e72114c0531dea08a40ed8fee8453014c37a41db8c36021e23e900680a73ca40ed807100d201d40398f4f1c9a3f8c7cf8fb3005a014c39b8ff72406402c193802d0e6e3fdc183824d010e3fba0edcf2919c208a47c987511f3e44ac7f182bd00ce3fdc9ab84ad20163ecc172827704ea39347e2802d03b60c1c0438fef069a232a043c1db269a3b2c0948087069b1bfc3ac8693069a403a172c2291f26014415e8ff71f6633843a88f9f22563f8c033930f052a0b9480387a51fde4d3411f8ecb21423932172cfb300a218649558699201e029c7e280ab1c9a076c1ed89c2857b44ac7f182291f260af47268ce10ea23e7c79481c5005a10ec02c939901190af6277805104ee029c0ad90e926ae0dac38d8fe31056401c30c86510d3908a6794812d1f3e3ecc15e8fef269a4cfc7658fe305ca3fdc1148e4d04e2011411f4229853a00e409481c500b631fc043900b0df644b4114868f1f890b9601c82e4857b3ca40968f9f00720af47fb82e58d863934346869920163f140ed913a857b3ca40968f9f057a3ecc1728e4d04e24bca172c4ef00fe04bc22681c512ae24b413781e8857b0af47fb8fb305ca3934138871b20321e947f142e58236121c01c807f089a07140a6808f24461bec801912d0f510af608d84871f661b0c726814d24464d148018fe30af20a7c448422d8aea3f120edc1c903863fdc9258f28825b030c7d9412789fa2542061c12d1fc608b4726871b1ffe049c77a9387200e0afc061811b02761fc476540c381863f4c1168e4d025a3f8c0938ef5270e401c0ed8fef0e363ffc022806f044a092c370882308963fda093c22d1c9a04b47f180c31fa61c6c7ff81db1fde0af493288e1024e1cec765874f24460b94203c29f2005076e1168e4d025a3f8c38d8fff0b3e15cc0ed87c11de9076e1168e4d025a3f8c0618fd30e3601140378225049608fc09f8d7b04f9030e1168e4d03b63bd40618fef027e101a061c1db1dea04b47f180c3270e401a061c1db1dea08b472685a508d2030c765803f02764bac4148ffe88d304b47f1822d1c9a01bc2208772880f076c77a803d045a39340968fe3267e4a147ff9007080e1e84395912d0ede1ebc19292611e9e11149908ff6880f0a5414f829d20063b2c23494f483b704b47f1822d1c9a01bc112824b00be101c765803f0dfa046c942900722563ffc37081db1fed1bf61168e4d007a04b47f1806f0dfa3fbc62c8773a2563ffa37ec22d1c9a101c765805f057a03bc0968fe304964a140a0900705aa47cc39c912d0f52400c2348972880f017c1168e4d025a3f8c9d3872b0ede47cc18ed285200d08b62038fff045a3f4c017812d1fc617a4091831c880f08b47e9857f005e01642cf8449124a45f42039003200e)) (q (ReplayFast.packedGroup 6 0x70c0db8050807b00bc7948ce107463e4c01e8ecb00ba3bd40308fb31dea3b2c7f78121005a3f4c056857f02d901860168fd30076188480182a31f661b1403087091fc61efc9429255200d0186151802d1fa600ec3bb86c5085a1c247fb87330d1a08c4805405d807a3b2c0168fd319c20e8c7c9857f00da00bc79490191f66401c40d8fef0c42400c92a87bf225e102a01ec06d007e522c01e813b255900f677a803f00da3fbc03288191e9e01740168fd319c20e8c7c9857f00da00bc794841b0856019c7fb8061007a029a033c7b123d100f667083a31f2600bc79481e3007a1b9a032c03f005a3f4c67083a31f2601b40178f29065e3f149d08fe308564c3201ec02d1fa610ac2e7402f843e00b46708ce3005e12fc033803d1c9a0c5c0368041253a3fdc45a83cd0f62054c0e783eb18460cd4013851d219e0a442878511073202dc0f981450636456a01ec0671fde00b47e98ce100fe00c422180651e9e015c01e8f93269206649b38fc500e6402c0de89150af6022494986fa807b01947a780671fde023c01e8fc4811f00b47e984430fb61bec3cb808b805a10147e94065805e12fc2d9807700ca44347f1406599c201dc0cc8f93065e3f140168fd300ce3fbc221821f00b601940b08ef4810f021c77a406780ce3fdc346900b0c42400c349808e80cf0904726802d1fa600bc25f926d1fc610c43109003043e33843d8832f00ee3f140cc808b03923e4c77a8a2700cd090601784bf062e4a747fb86ef0f6108ae0168fd30c423ecc2049002842700b47e986990d1e3fdc615900a83b71a3c805403d805a3f4c221803d065e3d3c34c868f1fee402c0df84f682c33fbc09280ef005a3f4c221807f042500be0168fd3005e39340b081db1fde2454114c4430427052c4ab41db82c23bd4045c1db011505860178e4d005a3f4c6708073203206647d990071f2600d47f7933f0c423f8c801843100b6168c204916d083d00d680c900708ee022a017c6ef062e3fdc0168fd30116106c21684e915dd00b6670802d009e00bc72681611fc600d47ff924b256e3fdc259900b04263e7c2d983a30a3e161c036827104ca3e4c7f78fc5014e1bbc0128abb060a10cc3d88b6084273ecc01680351ffe00bc72682130dde3d3c0618f93269219947e24213806a3ffc0178e4d030309dc03c4161805e393438d80351ffd00be01a8fff02c23d3c01793411fc500be01680351ffe00bc7c993491f8a338402781611e9e1d347cf924b1fee072410e843b03023bd45398ecb273231220c0c02f1f2600d47ff8ce1005a013c0b08f4f0e9a3e7c9258ff708764d247e281c91f661ff409193910e7d058601680351ffe492c7fb802f1f264d247e281c900fe06340f381611fc613a43d8877f1f3e09ac4e54161805a00d47ff924b005e3e4c9a4807f031a079c7fb8fc50392013c8959345256a12cc00b8f9f20160d2417c8c0b21820602017c0351ffe00bc7f1934500a500be01680351ffe492c7fb843b00b600bc0b08f4f037e023437d86f9225a45ac93385a3200e20ec7d94161825a3e7c01680351ffe492c7fb832f1f8a05841734179809e4ad20b0c57d005e31b4182936e82573d3c5398ef480cf29cc765405182563f1201ac02d009e12cc805856f00a2019c01a8e4d02c23e4c017933d225a1ebc0bc940b20061d848038229238e084a114c43d04271eac7f1417982c23e4c028802d0966402c01a8e4d005e4cf489687af0e621f2c18284af042611447fb4161805a12cc02883450b864d5c257869e806b019c016804f00da00d47c9859326ae09a41238179014d00d60b08ff700ce014401684b3201615bc114802d0966402c182933d045600d47659223080e3eca114d12d0f5e1f4c0454161805a12cc80580510ade013c257935728163ecc7c99003053e0c14115872f225a1eec3d78dfd0bdd019e7cf802d00ce12bc9ab8079825a3e4a033c051068a170c01684b30d3d014601684b3201615bc7e280671f2608749ab8051095e09cc1338ff71f6639347cf845100b24e048be87ad0f661ed4803876f22461c0493287751dea3b2c9c38a7310221ec427a40679f8a00b4259900b0ade013c0338079025a3e7c1368fb31c9a00bc0b084af2816400c3d4829f0e5e44b43dd87af0bde151c2e4416180ce09b4726802f1f6601e47fb832f1e9e015c0df938f0e0e150a03cc06700a609b4726843d0115019e0968f9f00ce393401684b32016013c1b08079095e502c8018697011f1aac80740799fee04ac22881bf1389019e016858700a704b47cf40518b263c2a016c02d1f6500ce8f88f9e805b023c7f1802d04523e4c02880791dea014c7ff8f2900ce47ac80581611fde10d40194161847e04fc139826926563f147cf8c3d1e9d00ce0298fff005a019c8f5900b0ade023c7f1859d0b9208a47c98593005a019c03c8ef500d2014479487af0f5a1c4c1208247014e02948fb82f9036a04ec7a78ecb02a200cc0b042418ede00b41148f93011e3f8c1348127a41e3e7a033c08f1fc6014c7ff8ff70872167401682291f26164c028821d00f23bd479493572262049c25c83f11f8a071c3758f4f048209a47cf8067229e401c1228c0b218209344d5809f033a0452126c6490ba509168a0935684834504123412784523e4c9ab808f1fc6014c7ff8ff7087201e477a802d00d2) (q (ReplayFast.packedGroup 6 0x5b2114c527025a083a110c82516c500ee184803a843f18d480a403ba32e08ba008c011007500be008802e843b00441d5421380221fca106c01114e507fe008820c83b7004447441cf80222c82001c011000506660088bcc830300442ef416d8022152a0b0c0110d79056e008909a82a300441ba41458022225a097c011111904b60088884825700443e64129802219d2093c0110cf1048e008877a824300442a2411780221972088c0110e9503a6008874081c700442f940c38022174a047c0110b99023600885ae811700445ed408980221622043c0110ad101e6008855c80cf004430f406580221f0a031c0110935009e008802680bf018c90a40598926052a011c527284900661e090da8023045c41c801110fe43044494011852a006402c81ff11160044110821d0222008c44183b910720ea443f8065050e1d243b387df1126250406b83b105420c0444440598d8e07fc44580110d9236544504023844208741cf887f075220e2008c0111135006607187f880230044445805924690046430855f0032004402f882100461b64976888f279646f48868f8d1129019643f888b2a060b743fc8111110501861d8894080bf008c873801080bb148c27f836c80b7133c290405986ca008a02ac527091a207a029c71f0fc60d3ca048bf880a3125c27c84e6807b08dc648403b911a15a498540338c5e178431840318db24f2a017c10d0216009c44290d2805b1774012c283008609f2000c02f1ffe00b47e98001085e3f8c01d85710f6e00bc7ff802d1fa600042248e4d085e3f8c0188f931f66010c01e928500de11147fb803309aa3d3c1928f9f0b7e1e7413483291bf2029c01280e925f900ce0178fff005a3f4c00084491c9a10bc94f8fe2806300f47e28001005a3f4c0178fff085e3f8c01d84451fee1124726803103aa07647a78f2922c61cac3b79323006500c6000802d1fa600bc7ff84411fde10bc7f184491c9a01bc4738ecb1f6600bc7ff802d1fa600042248e4d085e3f8c94290070ae200c201ec02f1ffe00b47e98001089239342208fef085e3f8c942900700de11147fb857103ba239c7d98ecb277e3e4c018d32901860a743978f9f0e9e16fc59483291de900060168fd300023934018802f1ffe49ec0168fd3005e3ffc2b891c70b963f8c01dc02f1ffe167c0194001807a00047cf806d00a2493c7948fb300763f8c0178fff005a3f4c4b387af0f2e309c80586910d123f149c4900e80a300ec7f180011f3e09a47c9802f1ffe00b42368fd2807b00bc7ff803b1fc600047cf802d1fa600f4134846d1f2500f67fb802f1ffe00ec7f1859d005a3f4c41a86ef05723ca201dc001006500d61799448800300d4801802f1ffe00b47e985711f6600047f1931f200e185c0178fff0b3e00b47e9857118ce1eb4a4e82791d9500067d9803b00023bd201dc02d1fa600bc7ff857100be45f418e40019f6600bc7ff859f005a3f4c2b89387200e45f400092e8806b04b47c98043043a00bc7ff859f005a3f4c2b885c90f5e1eb43cb876f0b8a3b2c7d9926523c63bd47a7813b14e64cac79487631fed00be0178f9f00f201447fb8699007a39340288ff7264a3d3c0298f2902a200b47e9803b006a3f140dc87790dcd014e01e8e4d00a23fdc992802f00a501460178f9f007a393438d8fe30b56056c17c8035005a3f4c028806b1e9e499c3c0871324863ca4029d349067d014601e8e4d181e010c01a8051014a029c2a68a18806b014401e8e4d005a3f4c01a8ff7085a1c6c7f14051807a393401781811f3d00d601e8e4d006a3e4c02180511fc601bc2d89523014d014601e8e4d006a3e4c021802d1fa610ac7f7861b047e021a01ec03d1f8a00b47e9802f1f3e01440298f29038a01641fa81da80a700f47e2802f1f3e4d2403c4051845a00f60178f9f00b200b47e98031006a3e4c028803d0e721cfc3cb870118e202347fb81b5038606f47948f4f02a61cd48b9900a80a300b47e98031005e3e7c21884471fc63fdc3e7933f00a23d3a01ec03d1fc6014c9a08f4e80a700f47f1802f1f3e00b47e98031267e01467d98c7b1de900f60178126806b014c017c02d1fa600bc138826b04de39347c98fb31f8a00c401a8431088e3f8c7fb87cf267e3d3c77a81bd273e1c5437d4035806a3ca40168fd3005e09ac7c9857f04e23934018826f1f8a3ecc10f803d1fc6016c2b38ecb00aa1bec89687a900a2400c7f786130f4901560168fd3006201543ed812a80a300b47e9802f04d63e4c7d982711c9a00c4424403d805e09ac7c9803d0df61e5c896822b005e09ac7c982711c9a022c7f7403d805a3f4c01782711c9a00c47d980550bd100d60168fd3005e09c4726803104de3f147d9826b1f26070c12f87330e024e7c77a866d08622262017cfb300a23e4c01a803d1c9a00b47e9802f1e52048c77a933f1fc610c402d87c50b9e076c7e24051806a00f47268ce11f6604a40918ecb1dea01240398716806b014401e8e4d005a3f4c0178f2900763ecc02e8ef5006a1df4381939e806b00d4421802f1e5200b47e9857708150176028803d1c9a00b47e9802f1e5200ec99f8fe30862016c04486fb0dfe1e5c3ac8c272016014401e8e4d04263f14343834b201d00d67f780351fde00f402e8e4d005a08a47e9405d9fde39340978fb280a300f4726802f1e52) (ReplayFast.packedGroup 6 0x664136885703e6512c40a41f384da215c0f9882f182a23b419288fa83e709b40cc88571b7e22ec05988d703e623b414f826d04ce09d410288cc853f09b424488fa83e70d1c1cd419984da215c07683f902e605ac417819903e60a7c49192cb10ee0c0440a80f71dce0c141f9806f11f60214706430184da215c06b890883e707cc106811100ea01a47a281bf1c810a7e136830d10ee215c0cc8173060a09b442b83f707f2035c40a80f706023b947738487053e2512186c26d10ae06640f9817d02d60c341d5947107e624221d5c26d07f203bc09183ab11990c3613686c70d924f5c476419984da215c0cc910911d9081613683c312461b44a15419984da215c0be816b040a0ef41dd83b9124621dc0cc88cc840b09b407684ef040a21dc18687fb12350c36136885702e620bc076822589e223ea102c26d10ae05cc417890902fe235c1a383a502ba081436489230d5a50b446691590e421c7c3a98765061a0f7411282e105ba20541db88ba840b09b442b8173105e24240bf88d7068e0e9407684ef00261f843b2891b0e3e45644668d01177a081440a818d01de124491c929b028e01bc04343f3819a037401343d78b1e1042116c1f728ae0df41bd80cf018a08b20cdd44b01ae531c0b1819a87470d840f4434b850e006218ec3b327d903b61eb83a301da2114136891b11da0c74a3e8876863b09b448d831d07e603bc188871f0eca0c14489834b102a2afc43588bb085223321f9c6c904da246c18e83f30bfa510c3f48727060a244c1a593a310290fce364826d07f62334136946711390d2e1368bbb01ae20bc67e83f2863b09b4a3e8877063a23b4364950107421d943b5933b12121c7c3c5831101de09b41fb83f901ee11ec40a849101ae051c03f845311f50c76136831d0696205218ec26d28fa21dc1e1826d063a23ea1f8c49709f6521a1ebc0ed07e20f5a1f9c34711ad0fc6136855512350fb6170916687af09b449143ab8c0a12843c7848481db03b41d1c26d10ad0de6366852c81db03b41824359832e06840b6422d832a0d94095820a81db03b4136822d1776244a0cdc1f906f60d94105898f03360d640954375a8f60d960828101004d08b611680ec854305cc0fb94c7054108b6136881506ca21dc489826d045a305426b88ed11760dae17183bb220e1d221b2c26d298e244c0b981f70543515c1be80cd032a04ac013837b0a1209968bd820a849b0f4c091820a845b09b436382a111da1b244918213122503b613680ed105d08060778484831704141e7820b219e0694288816d045a0afa082c10528e103b613688571226099449180ed10ee062c0c8824d11da1e6c394834b102a03dc100434b875a09b44a08908857f021c0fa426584da0afc1328876857f09b418283cf06962054a25817d02d60afc10590cf28e204b41acc51104590afe08282be869709b465c88d7108a23b41e78347077a0c1486088bb07f22f5c3b2878d0f2a132c0c6820b01de37c447d430584da2422076c6cd01da17f4509865507f213243cc86f31d9a1212150c3ad06b109b61508365069609b4182885d0a4a4f1a182c34b1f0e245a136c34b075a0c1413689170d821b5c1e594410d0a0fb2136c6dd182a0eb41fc850528821504136883111fe121c278824d0f321bcc23f80fd27922342182d2af221207ac1a58305123a2444352852507e61b5c90894411002129a1a5c2a106960d9647282a10a0a1b642a0848d11bd0d2e36e834b0a4e0ff49e2885086971b741a58e07106d0d2e36e834b069a5174428434d8dba381a1a5c4870786099c249848d101509961e1826514cd0c1627f83048693123429f4275877e09d2182c3050a460a841b688de8637115403143058dba148c29e43018786099a15fc101010e512a028c52300a10ae617686ae85430a84a0b82a106020c14249945f05720afca0c8872860b015442582b985724f9c282882c85730ae4180c4ef27cd0ae6a0c849328be0ae41808907031621ba180c49301ae512c36c82e5a8c623c215cc49305450a8615c82a10a0a2412150c0550572141415042b985721b64172848d0a810b96405882711e61b64011832510dd0ae6172852706da0ae448387fb12090ae6293836d101623cc04286d9036a13c41828541090e0ae41eb86c912190b96172880910161fdc1b685230602204a172c2e50ffe23ca172c1b5010a1224172886f091a0db418d852309e221d2182c3f707f20c1218dc3f707f20c6a193c0050a410c961dd831d8912099a15cc3f909e20ae43c4878d0f2a11fc6e584ca86373a2c83f829f20c90c5e21091210a9e002c20a4313882a21f215ec6d308424f4415e43059d3a41dc14f9090860313c40c542e78d92004a172c3bb04cd073e1d983e701960f9406d81ce8583104c208800b2635099e07b8266857f214c0c5881c857b182c29a42b987ee0fe4042845285471b6413542a190e613bc150850b10590a860c584ff12210a7e022829d80de028a0c5c24d0316548213cc805082509d607e826684e717ac313426f85da485a136c87b07fa2172135c5270a7d099e1fc90d90409099639186f10499097e3b28abe849b0fe40c884ca846f08dc2ec8284848b0a2c1be82f3056243d4024802684830f3412a82d3021e0e341a286ae847f1c7c3f182c084630f34a29422d82da4b4c05b422b82c6)))) (q (q (ReplayFast.packedGroup 6 0x67c05d93e9017a067c05d826d04be142c36c801f27b209dc5318a0d143e1b2407b85dd06e251b213bd0c122262e5a12bc257012e52c211ac5dd06e208d212fca4921822dea05ec0bb033e1b642858b0d017a1ee412f419f833e29840ca826d04ee2e041718b2c84ef119413b4289960a0b8458b4277832a09b45c082e116a106560ca80bb27d202ec0ca8301003e02f41b7828904ed0dbe28587fe84bf09b428586d90a820454246828904bd02f628586d9017a1502180c195017609b436c8023022a057c77042eb82ee078a0cac26d06de0bac0ca8ab5285a2e9c0fbd4a3262906561b780bb174629840fb945706fa06545ce94c706010ff6126850f02c64a9a1bbc5d9013a52321b7c36f04da2ad487e8b5086df0bac05d8b511b6e48345d3430b86de146a175c0bb27d62e0214bc3ad06de467212fc15f1ded067e9f580ba82bf03dc07c8a8c826b1b6496740f18bf24b3a05dc0bb01e2057c4f981350d9249244ff413582be09b405d80f1033e27fc12f89dd026a26e4a5387651396480455f89d2826b0ef4293829713a60b8c3a4876b0e1e26bc3b88b5f01de042c4fc82bf026a27b214bc9f3218226ba12fc9ff159e33e20cfd24913e5057e07880bb04da067c12f830b02be1b241bb801f052e2cbc55b82e307fa03dc17543778d8e1234135415f8616097c0cf80f104da02ec1bb801f02be09b417182970e921d9438f83fd091a4e8c36c826d154a1224820415f965e101c3b2871f02bd0dde05d80550617067c07880bb06161b2400f8b9e8617097c0cf80f104da02ec00f8b9f0616101c3b2871f06ed101e1de931500260b8c5878a7d04ea2b1a1bbcb9f27462ab20afc15f14f90c2e52c83d3003e09b41d0817b07ea0dfc13b82e3161e2cbc563834704aa4fc499d42778db23ed212fc19f01e202ec13b801f21820ddc13680bb01e2067c13b801f2182097c14b840b0bfa0c2c3d1840688174304a4c8a1e87fb340455b425fa18207b41fe85fd14c60ef420387eb0dee097a203c6b914c50ff624685f90db218b21b9c6a722850c2e6808a0c84ef067c07880bb003e0a2413b80bb033e007c5cf8aad24022bd214bc3bd07762ada13bc19f04ee02ea144c6c9173d09de0e78a5884bf004c08b8a40833f03c413680bb052e0a240cf8b0500aa09dc5468d011f0e1c7c12f8b52833f09b41dc82e12492015407c819f0d922adc1758d0085130a5c078826d017612342fc830b04ee0dcc5468d010db21c9c3f48f8716a61b24144944286e70c2c13682e1249203e40cf86c9156e4564175c7250e1e0bac5c9419f85c233e46cc8765033e2ada185d0c114764304136830b06e60dde3648a6286e7430467c87650fc61284531430ba8661b4c2fc848d175218c2175c08523a50a5e05d829701e103b6076921a854f03b43764297852e2d245928f87173e0a6e36482b8851b0a34096429784da0a5c5a48aad10d63e1c5cf4297861a296213bc3bb07722a32078c0f113ca02ec1a689ae81e303c49d880ba82bf4e8c59740f1949202ec1a680f082730c449d4813281e303c405d8a9f16f604e4136801f17060f0c68087250de603dc2468b7309122b9c48085fd090104e605d8b7b091a09b40788a9f167a045409c86c7167a0efc13680f516e602142448e1315a602a41fb8b170bf2102c13b8630827303d424683fb17061b4c782848916e503ce9b2915703e903c605d83fd00aa2dea05ec48d16f502ee13684071a7e27f420f8a61170202ec36386c922362e9a05dc0b316d60d1c1d08465165a0b8c1b987650fc62eb45d383bd26761adc2ff860108a602cc5b583470742246405d85ed083603b417183730ed61c3c3b2876d027203c407980bd05361d6c31b82eb283d02ee07680b316d60d1c17183730ece1f7c3a183a1123245bc05d82a70c8619143af841b01da0ddc1a382e306e61dac38787670ea61db409c80f3017a0a5c376815f061511962148b9c883f34fc5c08407083e1b1c3648d95174d107e5a8826d13fa107c229c4891721107e0598b6b068e0b8407c876d083702145c842a78fbe0a9c8b7440b81c2461a204c2552749101e1368d3f13fa2e0455a8407081250b45a8440993fa02cc5b5834707422ad41f6c3bb07d9101e5c080b316d60d1c1d083bb174e1b24435933b00262d442fe87650e3e0c44077946715f5101607a83f985c234aa1fbc2e314d50d2e302834a87eb07e41f2804707350eae36c93c482f70ec40fc92ed02f60e6e1e78229015e49721b6c3d3033a0d844078263067a0d5e0718244864b0f141ab937e84db267c7c389a1127209b43648df7130d0c361d983e707ca036c06583cf000509b6136894d133e01544ca43058a0a0db2180c24d019a04aa15cc3bd073e128416e90c4846317f4118426d84da3e1c4cf429f85ba3662136c9a104da0fec4bb426d934209b44b589390f92261c4ae83a707860d7c12086af0bfa0e3435c8a2d0fd203bc393831084eb0da415c426d934248044ae41998332018a133c69b0bae14e40314265825e1a6c2eb849900c50896148812c83e70d948674199893a0bc2076c26d122609b442b819903e621dc07684ef044a20bc0fb837d06f6515c0ca8909298e03341f9812b04c9089613680ed04ce089448d426784da07cc43b80ed09de1fea04ec09d21e2025c013420583420fca0f9c26d1212) (ReplayFast.packedGroup 6 0x1536a86854d19121ef4625466f917222ca336c43721191996044862a8cbb460c094465b871a0dfc45c45838b063612261c1b9098503fe07f82508293052c0a4809302c1194e27d8eea8ca30b7c8e24175813205d2324c62d0c5e17262e8808886b30bb41d88171287e0d642e4418b8d9a19c40c5402585060094995464584fa0094a6c407380e651c2321c37f267117be05c84870bdd0896328822481d705840754165879e0bb4a3d8353033a495c08281648c7b45fc8d544998cc21262078c49101e118de24880d90bf2200c1db4633877634322f9d4c7289625040b1837d22ba17ca2fdc49101ae05220efc1df02c605bc1ba42cb877e03f425086050fce1fa43a38727059617ec305c3bf27bd180636686671bda1a6c303860b025d17fe2ab82d28487124412140ed8bfe1804076461f87a2199c1b08617832e50122fdc24b280d17ce0138103253517be23a8471081a0c6a2ecc5d908f717bc23d85668bdf10fc225844d1ce517b67fa8e49038a3c9218ac0710f3e0c522f4cf211e1e06fc70d45df9d1a53dc21c8e7c8bb354ac74545d3809e10522e7c00d25a117360a991908b974ddc5ba45b58b6a018a15bd4f1056d0e1e1c3838d06ba0ce22e4c1df013e31322e2c3fb1709170e08194808b7f0bcc0b393f88b5f0b747d145ab892216722d2c2dd15ad16761e78105041616740a445a3813e43822cec1a502c116662ba80628b2f48dc1a14589813e161e2ee948c8a5314a41f041658202027c0b281de86330c648ac458182de07d210dc50928ae05cc1ac81e282eb024c013416582ca05d401342198432086c3ad457f8dbe4f2a2afc28705ba51ca00cc28705ba181400c429b8bae030a090c121276227d2090c9f5053604842af89e28af7030c2bac3cd04aa0d7c046949a8abf157c4db81cf1359157e4e3801f13ee1b24900412193ea0a6c4f189db024224bc1708f87241a27da090c9db09261b642ba857b136e04849f389f709fe27ac364860513e610748048fe50b6e157a2bdc9db1f0e15a44fb45758bae17dc318429b93ea0a6c4f185750db2274449782e3003e470c4fb457986fe0a446a14577a99a54fa2bac9e328c2007c4fb86c913e61b644f58cc10abb1574210457187624bb40b4856d82da07e214dc9f51f0e278c4e889db053627da2b4c6c907f51066676941a856f106415b4567a0ce42742238e8c8abf447c1948a848abb25442a5454daa1a3224319454b8b6e47c416a43dd832a0f9a1e5c5d700c50876333835b22920f2c305860f0c0e4f74132837d043900ee2be803a87ab544c1e481b283171b340c5431f868e0e741ee4319a1960e7c1dc831e847b452447a83190d9d062e17683d10cce37b41aa88cf0c0e182c11e4111820a062c0808111057e021c1be80cf02da04b49fc430f811a1a6a05fc3cf076607b405f4225875e07b41e7835505da504445c832122024394187808d044908c61af8230847b099410ec50d075101e635283d51b9e0a2c1d788ef27f6040c10e8079047a22aa146c291048d08961468c9e805f0d7c12a802d005e28b411293bc854b0a94a5e4549a36e50140c340bf851602fc1b985f701c6030c6d8439982aa061a05fc28b079e0ecc0f590f50562379406580bf07320b4408682448a4b0f3c292820a8a8f04245918525820a062c0d2816d21c6050c02081f487531a8419e833b0bba17446dd42af8eca06be38f9118800f06bc003416b82fa05ac292424984aa0a02123c3cd2329045e1e681eb07660a2c06a8249022e0ea4157837303f6038c0268bbf048d15160be816b82d6150e0818107004d02f60818107017914d600480be8a5b0f340f583b3051603541248373055e196a292c3cd05aa52041308086803303f400c451fa3e2135491f451da3e2542218cc5b91b750c3e18c830e84bf0f3412f4229879e08a228dc28b145906061e68180855b0eec5de4127855a049a27ec3b9077a0eec54844f787720b743a443df873e0f7a27acb1b168113ae1f4864f00c513a613e82830086028a05fc28b017d138e17a8062880f101c34d4357a2623004158428f851e367205fc26106ae02fc1cc435785ea098c1ab44d78b024e32268c2b50c560a3c713449d892e134424e80a289a3011402084b6893b01ac03793ee835312742684035835200d2268c66f0a71132e07b80f9152113269a084e2898706f470d44b980e601a414141c7a39e386c71e81c71c8912a614592c7014a010c923415583de055224dcbc5250d121631780330c2112067998e8b036e3dba157c2b50b1a0aba23fc5d9296911f62ee8371296911ee22884451cdd11e625d91de88ef11dc23c842f198911e67ed84491c8111de7e48fcf087a38fa236d35728160ada235c3b3004e0654a6b446987660f92232c0b508b111560d881a9004d114e11990c684df0d54137441f85da0d0a20dc45508e5102e87288ae861f00241874409a8d61e1c5e39056880f153c32943f7893a18fa0cac0cb03290dbe3078d7c84b3096413f4289802e002c0c3427780821b8a12fc25506ba526a050c2630141067e13090fa832b036c01340bd85e6009a05dc63d02b2128a047c195017609b40cf80bd27d2097c144850b0db217741b8827725161a8c327808f018618bc24685fb05260c061e6943685132b1c1718ae684ef17741b884090d45097e1fb8288817b)) (q (ReplayFast.packedGroup 6 0xaac11180af027650e2024c51b015e526414583cd078e0ac401e804901860394a488542878f17ac2fb80d108d50f165e2948a877f1b4c33843ad8186155c16b430b8d4e1aa403142fd86f64bfa16fc11b04950b263c9848a855f4c046c741d7a82e297ca0b8a210a12296c24881d707fa168a0a4c61702910a9688b876482e7019c047947902e651da150c0b101cd0a5e233936484af176423d82570ace110c8394257889e543a126cd4b131225b416e89788497019c1df4205967e2a843aa8b8482e33334031409d967e17145504067813a05c4033409d813a019c1e38205013a1b64a12850f0a161504246824d01e62c3425f8361016a2e1c5cd86c91a2e3fe2102c6d5013905863308538813b019c14b820500ce0584a16824b085202748e8424b80ce08140b086c9285a2e820d0d42d134505860338161040a0684214809d049629c4214809d06d610a4564424b80ce0684214809d12bd06860338161040a265c0d08aaf06d62c9a0d0c3cd03d60ecc145837300e62be414583b303410816102806716fa027457440b5884216c4203409d86c2095c87882550bba52341f9827d0c8a0274605929b016a11ca102c06708522df2039d49904aa11f40614067840a019c1d683c52889019e10290e700e6092c4b78b33161a2ce403393d91505019e873850b06c2019c1578afe80cf439c03390d71599092e9f5820527b20a94150824b040a439c03982c90d9221aca3a8a748593439c28587ff16ad0a96150824b21ce01cc8609113152a21ac5ac42a18496439c039897b12861b2407e855f12c6439c03990c112fd092e1028b0d21ce01cc5ae93d9040a2c3403990e71306101454c420580e6081459b80b312f108164228073054236dc125865521ce2d6c1dc8204854301cc1508cb90166266a150c981152e2d6c07a8dc30e4a1bcc4358b6d1bda17f42418b62840b26045b680f90c0a1aec3f387470ca24ecc5884195a542083c0b9c37b1a7501ce0b993d900e605cc5a582a1169901ce17e820502e651ec0778073032a0a8415286c917490a965d2855f1655092e1b0947b033a0f3c152419582e6081417e807306c251ec0ce83cf05be0b8469d863d06fa515c494833d049619541648ba480e751eca548361033a43041f3819500e601a435681e70cd219f4340849509090bf66db817285bf08140b98db713461b24a3d80ef0abe25b4889899a840b05cc18589891b6e2e141e7819d28f60d84077820516320b7c14386030caa0a96356833d00e60df48d781f884832e141029475163108168608b7c82e70a940b986d9284a143c2858541091a0934555417385fa14240b982a5155e0d84120820528ad0bf655882a585fa14241f682a505fa1b3c4bc821316aa190c58382af855e2afa321c3d90cba34240fb42a585fa142436782a507db1b64a1285410a1e123412642a58a1205cc1dd83a50d8a03d45d582e110d60fb46e186c7068a1c8439287470426474432e85dd16621a8c35091c5054a19345d085fd01720234331864303f51b16284817328ae265c1b086c485fb1b3c36b86df161a101436c811505fa1b245a746df969a1b3c20286d78d9e1b5c37086df12e91b86364899c8dbf1b5c367899d1326430400c89688daf2c344cd46cf8d9e4fa436786d58db2142ca1285410a1e12341268b788da30b7c58a46cfa7d61b3ca2b8b7e8d9f0d845be8b7f02e61424362c241040b08140f146c3812e096ca58465d876653842848173048219740ca42a58e860a92360c2870c051afe335916482cf14240b346bd86f6083a175c08900c6175c315416786c2067417581668d6f042c94d42318caa08c229ac0cb08d70a2c1e6837301860a2c1e6837321fe098c29a80e3056106860b994e10a12032c1e6824108d64b1c0d04035806a0fca356c19d2549197604b81a089771b3433384ba89d319744a544bb87a237b411e88f50e3a181c2ee8d6d09750c3e1af830e89734ef425c84e88cc717c40748c9304c9197607c8a8a89c701ac0d9440788424f442ad8406875337b430387f506c2199c1e8942d12160ea42eb84e28af717d42bd463786fa5492305c2e9222a182a1e5c0890c5a18c430383ca80eb44849d580750415183e94f912100ea050a2dfc6630d7d09361269456843b1b5410e45758bba1802121c5f9076e090c06c9318856f4d9415b4547879a514227acb0909e9054665c815083173e1c0c5447b89de11ea121c637048513462a985748037006c2a3437587760dd21a9cbc306a5059600d8164807743d42684039807200ea1fed45b041a53aa10dc36104350efe08e808e86eb0f0c1df8b408483065c2df41e5a88617f412041a186c206840f243678bba4e2a1acc6af071a28b2191c36129ca0f3430b8026849b14240b991d5096e1934a7e4167849a059c0f1417782ee103c385409980360d8404c4161833a0d840b0816f277607d20b0d0df033a0ff204cc3cf033a168c0f3925701320bcc1ba4149816e05240838161283a009a11cc36705da0954878915d0472009c0818cb082e305c41d881eb05da0f3432e832286a70d4c1ac451d8c1e1b34316430397f20d3c18186550a390dbe1b7808e8d4b0b8c5084457a92618a2146c1f10519107e2ab933881930f34130841e816f0a440818457019202da33cd17929b5054662a81508ceb0bb412380090641) (q (ReplayFast.packedGroup 6 0x1c18183af08522a8a1d7c3bd00261d9438f93a304c90c0e1328121136a10a45d589d884df0854186800684cb08841de821507421b2413282c9125a004c003898d0eca1f8c0288947039e09ba028c3bd00261d943f183470fc22fe402882ac85930884125800684df12844b84265844225f413290e7000d0996110897d0d920a54496826504de251c26183fb12e10996110897d075e0854132894707ea001a132c6b1042a11ec003422d86be1a82110c21527ce0854249811b0db208842ee86c91fe20b248004221842a14145764215845a2e5436482150442001c12589ef045a2e541de80130eca1f8c13284a1168d0996132802f15e1099610a82211322001c12589ef045a2e541de80130eca1c7c9d18aa6845b1b341324215860608540eb822d1719085657883d9042a168c5ca8aa7060616242b44215860650a41b885dd0d9a075c333861f0d861a6c0b693b7042a07d2181c303172a13dc36382658fea199c8a48607171a2bc41af826489ef0c0c5ca89ef09ee2a9c2ad8b910fc2062c5b1455b860615545ca44f786064ebc5ca43038ab61b241de89ef154e0c0c5c88af10fc2299c5b1871f04ea1d945a384f7163e188c00343038d922a9c1ec83fb168e0c0c2ef827515e10c0e55386c907f62d1c1d083bd07c21d9438f87e3171a13ec181456987f62d1a2adc00702222e32261c965098625f2028c18d0caa014404744c3800a43ac0f58006807b2cd456d803d161511ee089813588f6046c09a808e88f71b242ad847b09862d8223dc6c9032245542fe847b15b6130e03084c28ab707f44be89570db209d408a88c91ded04d636483c314ce1c7c3b287270fd22afc435813516162b0413a8b00826b04d4575803d168504d624685f90269156636495008227001c5c7811319722d92089cb95171e14142ac8113155115662ac89f11726156c5bb87e10d8e2e545c785050a8212345c4455b800e0d345ca455997262e54a0b8067000d130e2618f871711130e57586c90ad209d45a1447b8926240209acf870db204d43168af30bfa1b2435c42fb8842156c2ac9121002a005c17d440788f604821ffc3ff0986101a288c5110a7919b6574834715bd11e6113806b06be029a1dfc5e708f102ae2e886690c1a098c2e040238cda0efc1dd942d015606bc3b28023002502ae33683bb015519b605983a122321c9c3f483bf285a2db436481e515bd0efe0fe83d9023602cc08a80f7077e176477043bf877602ac07b81fd07b2046c08a83471dc60d7c68440aba20e0c7a011c2e307b24dc436480e521822e82003c007148a294c36e835b000e02ac5224007800e295401183bf14a5001e3368a07004619c451b8007143119c63388ad1126919b63648671126a21ac51b866d14320b8c9008a2a8cdb19c498a87650e3e19b2011c671126a0e843538a550d92008c35d8a07175628dc9008a188d7729345298527060a293a011c6a714aa19c449a836705c61b241de87490eca1c7c52986d90d7626ac011866d140d1aee5298671126a1a9c52a8a5106ce293417186c9077a1d243b2871f1066015450346718d4e295435d8a510ce226ac3648a4f14a6124c28291a5140e0fec3f08a37147e09d450c46bb8062294a353cf8714a519c6a0b8a528cdb446449a4663a76e092a1d4c4150eae104a101c6cd075103ee5a58b4d01f6277c51e8bbb049503ee5478da1074a0d1c3f08b5129562d343b284fb0e3e080c0c680fb24722d548f8805306be2b5a2afca8f09422ae2063c14d0296031c95f43a787420e9c58c454ba75e268a1e5c71d0795146e2fe910a89d70e8416e875c833313ac0cc83208917152c212447388e6146c245855f1cfd197688e911e87ef089c05342f787ee0bdc0d94651879a4fda321c2cd23bd165e1e6859686270c4c43e804f219918f613f83310509180e825904f086239a21e0c603167e0f045c24603877a0ee45aa45f78bba02a22f4c5d10bae0c2a2efc9ef16c60d1c5ba45a38b462dd22eccb3705c22d6a2e6c18d28011716684895e8b471b245ca456786a231a22afc51b086a3a6228dc4730916112c2198e808917113c226866c88e7177ca7b845108764202204c4af0b990fbe23984090f0e0fba23ecf4d08fa3922241cc2d07f911f60db8f2488f717a423d81b7038a3d2223dce45037638a2239c40908e6110c2158e8088e739cc21b905a88331a2c9e2422b877a10620c3c497093e061a0ffc12d280a009a0b7c1ff0a4e08ac0b78365131d0d9e51986d914660d9c5028527278a28ba1b3c3670db228ca1b3ca3308f6269c285847d08e628a41dd941712660e846808bab0e3e1c9c51287650fd2007ca8083e3146a0d14352836717f111f62398a2914661b247c38a3488f706d451986d91466269c23d8a31278228ba23dc47b126611cc51495210e4a1bcc51580f71be111ee51984930a8228cc2828a2e88e74ec4519440787fe38a40e18f0e880b123431843fd98be2edc0db8c8687db277c500947513a9097e42390c1149501ce039866104bd0e1e4ef80fd13750dde1e68255033a52e49de838705ea042ca1b837701850aae1d88ce4833308ec0cc42238b0a162c31840e5a20a292a06cc0d90bf2516201ec03d29320f345df860900921662057c12d0e2101262fb94b6807b146c057804903d60ecc1e3803d08d5012628d82550092) (ReplayFast.packedGroup 6 0x3c0a039d3eb015e020c039811b0062078c17080fb0d92080c5aa407385be28840f182e305be01cc1b341e385be292a0eec0c30601020e9f5808280cf019c04740838a16020a0ecce7908123a1a0ead06f211210b474a40b1816211720c4cfe9088a3f2a0b3c283050a49b49ab80c882173a142048e92814b0a0c1428097a4da0b6a041c0a5012e020c085410d9dce10e4776410b86e252c42818509046e177411a926d082e14ec71f8e4708563902052c11b012e020c2c3824c812f142c16f8a20803f046c00f8a688107142c04b81dd03aa046c6a985c50516046c1e684a9258e203c1be80a506720cf401f80430b7a020a04bc11b0a06023c04b9121035a142c08d82df03ba3ee40858fe507b6292a085c03103ba076428486891e3a3ee47f0830716d102be9ec93eb015e0b7c1708a4a815f02bc16f8a3c815f4f641b080af023600c416f810b033a059c0f3818903c5042ea3d810b021a02bc0ce8caf07a64fac1b08d5300ea203c1b680ab0d0219f40718629048a40648df454b898e390229dc07f0bba0a149ab853b1f9e10b47ed453b887211147e4452b835a39fa22ec45d08b114a62948e5f086e40e2294c42f087a3972292c523226d09e6281827889ef487402f44f18016105a26dc505281513467c592891c6e049476e44c9810a2732261c06727ca023a228c6a30d421144317436f86de3a6a25bc27309862a72139ca6f15621b642ee8aab091a132425b8ab3077a1b2498a8f750eca1d9c32a87e30fbe0d7c34d86b90c8217f4139916e89930b944a582e305c229ec545842914150b9655886d915562ac42498a0b01ae0b94a2544c3a7622ac225bcf87156112262db951e890312845a6447b95d2273457d863314e111e69c28ba488ef0bf48874473835a10ec780445f8a7a187429d44518c7216d2227c44f1fb63fcc20e8fce889f113c21a84431f91113e7ec842b1f9911360d68ee6889740d481e841d208511268198435205d020e07182b2800f020c0034447888e001a222c449000d110e22280068883110c003443f8882001a040c081000d10f62268006887713c40034439887a001a21bc43b000d10d621c8006886710dc0034431886a001a217c433000d10b62188006885710bc003441d885a001a204c42b000d101e2288006880b113c00343f78896001a0bfc2ed02fd074e0e9847883ff0f3c0ff43f5879a1afa15ec28b0af105be2aa82bc82c7058c0b743efa8f614920e8c1d108110ebe36685be875b158426840bb89b602ea1cec3c30a510db61b686ac86ef07d402090e286df10fc0034303a8620a120d8c1b1020e09842cb40fb81f62cda0c1c5a5159100762e7801d03050b6e9ab803c857f47bc24b84c884df391c7f481251dd90216042800684cb1224003425789b2137c22f4221807a4e1c317421585c62c0a0f0cac305c62b8a04ac09b012a009a0e3c06b07ed07160f481c7024106ee0f08406833f120410a81bb038a38ba08cc19f000d007600e8017023108567998f11037e38820fbc257000d07962c59174835b107400341a78c324a3408941a19cce3d6c0db8f2a833f180ca348e65086e41220bfc3552a510546327864b075904d633689cc822711cc00341098446105a064c477000d006e9e18109003616ac52d40af86ba0dda01ec3ef000d00d62a68006806302cc010c021127632e44cd4021804224ec4c4824b006a253c018898112620d1c1ce86c9134615540d0826d12f2045431980fd05b6171201ac03100422624364854a806300c449d90c1132d00c649d8021131226041258931068e00c41ce803504da35844a7802f12bd00d64cd8021131200f44d183bd0062260449d824b12620d1c1ce8497006a06341f08765132e1c7c1a7894f035a069c35b8027010e103c27d84b6806b24ec0108989007a268c1de8981049624c41a3839d07c21d944cb87e3283619542958021131200f44d189811276092c4988347073a0ef41f087650fc6506c32a933b0bfa1c7c018894f062203bc0cf929b057e021c01a403d806200844c489811276092c498803d129e1f841b7403d975a00c64b68979006200844c489811276092c498834707be1d943f184a10a9500c601089890772260449d824b12620d1c1ce9227129d0086422893a800f001c422802116ea00c45b886d9091a5172018c02116de0d34010884516e9008610a8f87004200c4089402184420854010898b007a01544a3403d8042088401e89650d92255c00382b912e207dc13a897c804302bc36493cd02fe02bc364803d077a29e48618020815f0ef40bf81350d92032401e8a7900421d943f186b90bfa2b44543865504420f340a894cd03ca0954a1b838d052202bc1a141e582fe04d45364151a8ce29b209ac0c90d920dac064886b0d9200f41d08b0127461c9c3f481e5158103260bf86550d9200f41108965128e00644b880070442251c4c581f712fa439c4968d5b042a439c65c815118aa04d422a80c883ef088436483a1042a092c4968051131905fe10a85270756085402a8b86806300c410a403d8d92001c860826f007a2b6c10a83d9000e088401e81eb000a09940bd90eb29f607dc536403d800e00f42b3817f170d00f6003826f04ca0a5410a830d007a21ac54942c98bf21012137c2c90d920e741378007060609941d783f515a22a1a1fac39d04de))))) (q (q (q (ReplayFast.packedGroup 6 0xaec32e80c91c821024721862101823922295c52b12b215b429580690242158c05f80851c7515b62b1852b004202fc24a82651f5114ae2b4852703f207d44c7837b0202000c020940c854704f415144bb897614aa0cac52703290fae72d8e5d08563982034c06900d60fac62281f480d3149c950820f00d20dec934456982222be22b3d1a90ad915862b18ae88ab710dc21a841d1c763eb495b8fa4842b085436845598a0a1a8a1fcc3f91d2114ee29d903086730ce483841e383c6111c21b8fc889ef16a427b452b8a5641a21fcc3f920d515363ea93d08a77397c2169038864f1b1c193452ba10610b474745299c7e10cc7e444bb897610242198e74897741742208e82895317740b244a18ba6470411bc54f046e005488f448f9c7e10fc723445d9c4610c470f444b9e3e3c8c2028e1a8893112c2248441087e39aa225d04b1cd2111482944499cca1014826442988823f3a206cf7108823d9a1fcc42d088242121f4ce9b0866423a1e5c42d1ed10c1e247944b01ae0c1a1cfd3d124fa4eac87d436b86d610242198e7a86d73a2422090628217042c8438e93085a41b21b3d0a308823a7a1a4c43f088a3a3a174d18b11890916122907306924162122c2e90692111412242e985d210742168e98855f0abc1b3843508723a6a1b3ce83080e423a122c2451cfd0d2621a8439085639c2174d05b211a111c74042af9d3e42b421b9092854b393c7ea842d1fc90a667549099085a41f214ac2951d3639d42218e9e852b0a5483a840720f10a562228447215909d613a8e831d36107473a427584ea41d421b905c84eb111c216908e8473110421e9074828b05141da81548217042c82f84331ced042e220810a846f1544206845883130624721420b9c8a10d472042019c8e08dc72241cb9faa3fc42048fe482ef4d94167814c82cb0d240b28fcf08123f6a0b2c43f08623f22072cfb91f6e10ac7df407983062ba2009c17701be004c1b380e500f2072a072cd3f01ca29940bb82ed02ca283c10083fb068a28f43578a2082ef290c69f8a4b02ee26c41a382011442297c1af857484030594507801306ce34fc5258a6501ca0fec2ac82a5147905de0eb80de82cb34fc0b293af01c9059606f801b147a4ebc53284a10fce1bcc3028a5f07e2298452d84910b3a06b410040df81be299469f8a4b00422b4451e80e500260d9c0b28a0f240228820b2c0df14ca34fc525802115a228f40178a2081bf4ebc5078021285a28f407a8d3f07f2292a009c013148600c40098a430416037c11c8a2081bf004c521820b02ca283c69f817701ca299406f8a4a841734fc525817714ca0394105801b057228f2105cd3f0026290c0bb80e514ca292c507820b05ba28f413a8a20841734fc50789b10026290c0bb80e514ca292c98a87650e3e1f8c1aa95212886014c5108a610bfa296c2ee825d07d21244332417782ee50b451e41cb86aa12ea009c1cb147a004c0bbcd3f14960abc0bb41cba85a004a0bbd3af141d037e00c8a3c802734fc06f80e5149629941de81771362004c3b287e30396006c2508a3c8397299469f8a4b02ee26c407283bd00261d943f1871f141e0c44a2183fb01de17f451e9467144105de0eb80df9a7e292c01080e506d634fc0728a651a7e292c01082e328fa298498a876909c2037c4d88347079e00840bb818d034710ec04281ca82ef34fc525820b01de0214132876c81bf34fc525802105c6297ca3e8a611eea195452d819d06c21ab428480df0c8205dc34f869d24da189495685290cbd037e0ce83cf1a7e292c01082e328fa29847ba865506c20cf417493150ece1f7c52f85090d5a296c3b283bd05f20e7c14a916f297a1d6c51e829924da00bc06f81a286d70dac50743b79c320ebe8f881128733414c825842b209d0dc601082e314fe008c4ea436da06e40fc2168e6286933f5c7e5842b1fd10ce674b842d21150c1e29f92b30a82503c237804f09b50c1614583cd21d60e62180c6b1043b0b2406c92490241036618082c901b22754a168555043a279c4ef82af137503661648301285a0f44090830501b20edc36683af092203c41e59302860b277c08a88471376008407a88fd13cd0c069d782c98602280416489bd0a4e0d2409043018db22802164ca010db20c044eb8a01024226cc21485f9091a1cb416485ad28763362180c9cf1a7e27a418089e105ba0a1c5008121091a24042fe8d6486032804090848d0db2240496785e10af50a6e22584490856110c81d422395d2008c538417181c605c20f0cab9227a4cea00fc01f15ca354c28287ff03c1007e171829b137e354c00f8acb0d92046c36c822285370b7c35242238152088a05fc29b0602354c05f8a2086030a6c057852706020c141f8811b011e1414054855d08760214295430585362b941718ac5039e2872180c121060a272214dc0af1a12149c14d830105c2046c1bc86d9010a2b6436491a08603342408d8a69061a285a14dc9c113850886324829b04410b6e31f8062844702147274221844218bc11180c2848b39b42218e80846f110c71f4235846a3bf4780842b1e0d08d611a8efb08863c0a11ac41d086a3bfa0f3c1ad011d078e720841d1c7d020e04181e3088e10dc2038efb22563bfa0f1cefd088a10b4783912b1e01020e9a687d90a9e447c0418f0708723c02041c437080e) (ReplayFast.packedGroup 6 0x14602886c9018101461d280b512920084062898500a2264a062c021069a24da060cd3f130902d601085270756264a053c04b0299026660d924080eb00cc2284063a85a3e1c00d806300ea029c04c824c814f211403a40638026018c1ec801b00420b7c05a80f5014d02d600d81fd1a55018e00d8021090e01d444f8b3f05be018c4f340a793be008c59f4099a182125203ac01b01bd018e0428858803734fc249849116fa124c2488075003650b45a5401b80ea018c364849300362d5203ac2bb00c61b1c249849100ea2d142aa80c101322cb40d68fa71ac63ee41af8182813301d403186c70922124c5a2855501820b747d381ad1739021e0018a8e80c7124c248807500c62c9a03ec3b9068e489a031c4931a7e12445be801b092612445a582dd00c6124c2488d99155d01a65d08b4b164e2df400c8aae8037124c2488b9900d2006c09e854503e9006e03e83cd0ca20b4416b8a2d0c12026400d84970286033c0628455010e13ca04cc14128ae07d40be80a68037006c249942d0a5e07ac2b38143070602c4916816c80fb07aca16801b0922124c1bf839505220a4c22c92d3028204f406783e50ace05ac130861b00fa0e7c29784a7238200d203ec1b108aa1f5403e4095916a002c9ce835505da0e0431085b30bd20bf46dd880f081501d69db80698926004a031c493000500be7a28f4b08563d0a007cb850c0a2cfa001d3af1a7e003c0828095005e000c075402f80c6000e01780030025018e04c8075019a008403480b500c602141f64063813201d40668069001e00c4126801300060d7c1f883cf01b2018c08093ab050a302c1f5410186be0cfc19e863723e2096c17983f303f605f418184af07d5036606c800f013201d404a80cd004209341d083c100d202d41f1876b0e1e126433480e901f204dc2f7813080c7000c1af8063067e18dc12d80dda50e1392031c00306be12640d588d9250e028c0fd840f00860df403185f526f9036604c8075019a01a405a800f012a0084018824d07420f041f1801300060d7c3b484e107e2023c59b89df16aa0d1c0d1843b010a3dd40c681cd0caa131c19f863702ba47c412d81fb250e0682034c24d0042177403440b580ea4dd406680210782025404c803101b22f5c3b5870f0eca1d14363824d001e1b241648b55050e004c05a808501d203e409b82c7090e464a06cc6c900990336080800e812b004c5be8003005e2cfc1e08b85019a1b1c04a40cd800600bc59f800f022202d432a80d90e8e1f9ca1a40b5800617741af84990d361a8432684ad0962018c1be82f303f603741f980cd035602d2031c003079e472419d833d04ba0694031808907e6106a03ac00f00ea041601081018222004a05ad46503fd01d604c811b0202003c1f8808f044a0f3c0828135005e01d40d68fa705c202d42ec41058236003c1f8808f079e01d40d68fb906be02a42648e408203097c5be40eb97422b445a54099801e142404c83f102c502d61a389de809b01341644095801e04440108563048101361a38b6c801f004c2b18073020a15c4001835f0ac601cc1f78101020a51f400181730bba003c0d2812d012a0a14075850d009a0712007c56300e604141e7820f0a1e003c0fa92a702d9003e2b18073079e083c00185dd07de51f4007809b027604fc30781652816503c8ab400f800605cc2b185dd00e64edca3e83cf02f60a0c007926d0a9218f460594d90fde048428680b5048905ee2b18073020a0fbc001816d06ca07e402686370bba18f20b9c3cf033a51dc0b9800300ce027c1ae81de82e734fc0eb807282cf0b741a586c10d8e375a095c48117490366001802f167e008412f80d880e701cc5bf40d996320934970407381b200840398ba50026000c568802f1699048e16f801281b3004c5bf802105be12dc010802313f501ce091807f0042155435886cd025601cc06c850d010a391405485dd0cce08b2095c55500fe04ac286816380ce004a095c12300fe00849d7942d022a345477c41238aaa13bc05a820313f50306210927d275a115a05fc0bf07b60a9205fc36d024635742168e3a816b10ec5d1407f80fe004c1a9818a80ff004c44f8b7f017e01fc9d780c114fe15549d78ab5035a1b341b0942d016a2a3c16e81228183155400980bf0d9a01fc44f83a707a20d841bc8667285a37b410187f5016a143c2fe860704ce1a34060812b030606b4091412b813e059a091d02b1ac640fa060c3bb165a2d4414382dd01fa0b1430584ea817f01fc009889f275e1ac406c942d16fe0b945958b69169a0d1c18c407fa76e004a014cb3705ba2c42001c0290ad2000a02cc08d0685000e00185630052008405f805900d302a42648e3a80b3066c16f802080530154001c00315ee198c293817302c607d41f280cf018a04ac35e400395ee05ec090800315ee021408d80690ac602fc71d40038a56000c06085688007000c29581210042149c034802901b6012c023819500b21b6429e84230d32032202ccfa31c76070c78b402980420e6c295400392b214ac06a812300060a8c10840038a560354014807f019e048c062800305464a82001c3e50006082402c41238036048a014c52b0052035400d80c10247060c2b040c1819e0e6a014c021061a0084034852b0ac647341e4951314d238dc5af83d3057a048ca6180291c7e)) (q (ReplayFast.packedGroup 6 0xcc0118021012e027c02640a787620bb400783d90066008c0108097009a1b241af8025003603a42f88199018618145a84069801e00cc0118021012e0134364835f004a17ac034834700ea00a4176809b069e1c8439387df0fd245bc32080131b4a04aa04dc00314fe0b7454740758d92000c98a87650e3e1f8c1a7855e80d3003c01980230042025c026835f000600ec53f85af151d00ee36483a1055900ce1af85dd00460084300807e801f004c192800f05da0d7c96f8b7e801f008c0108097064a0d7c01285dd00762dfc30080330d8e01a40078255022e1912019c5dd06be008c0108325004a2dfc3008499003600cc04d854f04ba01d418793a509620c7204dc48501c602ca01dc02300420c941af80250bba006c2aa866b005a00ec363862f0d361a8427d91f9299100ee2aa866b167e2e140018aa1004600841658287276e2c62012c5dd0046008400d8003259e18ac36386db0d9a0d7c012866b005a026c59f8aa1170a004c5bf849900762c6414382ca8137008c0108025005a000c04d80a7141d00b6335835f07ea0954a6e82f3005a150a053c0230042006c96786cd012e013436385dd0c56026c001835f151e47e401d80a68137008c010801b259e1b3404b86db0bba18ac2fe86c701850096011802100364b3c36680970db61b1c2ee862b0bfa01a4012809b017a030e0268d55002102f6366835f05da06345fa80230042025c02686c700062a3c0098623014f0ae453f409b8046008404b801b259e1b1c36d86cd0bba18ac2fe8069009a00948aa801300060bb41af92df04e501a60018aa1170a279c5c0819122a90096011802100364b3c36d8097000600940c680691542279c0c88b8080d3008c010801b259e1b6c366835f0bba18ac3638003013619cc68e8637002647e401d806901ae51ba04dc0310046008400d92cf0d9a025c36d804d0d8e177431585fd0d721fac37b87e90e4e0d7c001809b0cfa34748fc80a6813700c4011802100364b3c36680970db6013436385dd0c5617f435c87eb0dee1fa4393835f0006030c34f809b0cc202f4053c0fb014e00ec8ac8a0e814f029c8ac80f0817b2fd405e93bc804b008c010801b259e1b6c366835f0bba18ac2fe86c7012e000c0638227018a0f34304860d04aa166413e82830b2611fc16c84e318460bcc9f986550cfa12f45bf8031004a1ad43f480110e4e03bc09d820708ea2aba062c0c70046008400d92cf0db61b341af85dd0c561b1c04b800323f20c54009803b0bf601a204ec003013a0046008804c8077006c06a83b3009200ec06240c78046008400d92cf0db61b341af85dd0c5617f43638097000603ac344867d1a3a18dc19f85b90c2203d41478269018d03d600180a7013a0f04001804d01f61ae43f586f722aa03c600180cd07be29fa053c00313ce08744ef8387014d03ae011802100364b3c36d86cd06be177431585fd0d8e025c00180c3253e03c4075821d22aa26ea075c0eb009a455406640f19eba3d841fb8f5e81d72e042e580cf835a3daa061d48f034d03061d0933a80fb1b241d0800314e204d457c85cd055901365008023004201f45aa804d0d8e006c57e825506be17741d692cf04fa18bc2c680c2809b2bf4500807d16aa0f3400180230042095401282ed06a24a442ee83f505062e840098c23055500961d0800315722804012804d07c235843b28ba70e3e33a40778bc080fb000c55c83a10046008457e80c11662033c03e8b6d0c46004a067c02300421b1c0788ba08183456439287470046008400d80fd004a0b7414f91c50d8e146a008c0130742000c01180210d92004406089bb151e181415c81e114fe03343118a70818300443648013018232e41fd8b4c81831b2400183fb01f5027e36483fb16950046009809f01820f34364802507420f843b2948307421b240118021073a0dfc087826104aa004406b8ce52442051a008c3a10d92008c0108293079a4cec2fe85c3021e098413181211ac22e740088b988183008c010852d079a1b240f5834506b204d41d882ed03020304123828d02a21ba499a865b0b06009c3158b1d1765027e00983cd0742000c4dd809f0bfa183430481e1068a03340a883b105da29c4190823b0b31027e001946714e100665648ad700322bf204bc09f012e140c06740978036027c2ee8e19012e50a206cc5d70ba21724061841f05d5033e00d85dd076d025e1d78509012d02ce12a8644814f059c4ea4087808a029a039c4091c59008e69f81230006033c0118222806300941dd83b9285a021a012c00329d1008e00980310166009436686c70236092c0678023019a000c55c8a97074a2b4499d822b04622a3a018c0250d9a2e1436380031542027407b93d504624cc2012c0030236048c01880cf0bba01cc24c835f0c02009435186a10c9a195433480d901bf155c0ee40d98236045468a82051dc6008c066402586be046c03985dd0246033c27d8085011e009408a8d151c1a4a7c226402584aa009425c40cf819e000c4dd40cf8602033c3638a010d924ed44f340cf9a7e28044f3886b13be0e8408d81fd00620f0c0d7876507c20f8c09a920106e103361a38003152d03161df82b481831aa41ca839707060d540948674816b0dac19c4051926e01444bf8cb913250146010805102421b64261893680a300840288f871331) (q (ReplayFast.packedGroup 6 0xf9429b801b09860a2427f9121000607e414b83e5008e14dc00d84c3236e0a24920801301910066246812080270e2c1c886810d320cf2002c003000a1b1c42f401187660f9400193b70766092c014802500220a2c0f5801306620cb413180090616008c28280190d221a646b480328047000c0e793b7049646f4047926d0381004e00181cf004a4edc1258029237a008c1d9926900220a2c1e68263002600c41c8833d0616175c354926d000a00d436380650d45004e0018011276e092c13183cd039e009401491bd07660a2c28280191ad2004c1c8800906160cf42eb867700670f1c2ca4013a76e0ecc12581eb00260c12018c15507b900a61308010804b0ecc1f2800300224edc1258025001601ec03b8289030e13e4200402587ba127c0a9866b0006148c27f84e6804709540084019800614141d98019009e03842364011876600441f240198006141415b401180260f349db824b076607ac00c801100060064010850503d60ecc403853507cd008636c80028033000c36c8003276e07ac12583b300420c14282801903f24f3c065864d08d500860018019079a4edc12585190a260084282841909690086354839106be09dc14491b700b20d0c2a785d70d0a19ac8868034803343040f5828b079a0ecc1b9801901c60a2c1d9835f26060ac200cc54f0829004e06d83e680230c148db8362801f078c7228fd9085a3f32001c0130006008c9db8020800734fc0088025001e000c574801914e10096012800f00221b3411e4025801e34fc008800315d229c401280198f0a0062012c00f1a7e008c1d3801100f2008403f8555042634fc0078003026a11ea008cd3f00460084008800f000600cc2fe802904860e9c012821d1376279c1de86c928861fac00986f700c204d41f040258052008c010801b004a0f341b08031007618c433e814880770d841e6801b01b21a340b0880f03b6500a018c0290046008400d83610be6003c12180330c120f3401885e90bae186406c808d0d3a0bd4325880f29ca190c1da81db29cd00c601880230042006c0128033005215741b085f3016e003c12183cd0c62044c363809302ea00140cb8427059a05143c14029802204841b080288067008c0108025003618ac316867b0d2a151c13083cd0066185c2e18323007605b42c0403b804600840eb80338046008400d80250c5618b433d86950a8e098401983cd0022000c090807d01b100c6008800f023a2732008c0230042009401d81b50036147469f803106aa0bb402680110206041c00983b10cdd013601880131a7e32e45bf40319a7e06d4007866d00a6008c010801b004a147469f8003006201341d0806907c201d43b28117222e283a03ac0230042006c012851d00d200c41d383e10eca1c7c0078003002203bc6748a7080a734fc0078ae88077009401986090c1a04bc2fe81b50046008400d851d000634fc5bf8479018612da019c0230042006c31686870c55009601980250053008c0108013043617cc5cc40258052098c007803b0932009201dd42d00a6013401d80330052098413183cd0bd6003c001807522de19045cc80e9011201f617a82f7101d01d600187dd055229c2029cd3f16fe34fc014826300a501a6364804c807750b469f803a80a712640448b7c806734fca1680330077003c3c240338066184c34786950d3200a4197836104c6008c010801b00a6126401d91f1011212f409092b7033e0bfc21e842f1d1100ce0198053801e2be2019c02300420f3401986150b861a2c34b8029065e0cac1308263003600ec25e93f9004e011488f81128077008c010816b002500ce1b08029285a008c0108d3f001e006c317901900222ba2014cd3f285a00a401985fd06c2003c01180210036000c5748a710f0a030a019c0290046008400d80330d0619fc31740338076008c01082d5020e0f34169837f071a00a41b0800f00360d0c02980330c5e1a5c34581a90aae162c0fb813b244207ec5104033879a1a3c0d4803280a7008c01082d5020e0b4c1c6800324c606cc0ac80530d1e18fc01940538046008400d80030c5e1a5c0e9811280770b541e682d3072a0e3487f80291a7e50b433480ab292602844a880230042006c2e8862f0d161a5c1b0866906aa17ac068800f09be136412b84b515ca01f45d24029805219a430685468067175c30985fe80530f34014802d8cc2526a014c00f004b022457b400f804600842ee802506be003c1d68255005a157413e80ab0b1a037a007c00f0066008c0108097009a1b241af80250bd61774014866904ba0cfc0c6803b0c8a0bb4034915500a617f43ee85c122de1904009869f1b4a147c2864069809a026c03a403b86be00a4334825d067e06340118021001e00cc04b804d004a000c2fc8ddd024200ec9db8a0e807700ec1a38b668053009401485f901c612645cc40298046008404b802500520484044849913f500a6014800f00660e840118021012e0134364803100060f84009876500d2026c11f920501f501a600780330046008404b804d0d9200942f5803107420f843b387df22de08ac31a80c10b421d9410c835f0bba40b42b785c701da1eba014c00f0006004c0148069019a32e425b4069801e0f6401980230042025c026801b262a1d94364871f062203bc04e402980d2003c00983470052026c0c880a7001e) (ReplayFast.packedGroup 6 0xfa402e86931d5101760038e83006e3a3c21783e900ae12ec02e804b0062541202ec6c700ba00dca07805880bb001c01b84bb00ae3a0c747842f07d200c48a84057806e001c02b8e831d1e10c474f405780ae1014219909280af428c21c9082806f001c01b805700b900a6009807f269e013c257846708b6164408985530052055c03c84a280bb3f7421c8ffa80af001c02b8275008e015c0038275009a0a6401b80650242021400d805d0d3217747bf895480bb1a648d9405780ae00e62c280310071015e7fa8037086e001c7ee403980ca104201bc01b000e3a0c01b8275055e3a6c01c86950d1e1a0c7548ea72006015c31a85a709824d5ca828e51009e15f471283090c8e1f1c30d92130cae3a9202bd003014e13040474039806e001c13a82af00ca05e40e240378036001c741807503cd00ae03f8413082200342a9855104f611640894029809e055c8719510800f3354003840300520a54015807f009a00dc5f0806500ea025c17d4037888a3fea015c029000e0d241b34029800e4eb4014807500563a3c223909e80531894014402b880608e41b74029a75a023402980752759001e0408007007200dc02e809323e240a466a802900f6108c60f8f7d2006017c39c873d225a1c6402b84bf011a133403e8de908c24d5c79e8ed7203a1f94015856b0a9e08bc88f82f90511015e0148c1f200647c481484231efa017c39f870119aa04fc851809f12a212bc7868f3d024a229a014d1f12052335401490ad087a428c22d8057200602b49d5808f098a3df2056c5a919aa12fc046852109b23df402f873d0e321e446f4821f1e7a12cc85d409380ba0204003803919aa4eb4895800b2a0a035422d809280bb0204003907900ba4eb2040c007007233547e8803b862e023405680c7001a002c88f82530a9e10448a380c4807337ac6c5858502b500de0038e751d3e16142d8803709da105201bc58517c233549d6912b0016105c03e80d508b600ea003ccd5000e39d45f0802500523a6c1fb8e8f006e3a9c2598e250102116c02b91f12006395401c84bf011a148426c86e51c6502062c783d7082a0034005831704a6037a01bc0251d360fdc7478be119aa00dc80184dd00ae16ec9e880ad223e002c063405788b6153201bc0251d360fdc747802917c2335431a803708b647c472a8039097e023429084d9025e38ca01cc08f27561314719403797c233548988e510072389418b808d0159009603a8142800f10147e88025000e00dc18b8cd5027e027c2578f37036e108c7b94037804a101466a84d5006e04fc7f54037a69e11f2003cfd1080e00940428081000e101484f8037011a376c66a91f1204a015c2f680ad8942455a02bc08d097e101c202909f1bb6335422d85210faa13648018f7909ee06dc31a8f39096642ca01bd26d204a167c9d5831712a249f47bc84671e1242c476982c3015a03fa012c405080e00dc84f802524da40949d593d1062e25447bc900308ce3c2402f82e91da500962038405006e427c6ed8cd5011a009424b852108b608dc20a800d0016094a012c2c123e2409414b8ed3011a12fc6ed8cd508b614843ea84d920063de402f873d0e7e1c643808de9118a3ce4784804f004a0ca201bc40519aa050409f807b028612fc03e84d309aa4d5c8018f731f1654b48f880570ae6408402f87390e7a44b438c822f1bd2064c17c8f37029e00da0a1c031013f44840a1842080f701e403d809f2242050e2a784f08283048403d8278827f01fc22d812b022613348908421002e53b209ec45d1c41008e0118e87080a422209dc1d503b211042199060826b10e42188e208263425c2028e88819f10ec067412f8c6a13da07fc12f031e03fa097c217054e1cfc128412d80da4ae2095c07f094a044a094d1f1084a09fa08dc11b1e45049e773842b1dd9048e0e48437037e101c828832f1ed9046e78e842b1e35045e0468497022504061008101088a101c7e640ed835a03b2089c3270a42014c009c3830025043e7a3810f1e89044634685d705b5043e2048f42820f120c0904105984601041e781a503e5040e7178e2b087e38c2080c2011fe6111c7e740fd8416101c21c8fd881f7099402840f5811a1272078c4b303d103be7728eeb08863bb2076cfdd1fca03ae3558fe081d310ac20e90ae81c710d483d40e18042018206fc08d228d000e2ac800281b70c1c00140d989b6000a06bc45f000503562928002819b15fc001405d80ba000a065c5110005031e1d48002818b0c4c00140c382de000a060d2b3000502f61cd8002816f09ac00140b38452000a02ac055000502ae7c38002814f1c3400140a19762000a04fd3510005027692e800281374f040014097a78a000a049d1d7000502362918002811314cc001407f8a62000a03ec4f9000501ee283800280f31404001407589fe000a034c52700050196246800280c3150400140598a7e000a029c53d0005013629b8002808f142c001403b8006148c177867b057d00ce2d891f106520b52018c505000500a69f38002804b153c20b4023886210e474a40138006004c282848d14ad002600483910d321a34190401380060e540fc83e50026439c65c816909fe0a5c24685e90926009401183c9298244840644025a1ce02a46618bb9088a334a011c369024e114a00cc0190005004e00185050006)))) (q (q (ReplayFast.packedGroup 6 0x1c10e8009011e006449581ad04ca422c84390890d66421430986ab210500260048019808e001c10e86c9002e00643498075275a072a004c0150062005c34980db2366291a003c075002e4eb43498015003246cc02380310012001c050803d038e00bc5724007801200fc03b804700ea0cd400c8017275a1a4c01b80b50d1a042c34080150d56001c2e4805505ed00fe00c8075002e4eb434980090d021a3400a8031007a00fc01684cf0ba2172485f8266807f006400b80370d021a3400a91b300620e141e6803f099e005c3408015003217442e490bf022100fe29c8cb50bf229a402b403d8bba005a01bc017002a006403a804700d64cac0549287044e0f3c13885db0baa11bc016831a803b0a249204009802e1a4c00a8019001203042374009802e00243408047007e04b419f400980ea005c9d686930d1a005400c8047006201cc08c810b016a06f401b80db0082061435580d5003a0024068803c80130e0c004401d802e0064349868d002a036c0238031030a0284340846f028e145c00e82f10441010608c8073037a06e45e48e1f0812387201ec01501a6006400b869301b602d4346810b008e00c4a8885210d56118c0034037803201d400b93ad023201cc0de86810276152c0474017803200dc01e842301fe005c03a8019006e00f49368283008e006401b804103120994493404180ea006401b8047006201e408189c9002e03fa01bc01900ea4a7c0b24017889206f42478e42802b005c03a801527a249b419f40178846005600a80370032005c087402f823202d41ed8096802f01d400b8031172d005e0238121032200dc00b8031096d005e0348886802b00dc02381210032013406480e5002a046c0dc802e802b006c02380a90062490404c8041002a005c036828900b60dda026c01b00ea023c026804700321a3431085dd0152001c15281ad01d500de00c8075006e006c026808f00b20324346862101d9016e6ee80e680b3013400d8075008e4cac054800d044e07b402c805b0bca178c8a6405b802601fc0268075006202240894059808e00e600d85f6806f011c00c8037007212a40544039806e01d401c8c2300d2041201cc037003200c401c805f00b207d452b4039806e00648d9803102ca024c3498059039607d401c4059807e17741a04037808e048400c8059029a052c1068081006d016602c8019007a1a0409d868d021618d434981190c2602fc07d80d880b3006401e8693016a1a3408586ab000d00e61ed8a46805702447164023816e3db42028f688033006403a80470062008c014802b0072019409082cf07fd00e6009807f044e105c209855308b6016a015c023002601fc026801900ea00c41e7820f007200ac22d80ba8047008c0348059010e00c404540598d260162045c08b008a01a41e7820f013a4d5c002824922fd022ea058413016602f49404087804600c402a81768047008401880230212012e025804f03e9008e01880210182008c34686812a0a4544025805908e2143c29c85c88047021c010808b008e46cc012809f008a013c0538023043a1b244d4409f804200c4084408b80ea011c11380312a0a4d5c03a8047000a027c9958280810f00c40438021021100660f781ed00624d5c03a80470032089c27181b32a0a104c03b828100ca001200cc0ab008e355c28a8389071e00c43e8833d0d0219f42de8125011601641fe8018824b002c13084172816104c2a8861100ca189a039c0731eca0f2c717407380e610cc2208f6281b304ec05a83f90b421acc36586590fd9029607b84e880e3057c136402380e2008a04fc227066e437434d407180e22f240db81c308663d6a048ce31086238ba038c023014a2f240dc8e31086238b2002c0750009008e09e80711e6210cc79a40058062040c048800503ea011c06c4005820647dc04f8489024a0ccc01180050062011c1ad8697014e0cbc348809101564d5c02580bd082e19e42b5854f0aa2184415d813112b6021413784d1027a166c2e387af0f5a44b43b78393049e395a092c031008e027c2448103012202ac00291f7004234fc053812502630b24097c6c91385049601b826512b5036652b802101820154238822701b1027e0238021013d00de01b8e42813f040c313809f01b102469ab81d101220ec40bf40bb8a42022631d80bb0d3501c609e8135080a3cba011c023214a3a842199094800b040c8fb8031029a012c20b8553099e4d940a5800500e220fc230808900960422081c42302c903fe081840d088a10147b2407380e638aa06fc189080a10a206ace3f00fe390c040843f275a391a062c1eb03ea11a4290804b054102de21984391ee102b672384311c81029e0568131014e10cc75140ada14e422c21c8e96814f10c409840a59cd2399c2188e6a813f02dc113405f80be0e6204bc01b00af015c29d409380363ea47d384091f49020629484090882390203dc4c71cf9017e02f8409087e414203cc01b0149017e826843120910176946862e80af015c20484411cb9015e72d8433205d00de78f81c31f75001e02b8007006e12ec02f91512a0a012ca07805d00f2016202ec05d006e001c03d9083086e427a03dc05d000e10f41f440798d26015a02fc03700ba017c21984370062427a02fc05d000e00dc841843d00620fa202ec007006e015c7418e8f085e) (q (ReplayFast.packedGroup 5 0x46c2011c00d0766009c031801f099634fc1ba800500ca048404284871a021c943878ca90265007e013800d00c634fc1ba800500ca0484042848701ee34048d881390e3e02e43b2801f05c20b8c1f381f907620b9c57f401f80c634fc1ba800500ca0484042848701ee04e405c91b107ce085459d40198002177411a400d80ca006c028801b000a0194090800d003202140008e4509363b1408f8faa803310ec03880a50042026a006c01b022a001403281210032009c0428c331862383401d829d253e01bc38d800d01de094c9a940198032007c00d8115000a0194090802304da10ec0008eea80473b9c00e8e0d021a10dc3299150803b0b3c03e80f48033008c05c801f000a0194090801b090e021400c80a9008a10540248a09003a34fc03183752361008e00f801b022a008c00280650242006c0128eaf178a0a5ca5094fd0aa202c40958117010609b4014c43b1c29009603280050036126c757402380360454002806502420214757849b1c19007e013801b022a006400f81271dc90076032801b003a014200fc005007100760328a391a7e085200cc00500ca0484042801b022a3832002c001000a0064032801d256e05e41d1401d80324fac2ee8025003a001400c861b0c42047400d806700ca008c1e2801f000a009e00d806500a1007e057801f21e611da00ec0190bba001400c86250196186c310801b003a0d849f5802514d2135c15982fd0ba202540168170804b04740028019275a01947d3855b1f55008e08e8019275a003a00ec11d000a00649d6801b00ce01941e2800e80330474010801906c21a8435193d101e200d200cc3610042001403286a3003201149fe4019823a4a7c227401581d2005200bc0f915110056071907680130194504400780020182002c0e1000301d40008009000e1a6434b8005003201bc02e4005800e1a6400a80018012001c34b8699006200140008025015a10cc2028fda800300240038699004a00c434b8005008e000410e80a71a7e0d7c09740018062001c34c869700120014000804f021100160f286308003002400386990896002400386970d3218c4018940b000a002c00480070d0a1a6403a801714ba448400040058012001c34c835f0009005e018804b281500060008017036e01ea00cc18901be123a00bc023005500560b2800980ea011c018807f0026002494f80652242002c17d81f103d607bc0838c1b004d002600d80070d32011c00480150192355c0144015800e011c01880a906d20072004c01b0062001c34c800901920a5c0fa835f14390026003804706be02a2003c01500ca005c34986810d1a46cc03a8047275a) (ReplayFast.packedGroup 4 0x48412c827f0252000407e8ff30246391a001c00b000a006c2bb80a9000217740048003091600645e0800b000a006c2bb848b001a0aec0328121011e10ec0c880150146239c02182271d6a3d544708f76802b01ac0674003800a006c05485dd00420194001400d800a0194090801b0536011400e80a3011e01ac21d8adc8013001400d80a90bba0084000800b0aee122c0328009001a0a6c001c2cf008a10543268002801b001400d80a90bba0084000800b0aee122ca168065001a005c5408a770d923f940d68015003a023a00bc01b00ca014403282e31535000e1af8002801b0014054828b00220ecc1b4823308a62f2c06e400b800a0194090801b022a003400f8023002e00a449f893d0766009c06e800b00de00842ee8019101a0d5c20a86290bce153c0128610804f006c011801f005224f400b800500ca04840138085001a07ac08a8baf0002177470a8e17086a110c708803b1c1d00a600b800500ca048401380850036045400080cd236a023c0548028804734fc00f80651536008c00bc065003e005c0134023804e00140328121003e0214006801b090e04dc387876b000a048408a8023004a13f418f8a9919722aca012c0010aaa030c239808e80471c3c3b59314803f00140328121004e02142438d3f00c60dd400f802309ea))) (q (ReplayFast.packedGroup 2 0x15440098015095600340468117002e1f5c0fc401787060dec00d8065057a07ac06b852108ca0b5a006c0030012006c00280650242004c02592b50019005602580c703ea0f540dd401380ca03cc00d801300fe4d3c25280c4801301940048a1a801b023c18b843b01fa3fca004c5dd0016000c00280652262) (q (ReplayFast.packedGroup 1 0x1c000800300d2008402940039a7e000400280030016002430d8033001d00260008100800b00240f5800300160194002801b009603cc2b284150022) (ReplayFast.packedGroup 0 0x42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35442 : (runProg 6 (evenMask 217) (s35442,get4 s35442 0) p35442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R (R Z7478 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z5050 u48 48),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u39 Z2804 39),Z6692,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z150,(R Z4256 u20 20),Z7770,Z150⟩,⟨Z1039,Z5221,Z1039,Z1039⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z6220,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,⟨(R u124 Z3086 124),Z6850,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z328,(R Z4588 u100 100),Z328,Z328⟩,⟨Z1316,(R Z5421 u100 100),Z1316,Z1316⟩,⟨Z2275,Z6378,Z2275,Z2275⟩,⟨Z3357,Z7138,Z3357,Z3357⟩⟩,⟨⟨Z506,(R Z4833 u48 48),Z506,Z506⟩,⟨(R u93 Z1487 93),(R Z5738 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2549 113),Z6542,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3644,(R (R Z7398 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4058 u20 20),Z7607,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5083 u14 14) u20 20) u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6088,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2878 120),Z6756,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z188,(R Z4310 u20 20),Z7802,Z188⟩,⟨Z1111,(R Z5263 u48 48),Z1111,Z1111⟩,⟨(R u109 Z2128 109),Z6268,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3103 124),Z6872,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z357,(R Z4706 u48 48),Z357,Z357⟩,⟨Z1355,(R Z5472 u100 100),Z1355,Z1355⟩,⟨(R (R u109 Z2328 109) u110 110),Z6416,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3462,(R (R Z7195 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u91 Z546 91),Z4893,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5810 u38 38) u48 48),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2586 49),Z6574,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3756,(R (R Z7422 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4138 u14 14),(R Z7666 u88 88),(R u65 Z63 65)⟩,⟨Z930,(R Z5121 u14 14),Z930,Z930⟩,⟨Z1830,Z6134,Z1830,Z1830⟩,⟨Z2946,(R (R Z6784 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z270 u38 38),Z4370,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1158,(R (R Z5317 u20 20) u100 100),Z1158,Z1158⟩,⟨Z2197,(R (R Z6310 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3260,(R (R Z6937 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z392,Z4770,Z392,Z392⟩,⟨(R u91 Z1411 91),Z5541,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z6452 u88 88),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3506,(R (R Z7296 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z575,(R Z4938 u20 20),Z575,Z575⟩,⟨(R u29 Z1568 29),Z5980,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2626,Z6608,Z2626,Z2626⟩,⟨Z3817,(R (R Z7439 u16 16) u80 80),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4190 u20 20),Z7739,(R u1 Z101 1)⟩,⟨(R u91 Z979 91),(R (R Z5178 u14 14) u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1957,(R (R Z6176 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u124 (R u91 Z3029 91) 124),(R Z6823 u88 88),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z293,(R Z4520 u38 38),Z293,Z293⟩,⟨Z1209,(R (R Z5363 u20 20) u100 100),Z1209,Z1209⟩,⟨Z2235,(R (R Z6342 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3317,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z483 u42 42),Z4799,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u124 (R u91 Z1449 91) 124),(R Z5611 u100 100),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u113 Z2515 113),(R Z6488 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,Z7347,Z3595,Z3595⟩⟩,⟨⟨(R Z613 u80 80),Z4978,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1629 u16 16),Z6012,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2708 113),Z6644,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3875,(R (R Z7458 u16 16) u80 80),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4011 u100 100),(R (R Z7485 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z767,(R (R Z5064 u14 14) u38 38),Z767,Z767⟩,⟨(R Z1736 u42 42),Z6064,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2817 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z163,(R Z4262 u20 20),Z7774,Z163⟩,⟨(R u29 Z1050 29),(R Z5226 u38 38),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u39 Z2037 39),(R (R Z6236 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3090 124),Z6855,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z334,(R (R Z4603 u38 38) u48 48),Z334,Z334⟩,⟨Z1327,Z5430,Z1327,Z1327⟩,⟨(R u124 Z2284 124),Z6386,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3378,Z7153,Z3378,Z3378⟩⟩,⟨⟨Z510,(R Z4854 u48 48),Z510,Z510⟩,⟨(R u93 Z1491 93),(R (R Z5760 u38 38) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2553 113),Z6550,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3652,(R (R Z7402 u16 16) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z35,(R Z4088 u38 38),Z7618,Z35⟩,⟨(R Z904 u20 20),(R Z5091 u14 14),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1817 u103 103),Z6096,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6764 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z192 u100 100),Z4318,Z7814,(R Z192 u100 100)⟩,⟨Z1119,(R Z5276 u100 100),Z1119,Z1119⟩,⟨Z2170,Z6278,Z2170,Z2170⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6877,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z365,Z4737,Z365,Z365⟩,⟨Z1359,(R Z5480 u38 38),Z1359,Z1359⟩,⟨(R u109 Z2420 109),Z6424,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3467,(R (R Z7200 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u91 Z554 91),(R Z4910 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1527 93),Z5954,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2590 49),Z6582,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3773,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4154 u14 14) u38 38),Z7688,(R u65 Z67 65)⟩,⟨Z934,(R Z5142 u14 14),Z934,Z934⟩,⟨Z1834,Z6142,Z1834,Z1834⟩,⟨(R u124 Z2975 124),(R (R Z6788 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z277,(R Z4384 u100 100),Z277,Z277⟩,⟨Z1173,(R (R Z5322 u20 20) u48 48),Z1173,Z1173⟩,⟨(R (R Z2210 u41 41) u47 47),(R (R Z6318 u16 16) u80 80),(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨(R u62 Z3268 62),(R (R Z6943 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4775 u38 38),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R (R Z1437 u20 20) u27 27) u60 60),(R Z5553 u38 38),(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R (R Z1437 u20 20) u27 27) u60 60)⟩,⟨(R u49 Z2496 49),(R Z6460 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3542,(R (R Z7300 u16 16) u80 80),Z3542,Z3542⟩⟩,⟨⟨Z585,(R (R Z4945 u20 20) u42 42),Z585,Z585⟩,⟨(R u93 Z1582 93),Z5988,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6616,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3843,(R (R Z7444 u16 16) u80 80),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,Z7743,(R u65 Z115 65)⟩,⟨Z1018,(R Z5194 u20 20),Z1018,Z1018⟩,⟨Z1966,Z6184,Z1966,Z1966⟩,⟨(R u124 (R u91 Z3034 91) 124),Z6831,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z297,Z4532,Z297,Z297⟩,⟨Z1254,(R (R Z5368 u20 20) u48 48),Z1254,Z1254⟩,⟨Z2239,Z6350,Z2239,Z2239⟩,⟨Z3323,(R (R Z7074 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z491,(R Z4806 u42 42),Z491,Z491⟩,⟨(R u124 Z1454 124),(R (R Z5633 u42 42) u48 48),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2521 113),Z6498,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3616,Z7362,Z3616,Z3616⟩⟩,⟨⟨(R Z617 u80 80),Z5011,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6022,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2731,Z6654,Z2731,Z2731⟩,⟨Z3885,(R (R Z7462 u16 16) u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,Z7530,(R u65 Z22 65)⟩,⟨(R Z774 u80 80),(R (R Z5073 u14 14) u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1759 u100 100),Z6072,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2839 u103 103),Z6739,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4276 u20 20) u100 100),Z7781,(R Z167 u20 20)⟩,⟨(R u93 Z1082 93),Z5234,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u120 Z2072 120),(R Z6246 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3094 124),Z6859,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4651 u42 42),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1343,(R Z5438 u48 48),Z1343,Z1343⟩,⟨(R u109 Z2319 109),Z6396,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3397,Z7180,Z3397,Z3397⟩⟩,⟨⟨Z519,(R (R Z4863 u48 48) u100 100),Z519,Z519⟩,⟨(R u93 Z1495 93),(R (R Z5774 u48 48) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2557 113),Z6558,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,(R (R Z7408 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R Z7644 u88 88),(R u1 Z39 1)⟩,⟨Z908,(R Z5096 u14 14),Z908,Z908⟩,⟨Z1822,(R (R Z6110 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6773,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4330 u100 100),Z7823,(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),(R (R Z5293 u42 42) u48 48),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2178,(R (R Z6294 u16 16) u80 80),Z2178,Z2178⟩,⟨Z3211,(R (R Z6902 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z374 u16 16),(R Z4746 u48 48),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1395 91),(R Z5502 u48 48),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2466,Z6432,Z2466,Z2466⟩,⟨Z3493,Z7259,Z3493,Z3493⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4916 u14 14) u48 48),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1532 93),Z5962,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2604 113),Z6590,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3795,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4163 u14 14) u42 42),Z7699,(R u65 Z71 65)⟩,⟨(R Z959 u20 20),(R (R Z5151 u14 14) u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1838,Z6150,Z1838,Z1838⟩,⟨(R u124 Z2988 124),Z6801,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z285,Z4419,Z285,Z285⟩,⟨(R Z1195 u88 88),(R (R Z5330 u20 20) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2220,(R (R Z6326 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 Z3297 124),Z7015,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4784 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1441 91),(R Z5572 u48 48),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u113 Z2507 113),(R Z6468 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3550,(R (R Z7306 u16 16) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z595,(R Z4957 u38 38),Z595,Z595⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5996,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6624,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3854,(R (R Z7448 u16 16) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4226 u42 42),Z7747,(R u65 Z125 65)⟩,⟨Z1025,(R (R Z5203 u20 20) u48 48),Z1025,Z1025⟩,⟨(R Z1974 u110 110),Z6198,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u91 Z3044 91),Z6841,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z4554 u38 38) u100 100),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u93 Z1287 93),(R (R (R Z5377 u20 20) u48 48) u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2251,Z6358,Z2251,Z2251⟩,⟨Z3333,(R (R Z7078 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z497,(R Z4816 u100 100),Z497,Z497⟩,⟨(R u124 Z1459 124),(R (R Z5710 u42 42) u100 100),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2525 49),Z6508,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,Z7371,Z3620,Z3620⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5020 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6034,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u120 Z2763 120),Z6662,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3976,(R (R Z7467 u16 16) u80 80),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,Z7550,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5078 u14 14) u20 20) u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z6080,Z1763,Z1763⟩,⟨(R u120 Z2871 120),Z6747,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z178,(R (R Z4293 u20 20) u48 48),Z7790,Z178⟩,⟨Z1102,Z5246,Z1102,Z1102⟩,⟨(R u109 Z2115 109),Z6260,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3098 124),Z6863,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4673 u48 48),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1350,(R Z5459 u48 48),Z1350,Z1350⟩,⟨(R u109 Z2323 109),Z6408,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3427,(R (R Z7191 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z542,(R Z4875 u38 38),Z542,Z542⟩,⟨(R u93 Z1499 93),(R (R (R Z5797 u38 38) u42 42) u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2576 49),Z6566,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3721,(R (R Z7412 u16 16) u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4126 u14 14) u20 20),(R Z7652 u88 88),(R u1 Z43 1)⟩,⟨Z923,(R (R Z5106 u14 14) u38 38),Z923,Z923⟩,⟨Z1826,Z6118,Z1826,Z1826⟩,⟨(R u113 Z2921 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z247,(R Z4350 u48 48),Z7831,Z247⟩,⟨(R Z1147 u88 88),(R Z5306 u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2185 u110 110),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3235 u47 47) u61 61),(R (R Z6933 u16 16) u80 80),(R (R Z3235 u47 47) u61 61),(R (R Z3235 u47 47) u61 61)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4762 u14 14),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1407 91),Z5520,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R Z2482 u110 110),Z6440,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3500,Z7273,Z3500,Z3500⟩⟩,⟨⟨Z568,Z4931,Z568,Z568⟩,⟨(R u29 Z1555 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2614 113),Z6600,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3811,(R (R Z7435 u16 16) u80 80),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4172 u14 14) u48 48),Z7734,(R u1 Z91 1)⟩,⟨Z969,(R (R Z5159 u14 14) u38 38),Z969,Z969⟩,⟨(R Z1920 u103 103),Z6162,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z3021 u27 27) u60 60),Z6817,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨Z289,(R Z4452 u48 48),Z289,Z289⟩,⟨(R Z1199 u88 88),(R Z5339 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2230,(R (R Z6334 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7038 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4790 u20 20) u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1445 91),(R Z5601 u42 42),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u113 Z2511 113),(R Z6476 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3585,(R Z7336 u88 88),Z3585,Z3585⟩⟩,⟨⟨Z606,(R Z4969 u100 100),Z606,Z606⟩,⟨Z1606,Z6004,Z1606,Z1606⟩,⟨(R u120 Z2667 120),Z6632,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3866,(R (R Z7454 u16 16) u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4250,Z7754,(R u65 Z129 65)⟩,⟨Z1035,(R Z5212 u100 100),Z1035,Z1035⟩,⟨(R u39 Z1984 39),Z6208,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3082 124),Z6846,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4564 u42 42) u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1307,(R (R (R Z5398 u20 20) u42 42) u48 48),Z1307,Z1307⟩,⟨Z2269,Z6366,Z2269,Z2269⟩,⟨Z3351,(R Z7111 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z501,(R Z4821 u48 48),Z501,Z501⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5718 u38 38) u42 42),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2529 49),Z6534,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3637,Z7378,Z3637,Z3637⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5036 u42 42),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6046,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2776 120),Z6674,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨(R Z3986 u20 20),(R (R Z7473 u16 16) u80 80),(R Z3986 u20 20),(R Z3986 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R (R Z7481 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z5057 u14 14) u20 20),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1712,(R Z6056 u88 88),Z1712,Z1712⟩,⟨Z2805,Z6694,Z2805,Z2805⟩⟩,⟨⟨Z156,(R Z4258 u20 20),Z7771,Z156⟩,⟨(R Z1040 u88 88),Z5222,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6224,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 Z3087 124),Z6851,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z329,(R (R Z4594 u38 38) u42 42),Z329,Z329⟩,⟨Z1321,(R Z5422 u38 38),Z1321,Z1321⟩,⟨(R u124 Z2278 124),Z6380,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩,⟨⟨Z507,Z4837,Z507,Z507⟩,⟨(R u93 Z1488 93),Z5742,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2550 113),Z6544,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3647,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,Z7611,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5087 u14 14) u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6090,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 Z2880 120),Z6758,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z189 u100 100),Z4314,Z7803,(R Z189 u100 100)⟩,⟨Z1114,(R (R Z5268 u38 38) u100 100),Z1114,Z1114⟩,⟨Z2133,Z6270,Z2133,Z2133⟩,⟨(R u124 Z3104 124),Z6873,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z359,(R Z4707 u48 48),Z359,Z359⟩,⟨Z1356,(R (R Z5474 u38 38) u42 42),Z1356,Z1356⟩,⟨(R u109 Z2409 109),Z6418,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R (R Z7196 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R u91 Z548 91),(R Z4897 u48 48),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1505 29),(R (R Z5838 u42 42) u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2587 49),Z6576,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3763,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4146 u14 14),(R Z7667 u88 88),(R u65 Z64 65)⟩,⟨Z931,(R (R Z5122 u14 14) u48 48),Z931,Z931⟩,⟨Z1831,Z6136,Z1831,Z1831⟩,⟨(R u62 Z2953 62),(R (R Z6785 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z4378,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1167,(R (R Z5318 u20 20) u38 38),Z1167,Z1167⟩,⟨Z2198,(R (R Z6312 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3261,(R (R Z6938 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4771,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1412 91),(R (R Z5542 u38 38) u100 100),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u49 Z2490 49),(R Z6454 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,(R (R Z7297 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z579,(R Z4941 u20 20),Z579,Z579⟩,⟨(R u29 Z1569 29),(R Z5982 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2628,Z6610,Z2628,Z2628⟩,⟨Z3823,(R (R Z7441 u16 16) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4194,Z7740,(R u1 Z102 1)⟩,⟨(R u91 Z980 91),(R Z5182 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1960,Z6178,Z1960,Z1960⟩,⟨(R u124 Z3030 124),(R Z6828 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z294,(R Z4526 u42 42),Z294,Z294⟩,⟨Z1215,(R (R Z5364 u20 20) u38 38),Z1215,Z1215⟩,⟨Z2236,(R (R Z6344 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3318,(R (R Z7071 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z486,Z4800,Z486,Z486⟩,⟨Z1451,(R (R Z5612 u48 48) u100 100),Z1451,Z1451⟩,⟨(R u113 Z2516 113),(R Z6492 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,Z7353,Z3613,Z3613⟩⟩,⟨⟨(R Z614 u80 80),(R Z5003 u38 38),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1630 u16 16),Z6014,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2713 113),Z6648,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3880,(R (R Z7459 u16 16) u80 80),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4015 u38 38),(R (R Z7486 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),(R (R Z5066 u14 14) u42 42),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6066,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u120 Z2818 120),Z6730,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4270 u20 20),Z7775,(R Z164 u20 20)⟩,⟨(R u93 Z1070 93),(R Z5228 u42 42),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6238,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u124 Z3091 124),Z6856,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z340,(R (R Z4604 u38 38) u48 48),Z340,Z340⟩,⟨Z1328,(R Z5433 u100 100),Z1328,Z1328⟩,⟨(R u124 Z2287 124),Z6388,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3385,Z7157,Z3385,Z3385⟩⟩,⟨⟨Z511,(R (R Z4859 u38 38) u100 100),Z511,Z511⟩,⟨(R u93 Z1492 93),(R (R Z5768 u42 42) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2554 113),Z6552,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3656,(R (R Z7403 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4094 u42 42),(R Z7634 u88 88),(R u1 Z36 1)⟩,⟨(R Z905 u20 20),(R (R Z5092 u14 14) u100 100),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1819,Z6102,Z1819,Z1819⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6769,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z193 u100 100),Z4319,Z7816,(R Z193 u100 100)⟩,⟨Z1138,(R (R Z5278 u38 38) u42 42),Z1138,Z1138⟩,⟨Z2171,Z6280,Z2171,Z2171⟩,⟨(R u62 Z3169 62),Z6880,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z366,Z4740,Z366,Z366⟩,⟨(R u91 Z1388 91),(R (R Z5489 u42 42) u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2421 109),Z6426,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,Z7239,Z3488,Z3488⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4911 u14 14) u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1528 93),Z5956,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2591 49),Z6584,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3774,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4155 u14 14) u38 38),Z7689,(R u65 Z68 65)⟩,⟨Z936,(R (R Z5143 u14 14) u48 48),Z936,Z936⟩,⟨Z1835,Z6144,Z1835,Z1835⟩,⟨(R u124 Z2976 124),(R (R Z6790 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z281,(R Z4388 u38 38),Z281,Z281⟩,⟨Z1174,(R Z5326 u20 20),Z1174,Z1174⟩,⟨(R (R Z2211 u41 41) u47 47),(R (R Z6320 u16 16) u80 80),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R (R (R Z3289 u48 48) u56 56) u60 60),(R (R Z6944 u16 16) u80 80),(R (R (R Z3289 u48 48) u56 56) u60 60),(R (R (R Z3289 u48 48) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4777 u42 42),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R (R Z1438 u20 20) u27 27) u60 60),(R (R Z5554 u38 38) u48 48),(R (R (R Z1438 u20 20) u27 27) u60 60),(R (R (R Z1438 u20 20) u27 27) u60 60)⟩,⟨(R u49 Z2503 49),(R Z6462 u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3545,(R (R Z7301 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z590 u16 16),(R Z4946 u20 20),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1583 93),Z5990,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6618,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3847,(R (R Z7445 u16 16) u80 80),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4212,Z7744,(R u65 Z116 65)⟩,⟨Z1019,(R Z5197 u20 20),Z1019,Z1019⟩,⟨Z1969,Z6192,Z1969,Z1969⟩,⟨(R u124 (R u91 Z3035 91) 124),Z6833,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z298,(R Z4534 u48 48),Z298,Z298⟩,⟨(R u29 Z1260 29),(R (R (R Z5373 u20 20) u38 38) u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2240,Z6352,Z2240,Z2240⟩,⟨Z3324,(R (R Z7075 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z492,Z4807,Z492,Z492⟩,⟨(R u124 Z1455 124),(R Z5638 u48 48),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2522,Z6500,Z2522,Z2522⟩,⟨Z3617,Z7363,Z3617,Z3617⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5012 u38 38) u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1654 u88 88),Z6024,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2734,Z6656,Z2734,Z2734⟩,⟨Z3886,(R (R Z7463 u16 16) u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,Z7532,(R u65 Z23 65)⟩,⟨Z776,(R (R Z5074 u14 14) u20 20),Z776,Z776⟩,⟨(R Z1760 u100 100),Z6074,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 Z2867 120),Z6740,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z172,(R (R Z4278 u20 20) u38 38),Z7782,Z172⟩,⟨(R u93 Z1083 93),(R Z5237 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u120 Z2076 120),Z6254,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3095 124),Z6860,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4655 u42 42) u48 48),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1344,Z5442,Z1344,Z1344⟩,⟨(R u109 Z2320 109),Z6398,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,(R (R Z7188 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4869 u38 38) u42 42),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1496 93),(R Z5778 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2558 113),Z6560,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3694,(R (R Z7409 u16 16) u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4120,(R Z7645 u88 88),(R u1 Z40 1)⟩,⟨Z920,(R (R Z5097 u14 14) u48 48),Z920,Z920⟩,⟨Z1823,(R (R Z6112 u16 16) u80 80),Z1823,Z1823⟩,⟨Z2893,Z6774,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z232 65),(R Z4334 u38 38),Z7824,(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),(R Z5297 u42 42),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2182,(R (R Z6296 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3216,(R (R Z6917 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R Z375 u16 16),(R Z4753 u14 14),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1396 91),Z5510,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2467,Z6434,Z2467,Z2467⟩,⟨Z3495,Z7265,Z3495,Z3495⟩⟩,⟨⟨Z560,(R Z4920 u14 14),Z560,Z560⟩,⟨(R u93 Z1534 93),Z5964,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2605 113),Z6592,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3797,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z88,(R Z4167 u14 14),Z7706,Z88⟩,⟨(R (R Z960 u20 20) u27 27),(R (R (R Z5152 u14 14) u48 48) u100 100),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1840,Z6152,Z1840,Z1840⟩,⟨(R Z2997 u126 126),Z6805,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z286,Z4426,Z286,Z286⟩,⟨(R Z1196 u88 88),(R (R Z5331 u20 20) u38 38),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2223,(R (R Z6328 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u120 Z3298 120),Z7017,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4785 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1442 91),Z5576,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u113 Z2508 113),(R Z6470 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,Z7311,Z3564,Z3564⟩⟩,⟨⟨Z599,Z4960,Z599,Z599⟩,⟨(R u93 Z1593 93),Z5998,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 Z2661 120),Z6626,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3855,(R (R Z7451 u16 16) u80 80),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4227 u42 42),Z7748,(R u65 Z126 65)⟩,⟨Z1029,Z5208,Z1029,Z1029⟩,⟨(R Z1975 u110 110),Z6200,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 Z3079 124),Z6842,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z4555 u38 38) u100 100),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5381 u20 20) u100 100),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),Z6360,(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,⟨Z3335,(R (R Z7079 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z498,(R Z4817 u38 38),Z498,Z498⟩,⟨(R u29 Z1468 29),(R Z5711 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2526 49),Z6516,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,Z7372,Z3632,Z3632⟩⟩,⟨⟨Z714,(R Z5023 u38 38),Z714,Z714⟩,⟨(R (R Z1658 u80 80) u88 88),Z6038,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u120 Z2764 120),Z6664,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨(R Z3978 u14 14),(R (R Z7468 u16 16) u80 80),(R Z3978 u14 14),(R Z3978 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4050 u14 14),Z7551,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5079 u14 14) u20 20) u38 38),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨(R u120 Z2872 120),(R (R Z6749 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z179,(R (R Z4294 u20 20) u48 48),Z7793,Z179⟩,⟨Z1105,(R Z5259 u38 38),Z1105,Z1105⟩,⟨(R u109 Z2116 109),Z6262,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3100 124),Z6864,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z353,(R Z4675 u48 48),Z353,Z353⟩,⟨Z1352,Z5463,Z1352,Z1352⟩,⟨(R u109 Z2324 109),Z6410,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3430,(R (R Z7192 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z543,(R (R Z4884 u42 42) u48 48),Z543,Z543⟩,⟨Z1500,(R (R Z5801 u38 38) u42 42),Z1500,Z1500⟩,⟨(R u49 Z2577 49),Z6568,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3724,(R (R Z7414 u16 16) u80 80),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4130 u14 14),(R Z7653 u88 88),(R u1 Z44 1)⟩,⟨Z924,(R Z5109 u14 14),Z924,Z924⟩,⟨Z1827,Z6120,Z1827,Z1827⟩,⟨(R u113 Z2927 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z250,(R Z4351 u48 48),Z7834,Z250⟩,⟨Z1148,(R Z5313 u20 20),Z1148,Z1148⟩,⟨(R Z2187 u110 110),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z380,(R (R Z4763 u14 14) u48 48),Z380,Z380⟩,⟨(R u91 Z1408 91),(R Z5533 u38 38),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6442,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3501,Z7277,Z3501,Z3501⟩⟩,⟨⟨Z569,(R Z4932 u48 48),Z569,Z569⟩,⟨(R u29 Z1556 29),Z5974,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2615 113),Z6602,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3813,(R (R Z7436 u16 16) u80 80),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4186 u14 14),Z7735,(R u1 Z92 1)⟩,⟨(R u91 Z970 91),(R (R (R Z5160 u14 14) u38 38) u48 48),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1951,Z6168,Z1951,Z1951⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z6819 u88 88),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z290,Z4466,Z290,Z290⟩,⟨Z1200,(R (R Z5342 u20 20) u100 100),Z1200,Z1200⟩,⟨Z2231,(R (R Z6336 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7067,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z455,(R (R Z4792 u20 20) u42 42),Z455,Z455⟩,⟨(R u124 (R u91 Z1446 91) 124),(R Z5603 u48 48),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u113 Z2512 113),(R Z6478 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,Z7344,Z3589,Z3589⟩⟩,⟨⟨Z607,(R Z4970 u38 38),Z607,Z607⟩,⟨Z1624,Z6006,Z1624,Z1624⟩,⟨(R u124 Z2669 124),Z6636,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3868,(R (R Z7455 u16 16) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4251,Z7758,(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),(R Z5215 u42 42),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1987 39),Z6210,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3083 124),Z6847,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z317,(R (R Z4571 u48 48) u100 100),Z317,Z317⟩,⟨Z1309,(R (R Z5403 u20 20) u48 48),Z1309,Z1309⟩,⟨(R u124 Z2271 124),Z6368,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩,⟨⟨Z502,Z4827,Z502,Z502⟩,⟨(R u93 Z1484 93),(R Z5719 u38 38),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2530 49),Z6536,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,Z7382,Z3639,Z3639⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5037 u42 42) u48 48),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6048,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2785 u126 126),Z6676,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3990,(R (R Z7474 u16 16) u80 80),Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4008,(R (R Z7482 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5058 u14 14),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6058,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u39 Z2807 39),Z6696,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z159,(R Z4259 u20 20),Z7772,Z159⟩,⟨(R Z1041 u88 88),Z5224,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),Z6228,(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,⟨(R u124 Z3088 124),Z6853,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z331,(R (R Z4595 u38 38) u42 42),Z331,Z331⟩,⟨Z1322,Z5425,Z1322,Z1322⟩,⟨(R u124 Z2280 124),Z6382,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3373,Z7151,Z3373,Z3373⟩⟩,⟨⟨Z508,(R Z4850 u38 38),Z508,Z508⟩,⟨(R u93 Z1489 93),(R Z5746 u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3649,(R (R Z7400 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,Z7613,(R u65 Z32 65)⟩,⟨Z883,(R Z5088 u14 14),Z883,Z883⟩,⟨(R (R Z1814 u100 100) u103 103),Z6092,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2883 120),Z6759,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z190 u100 100),Z4315,Z7806,(R Z190 u100 100)⟩,⟨Z1116,(R Z5271 u100 100),Z1116,Z1116⟩,⟨Z2164,Z6272,Z2164,Z2164⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6874,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z360,(R Z4708 u48 48),Z360,Z360⟩,⟨Z1357,(R Z5475 u38 38),Z1357,Z1357⟩,⟨(R u109 Z2411 109),Z6420,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3464,(R (R Z7197 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4905 u14 14) u20 20),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5846 u42 42) u48 48),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2588 49),Z6578,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3765,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4148 u14 14),(R Z7671 u88 88),(R u65 Z65 65)⟩,⟨Z932,(R (R Z5138 u14 14) u100 100),Z932,Z932⟩,⟨Z1832,Z6138,Z1832,Z1832⟩,⟨(R u62 Z2964 62),(R (R Z6786 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z275,Z4380,Z275,Z275⟩,⟨Z1169,(R (R Z5320 u20 20) u42 42),Z1169,Z1169⟩,⟨Z2199,(R (R Z6314 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3263,(R (R Z6939 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z401 u80 80),Z4773,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1413,(R Z5545 u100 100),Z1413,Z1413⟩,⟨(R u49 Z2494 49),(R Z6456 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3536,(R (R Z7298 u16 16) u80 80),Z3536,Z3536⟩⟩,⟨⟨Z580,(R (R Z4942 u20 20) u100 100),Z580,Z580⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5984 u88 88),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6612,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3830,(R (R Z7442 u16 16) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4198,Z7741,(R u1 Z103 1)⟩,⟨Z985,(R (R Z5186 u14 14) u48 48),Z985,Z985⟩,⟨Z1962,Z6180,Z1962,Z1962⟩,⟨(R u124 Z3031 124),Z6829,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z295,(R Z4527 u42 42),Z295,Z295⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5366 u20 20) u42 42),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2237,(R (R Z6346 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3319,(R (R Z7072 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z488,(R Z4803 u100 100),Z488,Z488⟩,⟨(R u124 Z1452 124),(R Z5616 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2517 113),Z6494,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,Z7354,Z3614,Z3614⟩⟩,⟨⟨Z615,Z5006,Z615,Z615⟩,⟨(R Z1631 u16 16),Z6016,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2719 113),Z6650,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3881,(R (R Z7460 u16 16) u80 80),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4016 u38 38),(R (R Z7487 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),(R Z5067 u14 14),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,Z6068,Z1755,Z1755⟩,⟨(R u120 Z2820 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4272 u20 20),Z7776,(R Z165 u20 20)⟩,⟨(R u93 Z1076 93),Z5229,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u120 Z2070 120),Z6240,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3092 124),Z6857,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z343,(R Z4619 u38 38),Z343,Z343⟩,⟨Z1333,(R Z5436 u42 42),Z1333,Z1333⟩,⟨(R Z2290 u100 100),Z6390,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3392,Z7158,Z3392,Z3392⟩⟩,⟨⟨Z512,(R (R Z4861 u42 42) u100 100),Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R (R Z5769 u42 42) u48 48) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),Z6554,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3680,(R (R Z7405 u16 16) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4095 u42 42),(R Z7637 u88 88),(R u1 Z37 1)⟩,⟨(R Z906 u20 20),(R (R Z5093 u14 14) u38 38),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1820,Z6106,Z1820,Z1820⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6770,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4326,Z7818,(R u1 Z195 1)⟩,⟨Z1140,(R Z5279 u38 38),Z1140,Z1140⟩,⟨Z2176,Z6284,Z2176,Z2176⟩,⟨(R u62 (R u46 Z3170 46) 62),Z6882,(R u62 (R u46 Z3170 46) 62),(R u62 (R u46 Z3170 46) 62)⟩⟩,⟨⟨Z369,(R Z4741 u100 100),Z369,Z369⟩,⟨(R u91 Z1391 91),(R Z5494 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2424 109),Z6428,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3489,Z7240,Z3489,Z3489⟩⟩,⟨⟨Z556,(R (R Z4912 u14 14) u38 38),Z556,Z556⟩,⟨(R u93 Z1529 93),Z5958,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2602 113),Z6586,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3793,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4156 u14 14) u38 38),Z7691,(R u65 Z69 65)⟩,⟨(R (R Z957 u20 20) u27 27),(R (R (R Z5148 u14 14) u38 38) u100 100),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1836,Z6146,Z1836,Z1836⟩,⟨(R u124 Z2986 124),(R (R Z6791 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z282,(R Z4403 u48 48),Z282,Z282⟩,⟨Z1187,(R Z5327 u20 20),Z1187,Z1187⟩,⟨Z2217,(R (R Z6322 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6951,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4778,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5567 u42 42) u48 48),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u49 Z2505 49),(R Z6464 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3546,(R (R Z7302 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4947 u20 20) u48 48),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5992,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6620,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3850,(R (R Z7446 u16 16) u80 80),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4216 u100 100),Z7745,(R u65 Z117 65)⟩,⟨Z1023,(R (R Z5198 u20 20) u100 100),Z1023,Z1023⟩,⟨(R Z1971 u110 110),Z6194,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u91 Z3038 91),Z6839,(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨Z299,(R Z4535 u48 48),Z299,Z299⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R (R Z5375 u20 20) u42 42) u100 100),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2241,(R Z6354 u88 88),Z2241,Z2241⟩,⟨Z3325,(R (R Z7076 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z495,(R Z4808 u48 48),Z495,Z495⟩,⟨(R u124 Z1457 124),(R Z5646 u48 48),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2523 49),Z6502,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,Z7364,Z3618,Z3618⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5015 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1655 u80 80),Z6028,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 Z2752 62),Z6658,(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3887,(R (R Z7464 u16 16) u80 80),Z3887,Z3887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4031 u48 48),Z7537,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5075 u14 14) u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1761 u100 100),Z6076,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 Z2868 120),Z6741,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z173,(R Z4290 u20 20),Z7785,Z173⟩,⟨Z1095,(R Z5238 u38 38),Z1095,Z1095⟩,⟨(R (R Z2078 u100 100) u103 103),Z6256,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 Z3096 124),Z6861,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4656 u42 42) u48 48),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1347,(R Z5455 u38 38),Z1347,Z1347⟩,⟨(R u109 Z2321 109),(R Z6402 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R (R Z7189 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z539,(R Z4870 u38 38),Z539,Z539⟩,⟨(R u93 Z1497 93),(R (R Z5782 u48 48) u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2574,Z6562,Z2574,Z2574⟩,⟨Z3716,(R (R Z7410 u16 16) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4122 u14 14),(R Z7646 u88 88),(R u1 Z41 1)⟩,⟨Z921,(R Z5101 u14 14),Z921,Z921⟩,⟨Z1824,Z6114,Z1824,Z1824⟩,⟨(R u49 Z2895 49),Z6778,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4336 u38 38),Z7826,(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),(R Z5298 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2183 u110 110),(R (R Z6298 u16 16) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3233 u61 61),Z6925,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4758 u14 14) u100 100),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1400 91),(R Z5511 u100 100),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2469,Z6436,Z2469,Z2469⟩,⟨Z3496,Z7266,Z3496,Z3496⟩⟩,⟨⟨Z565,(R Z4927 u100 100),Z565,Z565⟩,⟨(R Z1552 u126 126),Z5966,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2612 113),Z6596,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3799,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4170 u14 14) u48 48),Z7711,(R u1 Z89 1)⟩,⟨(R u91 Z967 91),(R (R Z5156 u14 14) u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u109 Z1905 109),Z6154,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2999,Z6813,Z2999,Z2999⟩⟩,⟨⟨Z287,(R Z4442 u42 42),Z287,Z287⟩,⟨(R Z1197 u88 88),(R Z5334 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2224,(R (R Z6330 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u120 Z3299 120),Z7021,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4788 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z5580 u48 48),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u113 Z2509 113),(R Z6472 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3581,Z7313,Z3581,Z3581⟩⟩,⟨⟨Z600,(R Z4961 u48 48),Z600,Z600⟩,⟨(R u93 Z1594 93),Z6000,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2663 124),Z6628,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3857,(R (R Z7452 u16 16) u80 80),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4231,Z7749,(R u65 Z127 65)⟩,⟨Z1030,Z5209,Z1030,Z1030⟩,⟨(R Z1976 u110 110),Z6202,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u124 Z3080 124),Z6843,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z308,(R (R Z4556 u38 38) u100 100),Z308,Z308⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5384 u20 20) u38 38),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6362,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3337,(R (R Z7080 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z499,(R Z4819 u42 42),Z499,Z499⟩,⟨(R u29 Z1469 29),(R (R Z5712 u48 48) u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2527 49),Z6524,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,Z7376,Z3633,Z3633⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z5024 u38 38) u48 48),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1659,(R (R Z6042 u16 16) u80 80),Z1659,Z1659⟩,⟨(R u120 Z2772 120),Z6666,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3982,(R (R Z7469 u16 16) u80 80),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4051 u14 14),Z7552,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5081 u14 14) u20 20) u42 42),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1770 39),Z6084,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u120 Z2874 120),Z6754,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z181,(R (R Z4295 u20 20) u48 48),Z7797,Z181⟩,⟨Z1107,(R Z5261 u42 42),Z1107,Z1107⟩,⟨(R u109 Z2121 109),Z6264,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3101 124),Z6868,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z354,Z4691,Z354,Z354⟩,⟨Z1353,(R (R Z5464 u38 38) u100 100),Z1353,Z1353⟩,⟨(R u109 Z2325 109),Z6412,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,(R (R Z7193 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u91 Z544 91),(R Z4888 u42 42),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1501 29),(R (R Z5802 u38 38) u48 48),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),Z6570,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3726,(R (R Z7420 u16 16) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4134 u14 14),(R Z7654 u88 88),(R u1 Z45 1)⟩,⟨Z926,(R (R Z5110 u14 14) u48 48),Z926,Z926⟩,⟨Z1828,(R Z6122 u88 88),Z1828,Z1828⟩,⟨(R u113 Z2933 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z259,(R Z4352 u48 48),Z259,Z259⟩,⟨Z1154,(R Z5314 u20 20),Z1154,Z1154⟩,⟨(R Z2188 u110 110),(R (R Z6306 u16 16) u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3258,(R (R Z6935 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z383,(R Z4768 u20 20),Z383,Z383⟩,⟨(R u91 Z1409 91),Z5536,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6444,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩,⟨⟨Z573,Z4936,Z573,Z573⟩,⟨(R u29 Z1557 29),Z5976,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2616 113),Z6604,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3814,(R (R Z7437 u16 16) u80 80),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4187 u14 14),Z7736,(R u1 Z99 1)⟩,⟨(R u91 Z971 91),(R (R Z5172 u14 14) u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1954,Z6172,Z1954,Z1954⟩,⟨(R u124 Z3026 124),(R Z6820 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z291,(R Z4516 u100 100),Z291,Z291⟩,⟨Z1203,(R (R Z5345 u20 20) u42 42),Z1203,Z1203⟩,⟨Z2232,(R (R Z6338 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u124 Z3309 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z459,(R Z4793 u20 20),Z459,Z459⟩,⟨(R u91 Z1447 91),Z5607,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u113 Z2513 113),(R Z6480 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7345,Z3591,Z3591⟩⟩,⟨⟨Z611,Z4973,Z611,Z611⟩,⟨(R Z1627 u16 16),Z6008,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6638,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨Z3873,(R (R Z7456 u16 16) u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z139,Z4252,Z7762,Z139⟩,⟨(R Z1037 u88 88),Z5216,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 Z1996 39),Z6212,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3084 124),Z6848,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4572 u48 48) u100 100),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1310,(R (R Z5411 u20 20) u48 48),Z1310,Z1310⟩,⟨Z2272,Z6374,Z2272,Z2272⟩,⟨Z3353,Z7130,Z3353,Z3353⟩⟩,⟨⟨Z503,(R Z4828 u100 100),Z503,Z503⟩,⟨(R u93 Z1485 93),(R (R Z5720 u38 38) u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2531 49),Z6538,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,Z7383,Z3641,Z3641⟩⟩,⟨⟨Z724,(R Z5042 u48 48),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6050,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2787,Z6678,Z2787,Z2787⟩,⟨Z3991,(R (R Z7475 u16 16) u80 80),Z3991,Z3991⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u100 100),(R (R Z7484 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R (R Z750 u13 13) u47 47),(R (R Z5063 u14 14) u100 100),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R Z1735 u38 38),Z6062,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2815 120),Z6700,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4260 u20 20),Z7773,(R Z162 u20 20)⟩,⟨(R u29 Z1044 29),(R Z5225 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2030,(R (R Z6234 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u124 Z3089 124),Z6854,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z332,(R Z4599 u38 38),Z332,Z332⟩,⟨Z1323,(R Z5426 u48 48),Z1323,Z1323⟩,⟨Z2281,Z6384,Z2281,Z2281⟩,⟨Z3375,Z7152,Z3375,Z3375⟩⟩,⟨⟨Z509,Z4853,Z509,Z509⟩,⟨(R u93 Z1490 93),(R (R (R Z5754 u38 38) u42 42) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2552 113),Z6548,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3651,(R (R Z7401 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4087 u38 38),Z7617,(R u65 Z34 65)⟩,⟨Z901,(R Z5089 u14 14),Z901,Z901⟩,⟨(R Z1815 u100 100),Z6094,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2887 120),Z6763,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z191 u100 100),Z4316,Z7807,(R Z191 u100 100)⟩,⟨Z1117,(R (R Z5272 u48 48) u100 100),Z1117,Z1117⟩,⟨Z2166,Z6276,Z2166,Z2166⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6875,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z363,(R Z4735 u20 20),Z363,Z363⟩,⟨Z1358,(R (R Z5476 u38 38) u48 48),Z1358,Z1358⟩,⟨(R u109 Z2412 109),Z6422,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,(R (R Z7199 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z551,(R Z4906 u14 14),Z551,Z551⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5856 u48 48),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2589 49),Z6580,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3767,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4152 u14 14) u100 100),(R Z7672 u88 88),(R u65 Z66 65)⟩,⟨Z933,(R (R Z5141 u14 14) u42 42),Z933,Z933⟩,⟨Z1833,Z6140,Z1833,Z1833⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z6787 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z276,(R Z4382 u100 100),Z276,Z276⟩,⟨Z1172,(R Z5321 u20 20),Z1172,Z1172⟩,⟨Z2209,(R (R Z6316 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3264,(R (R Z6940 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R Z402 u88 88),(R Z4774 u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1425,(R (R Z5546 u48 48) u100 100),Z1425,Z1425⟩,⟨(R u49 Z2495 49),(R Z6458 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3540,(R (R Z7299 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z581,(R (R Z4943 u20 20) u38 38),Z581,Z581⟩,⟨(R u93 Z1581 93),Z5986,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6614,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3842,(R (R Z7443 u16 16) u80 80),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4202,Z7742,(R u1 Z104 1)⟩,⟨Z1017,(R Z5193 u20 20),Z1017,Z1017⟩,⟨Z1963,Z6182,Z1963,Z1963⟩,⟨(R u124 (R u91 Z3032 91) 124),Z6830,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z296,(R Z4528 u42 42),Z296,Z296⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5367 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2238,(R (R Z6348 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3320,(R (R Z7073 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z489,(R Z4804 u38 38),Z489,Z489⟩,⟨Z1453,(R (R Z5620 u38 38) u48 48),Z1453,Z1453⟩,⟨(R u113 Z2519 113),Z6496,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,Z7356,Z3615,Z3615⟩⟩,⟨⟨(R Z616 u80 80),(R Z5007 u48 48),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1632 u16 16),Z6020,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2720 113),Z6652,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3884,(R (R Z7461 u16 16) u80 80),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4022 u42 42),(R (R Z7488 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),(R (R Z5068 u14 14) u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,Z6070,Z1756,Z1756⟩,⟨(R u120 Z2822 120),Z6738,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4274 u20 20) u100 100),Z7777,(R Z166 u20 20)⟩,⟨(R u93 Z1077 93),(R Z5230 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2071,Z6242,Z2071,Z2071⟩,⟨(R u124 Z3093 124),Z6858,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z347,(R Z4620 u38 38),Z347,Z347⟩,⟨Z1341,Z5437,Z1341,Z1341⟩,⟨(R u109 Z2318 109),Z6392,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R (R Z7173 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z513,(R Z4862 u100 100),Z513,Z513⟩,⟨(R u93 Z1494 93),(R (R Z5773 u42 42) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),Z6556,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3684,(R (R Z7406 u16 16) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4103 u48 48),(R Z7643 u88 88),(R u1 Z38 1)⟩,⟨(R Z907 u20 20),(R (R Z5095 u14 14) u42 42),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1821,Z6108,Z1821,Z1821⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6771,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4328,Z7822,(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R (R Z5280 u38 38) u48 48),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2177,Z6292,Z2177,Z2177⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z6886 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z372,(R Z4742 u38 38),Z372,Z372⟩,⟨(R u91 Z1394 91),Z5498,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R Z2433 u103 103),Z6430,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3491,Z7257,Z3491,Z3491⟩⟩,⟨⟨(R u91 Z557 91),(R Z4915 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1531 93),Z5960,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),Z6588,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3794,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4162 u14 14) u42 42),Z7697,(R u65 Z70 65)⟩,⟨(R (R Z958 u20 20) u27 27),(R (R (R Z5150 u14 14) u42 42) u100 100),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1837,Z6148,Z1837,Z1837⟩,⟨(R u124 Z2987 124),(R (R Z6792 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z284,Z4417,Z284,Z284⟩,⟨Z1193,(R Z5329 u20 20),Z1193,Z1193⟩,⟨Z2219,(R (R Z6324 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3296 124),Z7008,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z406,(R Z4779 u48 48),Z406,Z406⟩,⟨(R u91 Z1440 91),(R Z5571 u42 42),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u113 Z2506 113),(R Z6466 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,(R (R Z7305 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z593,(R Z4951 u20 20),Z593,Z593⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5994,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6622,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3852,(R (R Z7447 u16 16) u80 80),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4219 u38 38),Z7746,(R u65 Z118 65)⟩,⟨Z1024,(R (R Z5201 u20 20) u42 42),Z1024,Z1024⟩,⟨(R Z1972 u110 110),Z6196,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u91 Z3041 91),Z6840,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z300,(R Z4536 u48 48),Z300,Z300⟩,⟨(R u93 Z1286 93),(R (R Z5376 u20 20) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,(R Z6356 u88 88),Z2242,Z2242⟩,⟨Z3328,(R (R Z7077 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z496,Z4813,Z496,Z496⟩,⟨(R u124 Z1458 124),(R (R Z5708 u38 38) u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2524 49),Z6504,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,Z7370,Z3619,Z3619⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5016 u48 48) u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6030,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6660,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,⟨Z3974,(R (R Z7466 u16 16) u80 80),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u48 48),Z7538,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5077 u14 14) u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u100 100),Z6078,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2869 120),Z6742,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z175,(R Z4292 u20 20),Z7786,Z175⟩,⟨Z1101,(R Z5242 u48 48),Z1101,Z1101⟩,⟨(R u109 Z2110 109),Z6258,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3097 124),Z6862,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4671 u42 42),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1348,Z5458,Z1348,Z1348⟩,⟨(R u109 Z2322 109),(R Z6404 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4871 u38 38) u48 48),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1498 93),(R (R Z5796 u38 38) u42 42),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2575,Z6564,Z2575,Z2575⟩,⟨Z3719,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4123 u14 14),(R Z7651 u88 88),(R u1 Z42 1)⟩,⟨Z922,(R (R Z5105 u14 14) u100 100),Z922,Z922⟩,⟨Z1825,Z6116,Z1825,Z1825⟩,⟨(R u49 Z2908 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z244,Z4346,Z7829,Z244⟩,⟨Z1146,Z5302,Z1146,Z1146⟩,⟨(R Z2184 u110 110),(R (R Z6300 u16 16) u80 80),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3234 u47 47) u61 61),(R (R Z6932 u16 16) u80 80),(R (R Z3234 u47 47) u61 61),(R (R Z3234 u47 47) u61 61)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4759 u14 14) u38 38),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1406 91),(R Z5516 u48 48),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2478,Z6438,Z2478,Z2478⟩,⟨Z3498,Z7267,Z3498,Z3498⟩⟩,⟨⟨Z567,(R Z4928 u38 38),Z567,Z567⟩,⟨Z1553,(R (R Z5970 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2613 113),Z6598,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3800,(R (R Z7434 u16 16) u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4171 u14 14) u48 48),Z7733,(R u1 Z90 1)⟩,⟨Z968,(R (R (R Z5158 u14 14) u38 38) u42 42),Z968,Z968⟩,⟨(R u109 Z1906 109),Z6156,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z3020 u60 60),Z6815,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z288,(R Z4451 u48 48),Z288,Z288⟩,⟨(R Z1198 u88 88),(R (R Z5335 u20 20) u48 48),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2229,(R (R Z6332 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3300,Z7022,Z3300,Z3300⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4789 u20 20) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1444 91),(R Z5599 u38 38),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u113 Z2510 113),(R Z6474 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3582,Z7318,Z3582,Z3582⟩⟩,⟨⟨Z605,Z4965,Z605,Z605⟩,⟨(R u93 Z1595 93),Z6002,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6630,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3861,(R (R Z7453 u16 16) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4235 u48 48),Z7753,(R u65 Z128 65)⟩,⟨Z1031,Z5211,Z1031,Z1031⟩,⟨(R u39 Z1983 39),Z6204,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3081 124),Z6845,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4562 u42 42) u100 100),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1299 93),(R (R (R Z5385 u20 20) u38 38) u48 48),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),Z6364,(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,⟨Z3339,(R (R Z7081 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z500,Z4820,Z500,Z500⟩,⟨(R u29 Z1477 29),(R Z5716 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2528 49),Z6528,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,Z7377,Z3635,Z3635⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z5028 u38 38),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6044 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2773 120),Z6672,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3983,(R (R Z7472 u16 16) u80 80),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,Z7604,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5082 u14 14) u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z6086,Z1789,Z1789⟩,⟨(R u120 Z2877 120),Z6755,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z184,(R (R Z4296 u20 20) u48 48),Z7798,Z184⟩,⟨Z1108,Z5262,Z1108,Z1108⟩,⟨(R u109 Z2122 109),Z6266,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3102 124),Z6869,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z356,Z4692,Z356,Z356⟩,⟨Z1354,(R (R Z5468 u48 48) u100 100),Z1354,Z1354⟩,⟨(R u109 Z2326 109),Z6414,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R (R Z7194 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z545,(R Z4889 u48 48),Z545,Z545⟩,⟨(R u29 Z1502 29),(R Z5806 u38 38),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),Z6572,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3729,(R (R Z7421 u16 16) u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4136 u14 14),(R Z7659 u88 88),(R u65 Z62 65)⟩,⟨Z927,(R (R Z5117 u14 14) u100 100),Z927,Z927⟩,⟨Z1829,Z6130,Z1829,Z1829⟩,⟨Z2942,(R (R Z6783 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z268 u14 14),Z4366,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1155,(R Z5316 u20 20),Z1155,Z1155⟩,⟨Z2189,(R (R Z6308 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3259,(R (R Z6936 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z386,Z4769,Z386,Z386⟩,⟨(R u91 Z1410 91),(R Z5537 u48 48),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6448,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3505,Z7291,Z3505,Z3505⟩⟩,⟨⟨Z574,(R Z4937 u20 20),Z574,Z574⟩,⟨(R u29 Z1567 29),Z5978,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2617 113),Z6606,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3816,(R (R Z7438 u16 16) u80 80),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4188 u14 14),Z7738,(R u1 Z100 1)⟩,⟨Z972,(R (R (R Z5173 u14 14) u42 42) u48 48),Z972,Z972⟩,⟨Z1956,(R (R Z6174 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u124 Z3028 124),(R Z6821 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z292,(R Z4519 u38 38),Z292,Z292⟩,⟨Z1204,(R (R Z5347 u20 20) u48 48),Z1204,Z1204⟩,⟨Z2233,(R (R Z6340 u16 16) u80 80),Z2233,Z2233⟩,⟨(R u120 Z3310 120),(R (R Z7069 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z462,(R (R Z4794 u20 20) u48 48),Z462,Z462⟩,⟨(R u124 (R u91 Z1448 91) 124),(R (R Z5610 u42 42) u100 100),(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R u113 Z2514 113),(R Z6484 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3594,Z7346,Z3594,Z3594⟩⟩,⟨⟨(R Z612 u80 80),(R Z4974 u48 48),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1628,Z6010,Z1628,Z1628⟩,⟨(R u49 Z2682 49),Z6640,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3874,(R (R Z7457 u16 16) u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z141,(R Z4254 u20 20),Z7769,Z141⟩,⟨(R Z1038 u88 88),(R Z5217 u48 48),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),Z6218,(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,⟨(R u124 Z3085 124),Z6849,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z321,(R Z4587 u100 100),Z321,Z321⟩,⟨Z1315,Z5418,Z1315,Z1315⟩,⟨(R u124 Z2274 124),Z6376,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3355,Z7131,Z3355,Z3355⟩⟩,⟨⟨Z504,(R Z4829 u38 38),Z504,Z504⟩,⟨(R u93 Z1486 93),(R (R Z5733 u42 42) u48 48),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2532 49),Z6540,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3642,Z7394,Z3642,Z3642⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5046,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u39 Z2801 39),Z6680,(R u39 Z2801 39),(R u39 Z2801 39)⟩,⟨Z3994,(R (R Z7477 u16 16) u80 80),Z3994,Z3994⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35442 ok35442)
