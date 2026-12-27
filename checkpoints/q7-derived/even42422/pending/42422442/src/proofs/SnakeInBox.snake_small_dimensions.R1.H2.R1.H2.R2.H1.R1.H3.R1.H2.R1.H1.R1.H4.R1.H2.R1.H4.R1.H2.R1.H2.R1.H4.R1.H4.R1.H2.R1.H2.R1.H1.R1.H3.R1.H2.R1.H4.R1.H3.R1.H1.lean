import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s35959 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506491) (lf 9002677715489687502856) (lf 286725)) (node (lf 1400995) (lf 1597536) (lf 1044943973791891526) (lf 1400995)) (node (lf 4362592287) (lf 8855220876281263800364) (lf 4362592287) (lf 4362592287)) (node (lf 15906726059) (lf 1130533257969762312) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205138888510980100) (lf 3309929) (lf 8560226075896518934540) (lf 9740205138888510980100)) (node (lf 59926672416781) (lf 783705504295010320) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 1135002771931070510) (lf 15772262603) (lf 15772262603)) (node (lf 70926084186161) (lf 792718756500865044) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9346855575561) (lf 819744752848519196) (lf 8707655918795945803798) (lf 9346855575561)) (node (lf 4362477585) (lf 774704903586414620) (lf 4362477585) (lf 4362477585)) (node (lf 12618104422856248672326) (lf 112162400469046) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577798329) (lf 1130517866820010022) (lf 16577798329) (lf 16577798329))) (node (node (lf 10671546515) (lf 819754099167117364) (lf 8707745999584586399782) (lf 10671546515)) (node (lf 101717107859607) (lf 774706001621647390) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 1144052852273938504) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1130537660042870852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3211591) (lf 9002758780282980319240) (lf 1335443)) (node (lf 3691372583) (lf 138549404860512) (lf 1108015259296120940) (lf 3691372583)) (node (lf 4362543153) (lf 94564442964012) (lf 4362543153) (lf 4362543153)) (node (lf 139104127639757) (lf 792718755963994124) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217674757) (lf 3309941) (lf 6494001589552452780046) (lf 42334217674757)) (node (lf 130303739076749) (lf 9371765723749927010320) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 1135002771931267118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057856689) (lf 81372451397652) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473609) (lf 878296495940796446) (lf 8560081973902582349860) (lf 3288473609)) (node (lf 7717953587) (lf 810733700605444124) (lf 7717953587) (lf 7717953587)) (node (lf 1810635) (lf 9372026953419035902006) (lf 1810635) (lf 1810635)) (node (lf 70926889558125) (lf 1130504673351368752) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1515669) (lf 107214598307894) (lf 9076626843361478115376) (lf 1515669)) (node (lf 12416639157) (lf 810734799177547806) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 786518) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 1130531063778312272) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 8560172030501967134728) (lf 11074084997)) (node (lf 3825606695) (lf 702640711002193936) (lf 3825606695) (lf 3825606695)) (node (lf 46734412128261) (lf 11543429164) (lf 46734412128261) (lf 46734412128261)) (node (lf 9298240007367613317292) (lf 1098963530625744908) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112710479126669) (lf 3359103) (lf 7231862348601457147924) (lf 112710479126669)) (node (lf 91277957943850287122137102) (lf 8855355968876922372112) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 98961684234292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 1130534358420930582) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674638247921714299016) (lf 1080971123556745246) (lf 8707745998485074772004) (lf 7674638247921714299016)) (node (lf 64324987297813) (lf 1080949679992602652) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 16107044928) (lf 8389402717) (lf 8389402717)) (node (lf 69826975227967) (lf 1130538758212337712) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 846763051944411276) (lf 13087014976) (lf 9076861030542101807152) (lf 846763051944411276)) (node (lf 1564851) (lf 86867190480926) (lf 1564851) (lf 1564851)) (node (lf 15369543845) (lf 131948912312406) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1130537662458789992) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 6493992581253686394892) (lf 4764852231)) (node (lf 10920724719606016802824) (lf 86871082516496) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 126457193447558) (lf 819750795330633774) (lf 126457193447558) (lf 126457193447558)) (node (lf 1144046262788341934) (lf 891797947900542990) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9961448974183116652550) (lf 783715955024183312) (lf 8560172037099036901396) (lf 9961448974183116652550)) (node (lf 3288719405) (lf 9372080975723843518480) (lf 3288719405) (lf 3288719405)) (node (lf 132505178579089) (lf 1080962874132398132) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826975031351) (lf 1062939679260966939) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10537312403) (lf 13087637548) (lf 1044925282094219300) (lf 10537312403)) (node (lf 9002857885867424645268) (lf 138548935098396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604055) (lf 1144046255204073536) (lf 8523604055) (lf 8523604055)) (node (lf 70927023611969) (lf 1107986673805738040) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 4362330129) (lf 13690830883) (lf 1044936277210497080) (lf 4362330129)) (node (lf 4094074925) (lf 138549069316126) (lf 4094074925) (lf 4094074925)) (node (lf 16040911047) (lf 738675560167014408) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 138005219115126) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 6789140484234552836104) (lf 1106053)) (node (lf 29140078338053) (lf 16912449603) (lf 8781695128555888640080) (lf 29140078338053)) (node (lf 8523341879) (lf 810742496564248620) (lf 8523341879) (lf 8523341879)) (node (lf 1941613) (lf 1130537656016338952) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 3309933) (lf 6051198666989325418510) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 783705505637187600) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 9298077843139431333934) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 1130511268542185492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140973577) (lf 10940022812) (lf 6789149506826970382372) (lf 1140973577)) (node (lf 97318524526737) (lf 783712101364776988) (lf 97318524526737) (lf 97318524526737)) (node (lf 761939) (lf 12214517814) (lf 761939) (lf 761939)) (node (lf 2007225) (lf 1062940781927301158) (lf 2007225) (lf 2007225))) (node (node (lf 12282159239) (lf 918833285130903604) (lf 9003056034351061729318) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 774706003098042398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876131) (lf 139651667968076) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 936857584546742342) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3342663) (lf 7305703361494888349704) (lf 872488965)) (node (lf 127005875364007) (lf 139646433230915) (lf 127005875364007) (lf 127005875364007)) (node (lf 96718788228421268288241712) (lf 918828887084433452) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507057823917) (lf 882790748511567884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 3309943) (lf 792711608333107214) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 79170474868752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 100067638165556) (lf 130305886871749) (lf 130305886871749)) (node (lf 1085498367919587504) (lf 1130494776001740822) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 79724190736521) (lf 107212987432990) (lf 792723702961012772) (lf 79724190736521)) (node (lf 12282388627) (lf 7527091322972686172188) (lf 12282388627) (lf 12282388627)) (node (lf 1827019) (lf 131948912115776) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658288700) (lf 1130512369932877872) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 253979) (lf 112161125400640) (lf 882802292578353200) (lf 253979)) (node (lf 499763) (lf 810734800788160542) (lf 499763) (lf 499763)) (node (lf 7315693637) (lf 16107044960) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1130534362313244752) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 891787501600555016) (lf 13221601413)) (node (lf 7046897703) (lf 702640712344371216) (lf 7046897703) (lf 7046897703)) (node (lf 125358017388738) (lf 94564443127852) (lf 125358017388738) (lf 125358017388738)) (node (lf 13503521126143666995246) (lf 85221547442188) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112711552966797) (lf 3473791) (lf 9076536755975767752724) (lf 112711552966797)) (node (lf 131403519221927) (lf 9664380944) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418185) (lf 112162266251316) (lf 62127843418185) (lf 62127843418185)) (node (lf 13724936101522781798484) (lf 747687706351681572) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 8560181053094384680996) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 10469572636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241820701) (lf 6443139136) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186097745982) (lf 1130511270958104632) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8117414155484147122316) (lf 138546787147840) (lf 7674728341350577111096) (lf 8117414155484147122316)) (node (lf 1466539) (lf 1144001175226941470) (lf 1466539) (lf 1466539)) (node (lf 7047274567) (lf 1144046255204073568) (lf 7047274567) (lf 7047274567)) (node (lf 3457321) (lf 138004279591016) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 8560027917512914272268) (lf 10134560903)) (node (lf 3154485291) (lf 9297870661063897497616) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 918829986595995694) (lf 57729259987013) (lf 57729259987013)) (node (lf 70926084202605) (lf 1044920335231418382) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 87420906365063) (lf 89619861930000) (lf 9076897043945958047764) (lf 87420906365063)) (node (lf 4362477615) (lf 7526983236581629083676) (lf 4362477615) (lf 4362477615)) (node (lf 131955422757008) (lf 9372026952319524274228) (lf 131955422757008) (lf 131955422757008)) (node (lf 17114783987) (lf 1107975678689460260) (lf 17114783987) (lf 17114783987))) (node (node (lf 12147990677) (lf 107213927219244) (lf 6789194543922755797030) (lf 12147990677)) (node (lf 65424767508519) (lf 1144000075715477532) (lf 65424767508519) (lf 65424767508519)) (node (lf 17047478430) (lf 1080976068271767624) (lf 17047478430) (lf 17047478430)) (node (lf 70926084087873) (lf 891820488761327684) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 6509797393) (lf 112155823800387) (lf 1071957874974769208) (lf 6509797393)) (node (lf 8389107757) (lf 86867861749790) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 1130500272620437512) (lf 15503777959) (lf 15503777959)) (node (lf 3506485) (lf 8559919828922833928200) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 9002749773083725561864) (lf 1597573)) (node (lf 125905692565637) (lf 10939531348) (lf 1062963869859545168) (lf 125905692565637)) (node (lf 12819292335) (lf 819749694476828716) (lf 12819292335) (lf 12819292335)) (node (lf 62129722466349) (lf 137997837139976) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3309935) (lf 6789140487533087719438) (lf 11476787339)) (node (lf 97318390292645) (lf 810727102059282448) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 131953073193006) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279994892218925104) (lf 936830094608564244) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5435957263) (lf 107212853379100) (lf 8560036937906308562980) (lf 5435957263)) (node (lf 97318457409680) (lf 783712103512260636) (lf 97318457409680) (lf 97318457409680)) (node (lf 778323) (lf 100061330178102) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 1130534359494672422) (lf 1024123) (lf 1024123))) (node (node (lf 10134659209) (lf 1135006073083625524) (lf 1062940780115361830) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 9371720695450234617886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 1144026463994544204) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 1062958374113345606) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 7231952413996934955016) (lf 1409392645)) (node (lf 1035927981531652258) (lf 1144052854756982908) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 680003) (lf 112161729380396) (lf 680003) (lf 680003)) (node (lf 139104127590605) (lf 936833944040112140) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112709673787531) (lf 3219847) (lf 8707908115977032499214) (lf 112709673787531)) (node (lf 26941189316623) (lf 1143993478645547024) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 12080119860) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085497268139327664) (lf 1130504671606538262) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 114908697059465) (lf 10603749406) (lf 8560118002699601379364) (lf 114908697059465)) (node (lf 31339638579237) (lf 9297978754052024352796) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056403) (lf 112155958018112) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703836) (lf 1130531061630828592) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302683) (lf 548928) (lf 8707800048277673082928) (lf 1302683)) (node (lf 516123) (lf 7527091324072197799966) (lf 516123) (lf 516123)) (node (lf 16443580645) (lf 139654083887216) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 1130538760359821392) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 9003056017858387312648) (lf 7231862348606289805445)) (node (lf 7046832165) (lf 9371648630159615164432) (lf 7046832165) (lf 7046832165)) (node (lf 1026932878448541828) (lf 1144008871808598060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192058031) (lf 1130494775464869902) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046286980976582794) (lf 3309953) (lf 6789194534027151147028) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 139647641436176) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 12080382004) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104664576181) (lf 828752501791981604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 94568939257900) (lf 8707800041680603316260) (lf 12013723795)) (node (lf 101716973625493) (lf 918820091528314908) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353229) (lf 6443155520) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443547838) (lf 1130517868027969592) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 855771350710796430) (lf 112155286896675) (lf 882806690624864312) (lf 855771350710796430)) (node (lf 2056363) (lf 918821191174160414) (lf 2056363) (lf 2056363)) (node (lf 7449927719) (lf 698134917183275016) (lf 7449927719) (lf 7449927719)) (node (lf 3457325) (lf 1130537662727225452) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 747674512547692556) (lf 11208351879)) (node (lf 15772000427) (lf 7527046280379342618640) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 95663954591790) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856913489) (lf 1071941932995690510) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96217938911367) (lf 9664225296) (lf 7231862349700968775702) (lf 96217938911367)) (node (lf 62126769446959) (lf 8855148809891132719132) (lf 62126769446959) (lf 62126769446959)) (node (lf 133055068520594) (lf 100061195796534) (lf 133055068520594) (lf 133055068520594)) (node (lf 16577781943) (lf 1130500274633703462) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 95668450885678) (lf 9002803832771928522790) (lf 1237015)) (node (lf 65424633159703) (lf 1080949679992864796) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 16107044936) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 1130517868833275972) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471254331408) (lf 112163273048140) (lf 891820486949388356) (lf 1297089471254331408)) (node (lf 16980091061) (lf 1080950779504492574) (lf 16980091061) (lf 16980091061)) (node (lf 13282160193960349040712) (lf 1130511267736879112) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 8559928836122088685576) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 7231871349203642138632) (lf 1597575)) (node (lf 1026915284114751620) (lf 139646433132611) (lf 1071984263253835880) (lf 1026915284114751620)) (node (lf 17114325167) (lf 918828887084367916) (lf 17114325167) (lf 17114325167)) (node (lf 110016382146554406048989228) (lf 1130484879725854732) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957888523) (lf 3482023) (lf 8560027918612425900046) (lf 24740957888523)) (node (lf 103915728511117) (lf 819734301314039824) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 95663954755630) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192074449) (lf 1062934734143586324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361882121) (lf 1080971123422527516) (lf 6789194542823244169252) (lf 44531361882121)) (node (lf 131953275027600) (lf 810733699129049116) (lf 131953275027600) (lf 131953275027600)) (node (lf 614427) (lf 1144014369366655030) (lf 614427) (lf 614427)) (node (lf 2089211) (lf 1130538757541249062) (lf 2089211) (lf 2089211))) (node (node (lf 1237129) (lf 13087719478) (lf 7674674293757002055728) (lf 1237129)) (node (lf 3825655861) (lf 95668115193886) (lf 3825655861) (lf 3825655861)) (node (lf 1990851) (lf 1144026463994642508) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 1130537660177088582) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 8707691939896383438856) (lf 4630814725)) (node (lf 3288653861) (lf 6346382602065745772560) (lf 3288653861) (lf 3288653861)) (node (lf 1728707) (lf 8855355984270085161004) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 1062934733606715404) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720901) (lf 3441021) (lf 6051207677487115059220) (lf 86321394720901)) (node (lf 91276186993368266130636814) (lf 1143993478645612560) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132676) (lf 1135006070465888308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662547) (lf 1044920335768289302) (lf 16443662547) (lf 16443662547))) (node (node (lf 114910844559501) (lf 107212987613214) (lf 828752499980042276) (lf 114910844559501)) (node (lf 64324987412517) (lf 10469507100) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956932425629850) (lf 1144026463994478656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 1130534360165761072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1946329101) (lf 13086916672) (lf 8781695110963702595632) (lf 1946329101)) (node (lf 1548467) (lf 86866250956830) (lf 1548467) (lf 1548467)) (node (lf 15906676933) (lf 131948912312404) (lf 15906676933) (lf 15906676933)) (node (lf 3211553) (lf 1130533264412213352) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 1071931486695702536) (lf 2617319431)) (node (lf 3825606665) (lf 6715326490739862650896) (lf 3825606665) (lf 3825606665)) (node (lf 98531217821732469624815622) (lf 810743596881182766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144046262788374758) (lf 1130504671069667342) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 17043571204107) (lf 878287698908119056) (lf 8560117993903508357140) (lf 17043571204107)) (node (lf 8781505959783715651726) (lf 1143993478645710864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226405969936) (lf 1080962874132299828) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104664461493) (lf 1130512369127571492) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190509587) (lf 918828892922937388) (lf 936838891037130788) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 10469670940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 131948912312384) (lf 1826911) (lf 1826911)) (node (lf 70927023841377) (lf 1130533261190987832) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8191210140077751713934) (lf 10939531336) (lf 8560226100085774745656) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 10603888670) (lf 4362575925) (lf 4362575925)) (node (lf 16577798375) (lf 698139315229851656) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 138004548026476) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 7231952416195958210572) (lf 13356032135)) (node (lf 1417261) (lf 8855211853688846254096) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 918829986596061230) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856716849) (lf 738675560972320788) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 783713206245908618) (lf 774708756574732316) (lf 9002749780780306956310) (lf 783713206245908618)) (node (lf 7583703085) (lf 6715389547731715719196) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262509879316) (lf 1135007169977516086) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896681) (lf 1130511269750145062) (lf 16577896681) (lf 16577896681))) (node (node (lf 47832446984199) (lf 107214061338670) (lf 7674674288259443916838) (lf 47832446984199)) (node (lf 93696104703966975552176150) (lf 9372026939125384740892) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 876647) (lf 138546787385416) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 1130533261996294212) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 704579) (lf 9076861041537218084932) (lf 352291)) (node (lf 1135011022027194524) (lf 9372080983420424912926) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1925227) (lf 1130517864806744072) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 7231790284410349322248) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 6789077433839769534472) (lf 90119)) (node (lf 1466531) (lf 16107462768) (lf 9076861042636729712710) (lf 1466531)) (node (lf 8523358271) (lf 810742495222071340) (lf 8523358271) (lf 8523358271)) (node (lf 16040943819) (lf 1071941932593037320) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907719) (lf 3178861) (lf 9076861010750892507148) (lf 9731907719)) (node (lf 59926403915789) (lf 783705504831881232) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1144009971320029230) (lf 13758980235) (lf 13758980235)) (node (lf 62129722499121) (lf 1130500273425743892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1140973581) (lf 89620667170844) (lf 9076590800270807924758) (lf 1140973581)) (node (lf 7583834161) (lf 774704904257503260) (lf 7583834161) (lf 7583834161)) (node (lf 12617996332616565440534) (lf 918834385984782390) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023609) (lf 1044926383417786406) (lf 2023609) (lf 2023609))) (node (node (lf 12282159251) (lf 98966985769012) (lf 8560226090190170095654) (lf 12282159251)) (node (lf 135802102669479) (lf 7527046288075924013086) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 13690994764) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1130538759554515012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3227975) (lf 747672313524437000) (lf 1597587)) (node (lf 6912598055) (lf 138546787385411) (lf 6912598055) (lf 6912598055)) (node (lf 70922862534705) (lf 1080958476085624876) (lf 70922862534705) (lf 70922862534705)) (node (lf 139104127639725) (lf 1130500272888872972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 3162487) (lf 6789149494732342476814) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 79169669562384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 1144009971320225838) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057660081) (lf 137998642446356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957257) (lf 810734798842003486) (lf 8707655926492527198244) (lf 5435957257)) (node (lf 12282405043) (lf 810733701276532764) (lf 12282405043) (lf 12282405043)) (node (lf 2056413) (lf 589888) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 882802294390292528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1515657) (lf 1135007172595253302) (lf 828759097049808944) (lf 1515657)) (node (lf 12416639157) (lf 7527082316872943042590) (lf 12416639157) (lf 12416639157)) (node (lf 7315726437) (lf 16107044950) (lf 7315726437) (lf 7315726437)) (node (lf 3277079) (lf 1062963871671484496) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 882780302345797640) (lf 13221568645)) (node (lf 3288653833) (lf 702640711539064848) (lf 3288653833) (lf 3288653833)) (node (lf 97926090784102505085681668) (lf 11543511084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 1130537656284774412) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 3383707) (lf 7305649324896429572116) (lf 112711552868493)) (node (lf 97318524510375) (lf 9298077826646756917264) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 98961818452020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 137998776664086) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248256140) (lf 1134996726899245086) (lf 9002893903664964468772) (lf 936845489248256140)) (node (lf 93089501971846011145191444) (lf 1134992876326354972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510321693) (lf 16912449600) (lf 6510321693) (lf 6510321693)) (node (lf 115457138711704186634747998) (lf 96767426166832) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 990878240020267148) (lf 131952334995520) (lf 1062946277673500720) (lf 990878240020267148)) (node (lf 1564843) (lf 86867861569566) (lf 1564843) (lf 1564843)) (node (lf 1892455) (lf 138546787385430) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 1108013062084804712) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 6789140486433576091660) (lf 4764917767)) (node (lf 10920940896786848202788) (lf 711647911599128592) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 126457193447558) (lf 819750795464851502) (lf 126457193447558) (lf 126457193447558)) (node (lf 1144045712696983726) (lf 1130512367651176462) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961448981879765196806) (lf 878297594512916496) (lf 7674737328758622568468) (lf 9961448981879765196806)) (node (lf 35737416622125) (lf 6346391615862070296604) (lf 35737416622125) (lf 35737416622125)) (node (lf 16107839692) (lf 1135006070466150452) (lf 16107839692) (lf 16107839692)) (node (lf 65427854778423) (lf 1062939682415673380) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12147925139) (lf 94563637682220) (lf 8781713118765142343716) (lf 12147925139)) (node (lf 1499191) (lf 139648446742556) (lf 1499191) (lf 1499191)) (node (lf 6376054815) (lf 1144052852273938496) (lf 6376054815) (lf 6376054815)) (node (lf 70926889525345) (lf 1130538758749208632) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6509813777) (lf 13691543628) (lf 8781713129760258621496) (lf 6509813777)) (node (lf 4094074909) (lf 86867861733406) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 747682759421771784) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 6493884492663606050824) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 7674584199774221926408) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 16913031292) (lf 1044949471350030416) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 810742497369554988) (lf 4228243487) (lf 4228243487)) (node (lf 68726792478765) (lf 1107970729612066824) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 3162479) (lf 6051207674188580175886) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 783705506442493968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 11677630510) (lf 44535388921925) (lf 44535388921925)) (node (lf 70926083956785) (lf 891797948303196180) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 26939175854089) (lf 10469531676) (lf 7231871364596804927524) (lf 26939175854089)) (node (lf 132503030849709) (lf 7527055294175667142684) (lf 132503030849709) (lf 132503030849709)) (node (lf 761931) (lf 12214599734) (lf 761931) (lf 761931)) (node (lf 1908921) (lf 1062940779779817510) (lf 1908921) (lf 1908921))) (node (node (lf 100615985488019) (lf 12080930868) (lf 1044926381605847078) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 774706003769131038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 112155958083660) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 1130517868967493702) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 7674638242969750470664) (lf 1409359877)) (node (lf 127005338427527) (lf 1135039058432458864) (lf 127005338427527) (lf 127005338427527)) (node (lf 565315) (lf 11543314476) (lf 565315) (lf 565315)) (node (lf 139104396091597) (lf 1130511268005314572) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81000834017453136398098436) (lf 3342711) (lf 8560117990604973473806) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 79171280175120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 819754094670823476) (lf 130305886871693) (lf 130305886871693)) (node (lf 8892402629997261095088) (lf 792718756635082774) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 97316511015053) (lf 918821190502998046) (lf 7231952429390097743908) (lf 97316511015053)) (node (lf 16308953267) (lf 100066027552796) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 139646433034304) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672121417788) (lf 936845489918836784) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221203) (lf 112155286855744) (lf 8560181059691454447664) (lf 221203)) (node (lf 499755) (lf 8855247890182446678046) (lf 499755) (lf 499755)) (node (lf 7852564549) (lf 16912449632) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 1098992668690514000) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 8560226073697495678984) (lf 11074183301)) (node (lf 7046750217) (lf 702640713149677584) (lf 7046750217) (lf 7046750217)) (node (lf 112163408068740) (lf 94564443144236) (lf 112163408068740) (lf 112163408068740)) (node (lf 140203907735787) (lf 137998105575436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 6789149498030877360148) (lf 6346382602072256233604)) (node (lf 105015240155279) (lf 9664462864) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 918833286473154612) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724904574675183108148) (lf 792723704772952100) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 82814444134824463330082835) (lf 878297596391964716) (lf 8707755005684329529380) (lf 82814444134824463330082835)) (node (lf 101716973740197) (lf 85768350007324) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369933) (lf 131948912214080) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 891813891691561016) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 138551552344128) (lf 8560172056890246201400) (lf 1302559)) (node (lf 1466523) (lf 10603790366) (lf 1466523) (lf 1466523)) (node (lf 7047274535) (lf 1144052852273938528) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 1071986464089030764) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 9002749775282748817420) (lf 11208302727)) (node (lf 3020251147) (lf 9371657637358869921808) (lf 3020251147) (lf 3020251147)) (node (lf 40136939708425) (lf 11677466670) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946257) (lf 1130531059349127182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96216999387271) (lf 107212047974416) (lf 6125057705276382412822) (lf 96216999387271)) (node (lf 3288719377) (lf 86871887822876) (lf 3288719377) (lf 3288719377)) (node (lf 16107839632) (lf 100060390490166) (lf 16107839632) (lf 16107839632)) (node (lf 16577880247) (lf 90170356400164) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925125) (lf 1080971124496269356) (lf 7231916401692590342182) (lf 12147925125)) (node (lf 65424767508503) (lf 85768350122012) (lf 65424767508503) (lf 65424767508503)) (node (lf 8657838173) (lf 1135019264605519944) (lf 8657838173) (lf 8657838173)) (node (lf 14167680482238421401696) (lf 891820486613844036) (lf 14167680482238421401696) (lf 14167680482238421401696))) (node (node (lf 6510092317) (lf 112163272949836) (lf 1107986671993798712) (lf 6510092317)) (node (lf 8389107741) (lf 1080950779504410654) (lf 8389107741) (lf 8389107741)) (node (lf 9076870068535266164902) (lf 828747552714588168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522869) (lf 6051171642093026263048) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 738665114269679624) (lf 1138823)) (node (lf 125906229436549) (lf 6443139139) (lf 1071971069114302544) (lf 125906229436549)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 68726792429613) (lf 698136016963354636) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624270987) (lf 3375473) (lf 7231862345302922264590) (lf 13624270987)) (node (lf 103915728511141) (lf 98965710602256) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710733) (lf 138550143057966) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192107241) (lf 1130517865612050452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398543) (lf 89620667351068) (lf 8707610890496253411364) (lf 44533509398543)) (node (lf 131953275027628) (lf 8855220867485170778140) (lf 131953275027628) (lf 131953275027628)) (node (lf 778315) (lf 100062001266742) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 1098969578946330662) (lf 1040507) (lf 1040507))) (node (node (lf 12416376981) (lf 1144013272338382900) (lf 1071947979370119206) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 6715398556030482104350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 112156629188684) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 1130533262130511942) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 7305739390291907379208) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1144052852273938499) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1614019) (lf 918828887621337132) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 1130517865075179532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 3375485) (lf 9076861011850404134926) (lf 95118293049483)) (node (lf 61026184060967) (lf 918813493921644560) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 98961684168756) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 1130511268676403222) (lf 1990771) (lf 1990771))) (node (node (lf 114910844559503) (lf 13087522846) (lf 8707691955289546227748) (lf 114910844559503)) (node (lf 31339638579221) (lf 9371765730346996776988) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728667) (lf 112156629106752) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703804) (lf 1062946279485440048) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269907) (lf 1597504) (lf 8781587024572645507120) (lf 1269907)) (node (lf 417835) (lf 819742000042917918) (lf 417835) (lf 417835)) (node (lf 15638241477) (lf 139654889193596) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 114359612211280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3539287) (lf 1044909888931430408) (lf 1105927)) (node (lf 3825508361) (lf 6346391609265000529936) (lf 3825508361) (lf 3825508361)) (node (lf 1630279) (lf 9298239971626505338924) (lf 1630279) (lf 1630279)) (node (lf 140203907735727) (lf 792718756098211854) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046286980775231620) (lf 3342721) (lf 7231916391796985692180) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 79171280338960) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750363153) (lf 131953475846196) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549861) (lf 882795697320525860) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 94562496806956) (lf 8781587017975575740452) (lf 14161207443)) (node (lf 134702591025317) (lf 918820092333621276) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832738461) (lf 131948912230464) (lf 14832738461) (lf 14832738461)) (node (lf 1148555359906676926) (lf 1044936279022436408) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 999886538786652302) (lf 112163272884296) (lf 8560181064089500958776) (lf 999886538786652302)) (node (lf 2056347) (lf 918821191845249054) (lf 2056347) (lf 2056347)) (node (lf 7986798663) (lf 1130480481410842632) (lf 7986798663) (lf 7986798663)) (node (lf 3506477) (lf 1108015261108060268) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 6789194529629104635916) (lf 13355835527)) (node (lf 11745452171) (lf 94567664025616) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1080959575597252654) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856913457) (lf 1130534357884059662) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6420178585566483398790) (lf 13087408144) (lf 7305649325995941199894) (lf 6420178585566483398790)) (node (lf 62125695688721) (lf 9297870667660967264284) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 100061330014262) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421687) (lf 828753601303609382) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836371475) (lf 95668450951214) (lf 9076590809066900946982) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 1134992876326617116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876645) (lf 16912449608) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 1044942876092203076) (lf 3219847) (lf 3219847))) (node (node (lf 1297089473536032784) (lf 1080976073842098252) (lf 8560226106682844512324) (lf 1297089473536032784)) (node (lf 12684992669) (lf 1134993975838244894) (lf 12684992669) (lf 12684992669)) (node (lf 16175145191) (lf 891797947497889800) (lf 16175145191) (lf 16175145191)) (node (lf 3473719) (lf 6051198663690790535176) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 7674593206973476683784) (lf 1204363)) (node (lf 1026919682161262724) (lf 131954482479190) (lf 9076870070726705397868) (lf 1026919682161262724)) (node (lf 17114325151) (lf 11543248940) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091627) (lf 738675560435449868) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 3178869) (lf 8707601871202370748430) (lf 24740957921293)) (node (lf 130304007577741) (lf 7527091316375616405520) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625468997) (lf 1144009971320127534) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192074417) (lf 1130533258775068692) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473613) (lf 1144003926019784732) (lf 7231916400593078714404) (lf 3288473613)) (node (lf 131953275011216) (lf 810733699665920028) (lf 131953275011216) (lf 131953275011216)) (node (lf 104576584825608356753915930) (lf 1080963973644025910) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 91269868027942) (lf 2056435) (lf 2056435))) (node (node (lf 1515671) (lf 100061195821110) (lf 8560118009296671146032) (lf 1515671)) (node (lf 4362543159) (lf 783713203023888414) (lf 4362543159) (lf 4362543159)) (node (lf 1990819) (lf 9372081008709192351820) (lf 1990819) (lf 1990819)) (node (lf 3260687) (lf 1130538759688732742) (lf 3260687) (lf 3260687)))) (node (node (node (lf 78582687194285503361908741) (lf 3244369) (lf 828737106817253384) (lf 78582687194285503361908741)) (node (lf 3825524773) (lf 6420169578360718196752) (lf 3825524773) (lf 3825524773)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 8855504637150434525356) (lf 1130533258238197772) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95117487743109) (lf 3473789) (lf 6125057704176870785044) (lf 95117487743109)) (node (lf 91277957943850287122169894) (lf 112159850332176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 1144013269854847028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 1130531059885998102) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559497) (lf 89620801650718) (lf 7305793448880598712356) (lf 114910844559497)) (node (lf 31339638464533) (lf 85767544635420) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 688192) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1098975076504469552) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663780156267462668) (lf 10939449408) (lf 9076843016143592292400) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 918821190502973470) (lf 1548459) (lf 1548459)) (node (lf 15906676901) (lf 138546787385428) (lf 15906676901) (lf 15906676901)) (node (lf 3277089) (lf 1071984265065775208) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 6051171644292049518604) (lf 4764803079)) (node (lf 7046897713) (lf 711647910256951312) (lf 7046897713) (lf 7046897713)) (node (lf 12027736550504384708614) (lf 819750793988456494) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9372026984762366017710) (lf 882790748645785614) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 25840603766799) (lf 734173610343907344) (lf 9076626827968315326484) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 1080943082923098128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078755344) (lf 1144013269855010868) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1135041812513980596) (lf 936838892849070116) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 918841537910636588) (lf 8707908128071660404772) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 10469687324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510338135) (lf 138546787385408) (lf 6510338135) (lf 6510338135)) (node (lf 70927023841345) (lf 1071957876786708536) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 2080612369) (lf 131954482479176) (lf 8707800052675719594040) (lf 2080612369)) (node (lf 4362575917) (lf 10603905054) (lf 4362575917) (lf 4362575917)) (node (lf 15638257863) (lf 1130484879457419272) (lf 15638257863) (lf 15638257863)) (node (lf 3440943) (lf 138004682244206) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 8707691942095406694412) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 9297933711458680799248) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 11677532206) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 738671711003901972) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 783713206245908614) (lf 878296495806578716) (lf 6494001593950499291158) (lf 783713206245908614)) (node (lf 35737416605713) (lf 774704902110019612) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308434414017740820) (lf 1144014369366474806) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 891803996086911014) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856606773254) (lf 95668451147822) (lf 8560118003799113007142) (lf 10256632915856606773254)) (node (lf 93696104730989123407757334) (lf 9372080982320913285148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 139646433230920) (lf 942183) (lf 942183)) (node (lf 3449251) (lf 1071964473856475204) (lf 3449251) (lf 3449251))) (node (node (lf 417827) (lf 1597526) (lf 1062957272789778500) (lf 417827)) (node (lf 1564735) (lf 783720897457799212) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 1044920334828765192) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 7305577260705321746440) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286727) (lf 3350935) (lf 6125057697579801018376) (lf 286727)) (node (lf 1351717) (lf 16107724912) (lf 1071965571556163654) (lf 1351717)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 16040943787) (lf 1130534357481406472) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907717) (lf 3195245) (lf 1062926486464200716) (lf 9731907717)) (node (lf 90671650296583557193433100) (lf 7527055287578597376016) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 112161863598126) (lf 15772246155) (lf 15772246155)) (node (lf 70926084153425) (lf 828747553519894548) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 26939175854093) (lf 107212853215260) (lf 9076861016248450646038) (lf 26939175854093)) (node (lf 7583703057) (lf 9297933718055750565916) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856248672278) (lf 9371864823832450269238) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007273) (lf 1130531060959739942) (lf 2007273) (lf 2007273))) (node (node (lf 10671546503) (lf 98960543318068) (lf 8707800042780114944038) (lf 10671546503)) (node (lf 135801968418967) (lf 94568603549726) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990885) (lf 131955086458956) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 107762542444612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 6789194527430081380360) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 138551552344160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575993) (lf 1135001672419377196) (lf 8657575993) (lf 8657575993)) (node (lf 139104396091621) (lf 828747552983023628) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 6789194530728616263694) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 918813493921579024) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 9372026949020989390894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789224625) (lf 738675561106538518) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 44533509398537) (lf 89620801388574) (lf 9002803831672416895012) (lf 44533509398537)) (node (lf 12148170899) (lf 9371756723147742019612) (lf 12148170899) (lf 12148170899)) (node (lf 1810587) (lf 5771952192) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658419804) (lf 1130511270421233712) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101165137297544) (lf 1135007169977540662) (lf 7305793455477668479024) (lf 101165137297544)) (node (lf 1515703) (lf 98966650126366) (lf 1515703) (lf 1515703)) (node (lf 7852597349) (lf 16912449622) (lf 7852597349) (lf 7852597349)) (node (lf 3326231) (lf 1130533262801600592) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 7674737322161552801800) (lf 10000375941)) (node (lf 7046832167) (lf 7526974222785304559632) (lf 7046832167) (lf 7046832167)) (node (lf 97926681079912863791333380) (lf 138550008840236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574767) (lf 1107970729880502284) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049477) (lf 3408255) (lf 7674584206371291693076) (lf 95118293049477)) (node (lf 105015240155303) (lf 9371864802941729341456) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 98962489540660) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 747687700647411739) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 936845489248256136) (lf 1134993975838007326) (lf 9076680879959936892964) (lf 936845489248256136)) (node (lf 93091568025198314593337380) (lf 1144000075715313692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241820749) (lf 17046683712) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634747966) (lf 138000521494576) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 990895282651873428) (lf 131954482479168) (lf 1071953476928258096) (lf 990895282651873428)) (node (lf 1564827) (lf 1080950779504230430) (lf 1564827) (lf 1564827)) (node (lf 7449944167) (lf 1144052852273938518) (lf 7449944167) (lf 7449944167)) (node (lf 3326247) (lf 1130538761970434152) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 7231862344203410636812) (lf 4765048839)) (node (lf 10920940896786177097736) (lf 711647912404434960) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 126457193447558) (lf 819750796135940142) (lf 126457193447558) (lf 126457193447558)) (node (lf 1974385) (lf 936833944174329870) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365067) (lf 89619861864464) (lf 9076861015148939018260) (lf 87420906365067)) (node (lf 26941189365777) (lf 6641539521041959993372) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027423888) (lf 1144013269855109172) (lf 14027423888) (lf 14027423888)) (node (lf 13798732086116386390070) (lf 1062939680268189732) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 99516339626131) (lf 94568939520044) (lf 9076861023945032040484) (lf 99516339626131)) (node (lf 31339772796951) (lf 85768350105628) (lf 31339772796951) (lf 31339772796951)) (node (lf 8523603999) (lf 13690830920) (lf 8523603999) (lf 8523603999)) (node (lf 70926889525313) (lf 101165472677944) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6510092319) (lf 13690830915) (lf 9076861034940148318264) (lf 6510092319)) (node (lf 8389107765) (lf 1080950779504394270) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 1130494775062216712) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 6789032397843495747592) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 8560027915313891016712) (lf 1204357)) (node (lf 99517413499013) (lf 17046683715) (lf 8781713142954398154832) (lf 99517413499013)) (node (lf 8523341871) (lf 8855247897879028072492) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930637) (lf 1130538755527983112) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3244399) (lf 6125057700878335901710) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 8855220860888101011472) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162635) (lf 11677646894) (lf 59928820162635) (lf 59928820162635)) (node (lf 111225898279995991999184944) (lf 1130512368053829652) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 44531361898505) (lf 13087506460) (lf 7305658340891777351716) (lf 44531361898505)) (node (lf 132503030849681) (lf 95667980976156) (lf 132503030849681) (lf 132503030849681)) (node (lf 1007709) (lf 131953610063926) (lf 1007709) (lf 1007709)) (node (lf 135256306679992) (lf 1130533259983028262) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 100615985488007) (lf 98966986031156) (lf 9003074048749571244070) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 8855211861385427648542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 112156629172300) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 1044943975603830854) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 8560081958509419560968) (lf 2483101701)) (node (lf 127005875298439) (lf 1144046257687216240) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 94564443029548) (lf 581699) (lf 581699)) (node (lf 139104396091565) (lf 891797947766325260) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86321394720907) (lf 3449251) (lf 8707691943194918322190) (lf 86321394720907)) (node (lf 8707709976289488437388) (lf 1080943082922835984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 98960878862388) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367919390896) (lf 1130500273559961622) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 114908697059469) (lf 918841536971112478) (lf 7305739405685070168100) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 819740899860201500) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826971) (lf 13690830912) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 1130517867491098672) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221195) (lf 112163272884288) (lf 891809491833110576) (lf 221195)) (node (lf 516147) (lf 9297969747952281223198) (lf 516147) (lf 516147)) (node (lf 6778560549) (lf 17046683744) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 1130537660848177232) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 936823497874341896) (lf 13221666949)) (node (lf 3825606693) (lf 8855139796094808195088) (lf 3825606693) (lf 3825606693)) (node (lf 1026932878448541828) (lf 1080958476085887020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192090799) (lf 738675560569667598) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 8560036929110215540756) (lf 7526974222789667537028)) (node (lf 131403519221903) (lf 131951059927056) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395921) (lf 12080283700) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549875) (lf 792723702625468452) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 810742495423397932) (lf 9002902910864219226148) (lf 10134659219)) (node (lf 134702322573461) (lf 1144000075715379228) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241755165) (lf 138546787287104) (lf 6241755165) (lf 6241755165)) (node (lf 1148555360443678942) (lf 1130512370469748792) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2080563215) (lf 139648916504640) (lf 8707746009480191049784) (lf 2080563215)) (node (lf 2056371) (lf 112160789856286) (lf 2056371) (lf 2056371)) (node (lf 7986864231) (lf 9372081028500401651824) (lf 7986864231) (lf 7986864231)) (node (lf 3391789) (lf 1130534364192292972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 6789149493632830849036) (lf 13355786375)) (node (lf 11745468587) (lf 6420241635954756255760) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 95663149285422) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856946225) (lf 1062934733740933134) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96217938927759) (lf 918841536031588368) (lf 6493992586751244533782) (lf 96217938927759)) (node (lf 7583703087) (lf 711654508803112988) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 918834384642506806) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 90168544419876) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339626117) (lf 1135001675037114412) (lf 7674638259462424887334) (lf 99516339626117)) (node (lf 30239992635415) (lf 1080949679992782876) (lf 30239992635415) (lf 30239992635415)) (node (lf 8657838161) (lf 1144026463994478664) (lf 8657838161) (lf 8657838161)) (node (lf 14167680482238421401664) (lf 1130512371275055172) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 6510092305) (lf 112161125564492) (lf 7674737355146901635140) (lf 6510092305)) (node (lf 12685058221) (lf 1134993975838162974) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 1130504670667014152) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 6493893499862860808200) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 6494001586253917896712) (lf 1204359)) (node (lf 810742502000967812) (lf 138546787287107) (lf 8781713156148537688168) (lf 810742502000967812)) (node (lf 17114325175) (lf 819749696624312364) (lf 17114325175) (lf 17114325175)) (node (lf 68726792233005) (lf 1130481581190922252) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7305649321597894688782) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 8855247882485865283600) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 139649654702126) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192107217) (lf 1044920335634071572) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1140957193) (lf 89620667432988) (lf 9002758795676143108132) (lf 1140957193)) (node (lf 1080961229026328720) (lf 9297942725255005323292) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 778267) (lf 1144014369366638646) (lf 778267) (lf 778267)) (node (lf 1007731) (lf 1130537658029604902) (lf 1007731) (lf 1007731))) (node (node (lf 1237141) (lf 100066497396790) (lf 7231952435987167510576) (lf 1237141)) (node (lf 1515577) (lf 783713200876404766) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 1080976068271931468) (lf 1925315) (lf 1925315)) (node (lf 3162383) (lf 1071965573368102982) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 7674674271766769500168) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1144052856904466556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 918828887755554860) (lf 1630403) (lf 1630403)) (node (lf 139104127393965) (lf 1044920335097200652) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093899) (lf 3391869) (lf 1062927585975828494) (lf 112710479093899)) (node (lf 61026184060943) (lf 9664266256) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 98962489475124) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 1130512368188047382) (lf 7986913395) (lf 7986913395))) (node (node (lf 97316510998665) (lf 86867056287774) (lf 8781478931584518651940) (lf 97316510998665)) (node (lf 64325255864371) (lf 85766739329052) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056395) (lf 1080976068271767616) (lf 2056395) (lf 2056395)) (node (lf 1139548161054572732) (lf 1130533260654116912) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269899) (lf 10939433024) (lf 936845488106897456) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 9297978755151535980574) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15638241445) (lf 6443155540) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 138002668978256) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 9076861008551869251592) (lf 1006706695)) (node (lf 7046897701) (lf 6420178585559972954128) (lf 7046897701) (lf 7046897701)) (node (lf 12027664485213765386246) (lf 9372026947921477763116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 140203773485231) (lf 1130500273023090702) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980976582788) (lf 131954482479139) (lf 7231952420594004721684) (lf 7527046286980976582788)) (node (lf 8781505959783715651750) (lf 1080943082922999824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843385361) (lf 138550545711156) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549813) (lf 891802890870751259) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 107213926957100) (lf 9002947946860493013028) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 8855355975473992138780) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353181) (lf 138546787303488) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 1130531062167699512) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552459926) (lf 1335368) (lf 8707755016679445807160) (lf 999903581552459926)) (node (lf 9224227824150015983770) (lf 9298077834343338311710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6912794663) (lf 698136016694919176) (lf 6912794663) (lf 6912794663)) (node (lf 3522861) (lf 1130538762238869612) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 7674638245168773726220) (lf 11208417415)) (node (lf 15772016811) (lf 774698306382430224) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 1135002771931004974) (lf 44535120437257) (lf 44535120437257)) (node (lf 70926084202577) (lf 85221681659918) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 711647915559436422) (lf 89619862126608) (lf 7674584207470803320854) (lf 711647915559436422)) (node (lf 4362477613) (lf 9371657643955939688476) (lf 4362477613) (lf 4362477613)) (node (lf 12544308438262509879364) (lf 100062001102902) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310323383) (lf 1130504672680280102) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832446984211) (lf 11678277678) (lf 792724802472640550) (lf 47832446984211)) (node (lf 93696104730989123407855654) (lf 1144000075715575836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942181) (lf 17046683720) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 1130531062973005892) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 1597524) (lf 936856483223175236) (lf 303139)) (node (lf 16980091053) (lf 1144001175227203614) (lf 16980091053) (lf 16980091053)) (node (lf 16175145189) (lf 1130512367248523272) (lf 16175145189) (lf 16175145189)) (node (lf 3522871) (lf 6124985639985762959368) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 8560036922513145774088) (lf 1335435)) (node (lf 8412526040113556504708) (lf 131952334995552) (lf 1071986462277091436) (lf 8412526040113556504708)) (node (lf 4362592313) (lf 94563637657644) (lf 4362592313) (lf 4362592313)) (node (lf 132507057873101) (lf 747682759690207244) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42333143965709) (lf 3195253) (lf 9002749776382260445198) (lf 42333143965709)) (node (lf 103915460010125) (lf 100065222246416) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 95663954772014) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507191877809) (lf 1098963531162615828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957261) (lf 774708756708950046) (lf 7305703376888051138596) (lf 5435957261)) (node (lf 1466419) (lf 7527082315773431414812) (lf 1466419) (lf 1466419)) (node (lf 1827037) (lf 1135007169977778230) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 137999850405926) (lf 2056427) (lf 2056427))) (node (node (lf 12416360585) (lf 100066497658934) (lf 8707691961886615994416) (lf 12416360585)) (node (lf 4362543157) (lf 8855220868584682405918) (lf 4362543157) (lf 4362543157)) (node (lf 1597603) (lf 786516) (lf 1597603) (lf 1597603)) (node (lf 3391763) (lf 138001997889606) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 7305793433487435923464) (lf 9463472261)) (node (lf 2617548809) (lf 6641530507245635469328) (lf 2617548809) (lf 2617548809)) (node (lf 46734412161093) (lf 9371864818334892130348) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298240007368015970476) (lf 1071941932861472780) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112709673787525) (lf 3506557) (lf 6493992585651732906004) (lf 112709673787525)) (node (lf 91277957880799342247591950) (lf 918813494458548240) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707800064226900869260) (lf 918833285130944564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880275) (lf 1062934734277804054) (lf 16577880275) (lf 16577880275))) (node (node (lf 792713258540826760) (lf 86867861594142) (lf 7674728330355460833316) (lf 792713258540826760)) (node (lf 64325255864357) (lf 85767678853148) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321749) (lf 704576) (lf 6510321749) (lf 6510321749)) (node (lf 70927023792239) (lf 1130537658700693552) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 103914386137229) (lf 10939531328) (lf 1044931879163985968) (lf 103914386137229)) (node (lf 1548443) (lf 10603724830) (lf 1548443) (lf 1548443)) (node (lf 16443547845) (lf 139646433230932) (lf 16443547845) (lf 16443547845)) (node (lf 3326241) (lf 1130534363923857512) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 639588121490604044) (lf 1543626759)) (node (lf 7046832137) (lf 711647910793822224) (lf 7046832137) (lf 7046832137)) (node (lf 15436669122) (lf 7527091332868290822190) (lf 15436669122) (lf 15436669122)) (node (lf 1080995317913796782) (lf 882783600545136654) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81604190059559036492267526) (lf 878288798419763216) (lf 7305793440084505690132) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 1143993478645809168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078722576) (lf 98962489655348) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023543) (lf 1130517866685792292) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122309) (lf 11544059948) (lf 9003056033251550101540) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 10469769244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523620447) (lf 139646433230912) (lf 8523620447) (lf 8523620447)) (node (lf 70927023743073) (lf 1130534360702631992) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 4362330141) (lf 138551552344136) (lf 936849886153408568) (lf 4362330141)) (node (lf 4362575901) (lf 10603986974) (lf 4362575901) (lf 4362575901)) (node (lf 15638257831) (lf 698140414741495816) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 1130538762775740532) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3211625) (lf 828739305840508940) (lf 1122313)) (node (lf 26941055082509) (lf 9371720687753653223440) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279307) (lf 95663149350958) (lf 7181279307) (lf 7181279307)) (node (lf 62129722695761) (lf 747682760227078164) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 783713206178758790) (lf 783715955829489692) (lf 6789194535126662774806) (lf 783713206178758790)) (node (lf 62126769446957) (lf 7527046286976412385308) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509764628) (lf 12214403126) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896633) (lf 1130512369261789222) (lf 16577896633) (lf 16577896633))) (node (node (lf 10256777031044682629126) (lf 95663954616366) (lf 8707691956389057855526) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 6420241643651337650206) (lf 101717107957927) (lf 101717107957927)) (node (lf 843811) (lf 1135039055815114824) (lf 843811) (lf 843811)) (node (lf 3457285) (lf 1130534361507938372) (lf 3457285) (lf 3457285))) (node (node (lf 1351843) (lf 1335392) (lf 1071964472044535876) (lf 1351843)) (node (lf 4362592311) (lf 95669054717996) (lf 4362592311) (lf 4362592311)) (node (lf 16040960235) (lf 1130531058946473992) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 7674512142180183867400) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 6493992579054663139336) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 16912449571) (lf 8707908152260916215888) (lf 3557138469)) (node (lf 4228309023) (lf 98967589650476) (lf 4228309023) (lf 4228309023)) (node (lf 9224444023324234301610) (lf 1098963530357309448) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79174032212100) (lf 3244397) (lf 1071933685718958092) (lf 79174032212100)) (node (lf 90673421238059478307651620) (lf 95667175669776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1053954476615417994) (lf 918829987938271278) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 70926084153393) (lf 882790749048438804) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 44531361898509) (lf 918841536836894748) (lf 6494001601647080685604) (lf 44531361898509)) (node (lf 62126769446929) (lf 9371720694350722990108) (lf 62126769446929) (lf 62126769446929)) (node (lf 778333) (lf 12214501430) (lf 778333) (lf 778333)) (node (lf 16443580601) (lf 1062940778772611099) (lf 16443580601) (lf 16443580601))) (node (node (lf 12282224791) (lf 107214463828020) (lf 8707908129171172032550) (lf 12282224791)) (node (lf 135801968320663) (lf 774706002963824670) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876163) (lf 138552156323916) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 138001863671876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3293511) (lf 7231916385199915925512) (lf 1089541)) (node (lf 100617059360903) (lf 139648916504672) (lf 100617059360903) (lf 100617059360903)) (node (lf 8657575985) (lf 1144008871808335916) (lf 8657575985) (lf 8657575985)) (node (lf 132507057823949) (lf 1130504670935449612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81000833945388945089052676) (lf 3277175) (lf 7674638246268285353998) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 9664200720) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 7527091336166825705524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1085498367919587536) (lf 747682760361295894) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5436219409) (lf 86865915412510) (lf 9076590807967389319204) (lf 5436219409)) (node (lf 16308936883) (lf 819740898383806492) (lf 16308936883) (lf 16308936883)) (node (lf 1827027) (lf 6443040832) (lf 1827027) (lf 1827027)) (node (lf 114852675792889672658419772) (lf 891809493645049904) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 237595) (lf 13086818368) (lf 8560172052492199690288) (lf 237595)) (node (lf 1515701) (lf 810734799982854174) (lf 1515701) (lf 1515701)) (node (lf 7047258181) (lf 17046683734) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 1071971070926241872) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 8560181037701221892104) (lf 11074117765)) (node (lf 3825524745) (lf 85771570872336) (lf 3825524745) (lf 3825524745)) (node (lf 97926681115941660810297348) (lf 139649520484396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110621361578709332567834670) (lf 1130538755796418572) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112710479093893) (lf 3441023) (lf 8560027921910960783380) (lf 112710479093893)) (node (lf 97318524477583) (lf 9664364560) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395977) (lf 1144013269854912564) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329169461) (lf 747687708499165220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936845489248239752) (lf 1135014319085289502) (lf 7674737337554715590692) (lf 936845489248239752)) (node (lf 93091568025198314593337364) (lf 918820090991411228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369941) (lf 5772050496) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 882806692436803640) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282651873420) (lf 138549404860480) (lf 7305793459875714990136) (lf 990895282651873420)) (node (lf 2056383) (lf 1134993975837982750) (lf 2056383) (lf 2056383)) (node (lf 7986815079) (lf 1135039055815114848) (lf 7986815079) (lf 7986815079)) (node (lf 3424553) (lf 127553751744616) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 7305649320498383061004) (lf 9597689991)) (node (lf 1400875) (lf 8855148803294062952464) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 9371765740242601426990) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946281) (lf 1130517865209397262) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387275) (lf 107212047908880) (lf 1071938083765469204) (lf 96216999387275)) (node (lf 62125695688749) (lf 711654507326717980) (lf 62125695688749) (lf 62125695688749)) (node (lf 131955422757008) (lf 9298239976024551850036) (lf 131955422757008) (lf 131955422757008)) (node (lf 13798700558169410289718) (lf 1071946881670430756) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10537312389) (lf 94564442988588) (lf 1071946879858491428) (lf 10537312389)) (node (lf 31339772698647) (lf 1080949679992766492) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587295) (lf 112156629106760) (lf 17114587295) (lf 17114587295)) (node (lf 70926889394241) (lf 138001058365496) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 4362313745) (lf 13691805772) (lf 1062950675720011832) (lf 4362313745)) (node (lf 4094009373) (lf 1134993975838146590) (lf 4094009373) (lf 4094009373)) (node (lf 16577781927) (lf 792718755695558664) (lf 16577781927) (lf 16577781927)) (node (lf 3473717) (lf 7674476113383164837896) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 8707601867903835865096) (lf 1335429)) (node (lf 125906229502117) (lf 17047249022) (lf 9076861048134287851600) (lf 125906229502117)) (node (lf 8523341855) (lf 9297969755648862617644) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930605) (lf 85221279006728) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3285391) (lf 6493992582353198022670) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 9371729694952907980816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 11677728814) (lf 44535388921869) (lf 44535388921869)) (node (lf 111225898279995991998988336) (lf 936833944576983060) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3288473615) (lf 89620667334684) (lf 7674593222366639472676) (lf 3288473615)) (node (lf 132503030833297) (lf 783712102706954268) (lf 132503030833297) (lf 132503030833297)) (node (lf 761883) (lf 138550679928886) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 1071947981182058534) (lf 2056315) (lf 2056315))) (node (node (lf 819742003734659206) (lf 98962489499700) (lf 9076861025044543668262) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 9297933719155262193694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892547) (lf 1135019264605585484) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 1130531063107223622) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3440973) (lf 792708309798223880) (lf 4630585349)) (node (lf 819750800901554310) (lf 1144046259834699888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 614467) (lf 1144008871808401452) (lf 614467) (lf 614467)) (node (lf 132507057627309) (lf 1130512367516958732) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95117487743115) (lf 3187075) (lf 828740405352136718) (lf 95117487743115)) (node (lf 1433647) (lf 1134986279256588304) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 918833285130879028) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085498367650955440) (lf 828747553654112278) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 97316511015049) (lf 10940039198) (lf 7674674287159932289060) (lf 97316511015049)) (node (lf 1482805) (lf 819740900531290140) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 112155823800384) (lf 1728715) (lf 1728715)) (node (lf 139104664527069) (lf 1044931880975925296) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286299) (lf 1335360) (lf 8560226095687728234544) (lf 1286299)) (node (lf 516139) (lf 819741997895434270) (lf 516139) (lf 516139)) (node (lf 15906709733) (lf 138554572243056) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 1107999867945271376) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 8707908112678497615880) (lf 13221798021)) (node (lf 3288637449) (lf 9297861653864642740240) (lf 3288637449) (lf 3288637449)) (node (lf 125357547602052) (lf 1135001672419639340) (lf 125357547602052) (lf 125357547602052)) (node (lf 140203907735783) (lf 747682759824424974) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046280383705464964) (lf 3211649) (lf 8707610881700160389140) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 138548129792016) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418129) (lf 12080300084) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662517) (lf 828752495148040219) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 94562295316515) (lf 8560226089090658467876) (lf 12013707411)) (node (lf 103916265447589) (lf 112160655638556) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389369885) (lf 139646433132608) (lf 8389369885) (lf 8389369885)) (node (lf 1148555360443678910) (lf 936849887965347896) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 86441664369572064459407374) (lf 139646432993344) (lf 9076680890955053170744) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 918821191039942686) (lf 1400987) (lf 1400987)) (node (lf 7449927751) (lf 138002668584987) (lf 7449927751) (lf 7449927751)) (node (lf 3440941) (lf 1099008061853302892) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 7674593209172499939340) (lf 10134610055)) (node (lf 11611234443) (lf 774698305040252944) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 95663283503150) (lf 44535120453641) (lf 44535120453641)) (node (lf 70926084202601) (lf 1130533258372415502) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 96217938911371) (lf 10939924496) (lf 6789140491931134230550) (lf 96217938911371)) (node (lf 35737416622097) (lf 711654509474201628) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 12214337590) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 792724804284579878) (lf 17114783927) (lf 17114783927))) (node (node (lf 810733704834072708) (lf 1144008874291871788) (lf 8560081975002093977638) (lf 810733704834072708)) (node (lf 65424633258023) (lf 1144000075715493916) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695248) (lf 786504) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3187075) (lf 936856485035114564) (lf 3187075) (lf 3187075))) (node (node (lf 1297071879068286992) (lf 112156629106755) (lf 8560181070686570725444) (lf 1297071879068286992)) (node (lf 12685058205) (lf 1144001175227121694) (lf 12685058205) (lf 12685058205)) (node (lf 7584161865) (lf 882790748243132424) (lf 7584161865) (lf 7584161865)) (node (lf 3408183) (lf 6789041405042750504968) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 6789149491433807593480) (lf 1335431)) (node (lf 1026919682631049378) (lf 138551552344148) (lf 9076861061328427384936) (lf 1026919682631049378)) (node (lf 12819226783) (lf 9371765739143089799212) (lf 12819226783) (lf 12819226783)) (node (lf 110016824881924623630630956) (lf 698139315498287116) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3457393) (lf 7674584203072756809742) (lf 1155085)) (node (lf 130304007577765) (lf 9371756716550672252944) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 95663283666990) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 1130531059751780372) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26939175837705) (lf 107212853477404) (lf 747687706687225892) (lf 26939175837705)) (node (lf 1080961229026328720) (lf 9371729701549977747484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 680011) (lf 100062001283126) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 1107976778201088038) (lf 2072827) (lf 2072827))) (node (node (lf 12416376969) (lf 12214362166) (lf 7305739412282139934768) (lf 12416376969)) (node (lf 35737953558581) (lf 7527055295275178770462) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925283) (lf 1135019264605683788) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 1130534361642156102) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 8560117987306438590472) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 5829873768000938803216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 918828888426643500) (lf 1663171) (lf 1663171)) (node (lf 9298240007368016167116) (lf 1130531059214909452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835723) (lf 3416479) (lf 1071934785230585870) (lf 112711552835723)) (node (lf 61026049777679) (lf 1080943082922901520) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 1080962874132135988) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 1130517865746268182) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 107212987596830) (lf 9076626836764408348708) (lf 114908697043081)) (node (lf 29140480991253) (lf 918820090991345692) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663131) (lf 1135019264605519936) (lf 1663131) (lf 1663131)) (node (lf 1139548160517701820) (lf 1071953478740197424) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1286173) (lf 5637693504) (lf 8707908134668730171440) (lf 1286173)) (node (lf 1564861) (lf 9371765731446508404766) (lf 1564861) (lf 1564861)) (node (lf 16443613413) (lf 138546787303508) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 1062977065811017832) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1062924287440945160) (lf 1543577607)) (node (lf 7046733833) (lf 6641539514444890226704) (lf 7046733833) (lf 7046733833)) (node (lf 12027736542807803314182) (lf 98967723868206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203773452463) (lf 828747553117241358) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 734172510832263184) (lf 7305739396888977145876) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1134986279256752144) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192721) (lf 139650057355316) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443547829) (lf 891802896575283236) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 918828887084204067) (lf 9076734923155465437220) (lf 1220629)) (node (lf 6936804533563976614036) (lf 9371864809538799108124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 138553297830044) (lf 139646433148992) (lf 138553297830044) (lf 138553297830044)) (node (lf 70927023841393) (lf 1062950677531951160) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 999903581552459918) (lf 1597512) (lf 891813889879621688) (lf 999903581552459918)) (node (lf 1548349) (lf 9371864810638310735902) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 1130481580922486792) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 129750962896923) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 792710508821479436) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 774698307187736592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1144009971319963694) (lf 57729259970569) (lf 57729259970569)) (node (lf 70926084202545) (lf 137998239793166) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 783705509597364358) (lf 734173611149213724) (lf 8560027923010472411158) (lf 783705509597364358)) (node (lf 3288702993) (lf 6420241642551826022428) (lf 3288702993) (lf 3288702993)) (node (lf 12544200348022960848916) (lf 1080963973643763766) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1144050111280365750) (lf 882796796832153638) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 47832447049751) (lf 13087653934) (lf 7231952430489609371686) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 9298239962830412316700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 827459) (lf 131948912230472) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 1062957274601717828) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 704547) (lf 1044942874280263748) (lf 319523)) (node (lf 16980091037) (lf 9298239963929923944478) (lf 16980091037) (lf 16980091037)) (node (lf 131957033582820) (lf 936833943771676680) (lf 131957033582820) (lf 131957033582820)) (node (lf 3211577) (lf 6789068426640514777096) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597579) (lf 3162439) (lf 8707610875103090622472) (lf 1597579)) (node (lf 1368103) (lf 131954482479200) (lf 9076897092324469669996) (lf 1368103)) (node (lf 8657575999) (lf 94563771875372) (lf 8657575999) (lf 8657575999)) (node (lf 132507057873069) (lf 1130494775330652172) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42334217707533) (lf 3277173) (lf 738668412804562958) (lf 42334217707533)) (node (lf 130304812884133) (lf 819734303461523472) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 1080959575597514798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057856721) (lf 1130538756333289492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44533509398541) (lf 774706001822973982) (lf 7674638258362913259556) (lf 44533509398541)) (node (lf 3691421747) (lf 98966515908636) (lf 3691421747) (lf 3691421747)) (node (lf 1810643) (lf 1144014369366736950) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 828759098861748272) (lf 2072701) (lf 2072701))) (node (node (lf 1220745) (lf 100062001127478) (lf 9002839867066505691184) (lf 1220745)) (node (lf 1405158271937331252) (lf 810734798640676894) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8929278100447367282850) (lf 16912449620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 1044949473161969744) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 7674728314962298044424) (lf 10000343173)) (node (lf 7046750245) (lf 6715317483540607893520) (lf 7046750245) (lf 7046750245)) (node (lf 55531042086981) (lf 11543412780) (lf 55531042086981) (lf 55531042086981)) (node (lf 9298226494919463764140) (lf 1130534357749841932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95118293082253) (lf 3539325) (lf 6789140490831622602772) (lf 95118293082253)) (node (lf 91277957943850287122169870) (lf 918813495263854608) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 12080185396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 1130533258909286422) (lf 16577880243) (lf 16577880243))) (node (node (lf 936828446616682632) (lf 107212987695134) (lf 8560172045895129923620) (lf 936828446616682632)) (node (lf 64325255864341) (lf 85768349941788) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321741) (lf 786496) (lf 6510321741) (lf 6510321741)) (node (lf 69826975227999) (lf 1107982275759226928) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 121506572181645) (lf 6442999872) (lf 8781713125362212110384) (lf 121506572181645)) (node (lf 2056381) (lf 86867056263198) (lf 2056381) (lf 2056381)) (node (lf 16443547813) (lf 1144052852273938516) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 1099005862830047336) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 6051207673089068548108) (lf 2617368583)) (node (lf 7046897673) (lf 7526983229984559317008) (lf 7046897673) (lf 7046897673)) (node (lf 13356253318) (lf 100067235512366) (lf 13356253318) (lf 13356253318)) (node (lf 1144046262788374702) (lf 1130511268139532302) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9961376916589078724614) (lf 774708755769425936) (lf 7674728321559367811092) (lf 9961376916589078724614)) (node (lf 1450033) (lf 9298239956233342550032) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 1080962874132316212) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826975260759) (lf 1044925283906158628) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10182836931262867980292) (lf 11543273516) (lf 9076843009546522525732) (lf 10182836931262867980292)) (node (lf 9002857884217955877012) (lf 131951865233436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338079) (lf 1135039055815114816) (lf 6510338079) (lf 6510338079)) (node (lf 70927023743041) (lf 1130537659237564472) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6509813789) (lf 139651063988296) (lf 8707908139066776682552) (lf 6509813789)) (node (lf 8389140541) (lf 131951999451166) (lf 8389140541) (lf 8389140541)) (node (lf 16577847527) (lf 1130485978969063432) (lf 16577847527) (lf 16577847527)) (node (lf 3506479) (lf 138005084897396) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4899086345) (lf 3228009) (lf 8560172032700990390284) (lf 4899086345)) (node (lf 59926672416805) (lf 6715398548333900709904) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167996939) (lf 1080959575597318190) (lf 5167996939) (lf 5167996939)) (node (lf 62129722695729) (lf 1130494775867523092) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 810737553593761820) (lf 8560081966206000955414) (lf 1187857)) (node (lf 62125695672337) (lf 94568469331996) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426780905495) (lf 1144014369366540342) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023657) (lf 936839992360697894) (lf 2023657) (lf 2023657))) (node (node (lf 10256777044238822162438) (lf 1135002774548742190) (lf 828753599491670054) (lf 10256777044238822162438)) (node (lf 105015777091751) (lf 6715389548831227346974) (lf 105015777091751) (lf 105015777091751)) (node (lf 106994141370981130044981282) (lf 1144046255204073544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 1098986071620747332) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 786499) (lf 8560226107782356140102) (lf 1368227)) (node (lf 4362592303) (lf 783720899605282860) (lf 4362592303) (lf 4362592303)) (node (lf 15906726091) (lf 1062934733338279944) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 8559955857719852957704) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p35959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc382915722aa174c27f836b26161ad440d53538b5e17f4349863a81b3036400353518f1220144148455885a11529a7c5930cb94c3627f836b2619115e8a7927f08ad4d360ff926288af115c805914f0e16066487a9147198744bc37f8705033e455c8aa835d218a13fc19f8cc2a69710cc2275349a5a64d1e0708799104515de2c1865c896f10cc02484b68aeb15dc2ba857109fe4c2c1b5881b904e206c37353458dfe1c148ac915722aa1cf435a86e4a68717ec30c52278bf6489a9a0c2c725114cfe2c78591004912de25b844c88c710d42ec8462a67b454c99dc5cf25a54ce6374859e88af453c22b932b0b5e091c12c910f223e22ae2ee86a10bed22a640288aa90e322c4438857e9037217c45447798ef2206a99bc8af1145115e93f8456a2a31cf43234457a2a2451c22b85dd221e091c995445780b610b437f870b22b2455c89785d3048e0964887911f03fe08cc99082af22a6115c2fd8669104e192442f8890a66b022c09580f6a66717f431d533185661922997c38304694cb62fe865ca6571c2c897532788664c9a994c6930cb94b2613a83d4902b4b2440a41bd837a05ba993c04d089d4c962ee928ca64707fc11a532185924a2298dd31b201601ac8878249034644ba98fc41b263b159c0ea466180120064330531b8212425c038824b221d4c669328820a627209c98985f0a62f14a425c53158b26198a989c85f11014ae621a92b8a62301e493446b78d6e16f42cf530da6164c340bf530f8b7a4aea22cc4330cc105f6216845902fa4c369818824a617174c27f8458a61317941c8c06d08c50e3e1c783c107214c1e01e812925d14c163a886628f3322943cc445d886a1172981c88f0f450d86039846086bb0d841dc835ca4c701e49314c03a60232e41f48c02a6030f7c1ec83db181d4bfe291851d082a1d4297ec6ef25154bee2e385a50d6a17c443d88af11461b92320c1fd008e085231ec6410b0618f297cc7110a96027c253861505164bde45d87d191321f423eac8110fa94bd613482bea5e7170410e52f18116032a11bc413082e08da977c41107114bb626b84cf1b0548b615f871324594b9604f8b528f9b4b943e652eb811603da974c08b019d4b9e92583d50d7e0cb28d9d1b12366199c8d752e5916e2312401c8cd076a204440152e386ee231c3f8c8ad0fe1114621985bd08a1071e0d781c6a5c3022c06652df836a06bc06652dd9162227296dc08b01e94b66100826f00494b5e00b859ea5ab1754969c42d08ad4b46216806508b14b3e447889ea59b0c8c1ea52cb83fe178c2cf415382a613c2964c8b10f0d20f642f883ca58f4abc41b52c5903e4b0e4578784a583005400d80f4a57f13d495ec8b9108722b442152bb88664ae6021844ea56f073452e52b58b3e1c6c35e8538a5670ffc214472787be1c9a958c5410e4911162158444a55f22bc40f52ad8a4a14dc25d47278e221c9a955c1150246048483a47258e221c9235cc71b0d714aa621585a708e6111235cc6b90a7103562b3841b0ea50346068800b01a91f0620987c0894f0fa430a872a83ab06c40ea44a18942142c25352a78a7a15ba44ac54b0c1a2252952d2a51aba35643ab8d5aa54b4a946e4875b1b8d4a963af87651b951cde2a88736a5471c5c39a87370d6e16dc2cf52a183fa01042df835304354a7e026844a8ee7001c3b9877088cb01dc232529d8e321ba43a885270d814a6e914886088cb10d42f28464a53310643aa52978b66112294ac5b50bed4a4e0ff8232a51b07fc9465291858e4a3e0ff85e904654a361c08234a517105492d528983fe1774119528786460e2a3aac7190ea939ce0ff822e914310cc0fe804f0049222e457888a8ef31de44504e719ce639c429c52858b82013c226528390be206a940c6a5063149fe2ed926aa4fb009404ac1b5012949ee16282c307a9117e21a845ea4f317a416a52778b7618ea93ac5fd0cb149ce38c82370bc6179c3aa52718bce08d2937c1ff046d49b613682d8a4d710d42325269886a17a42324887902e1e3e452878e8f3f223c3cf47eb914a221a3c1c7830fd5499e38b8736a4cb22c440a52638bd208d2930c887114a205a92fc8611097230c425525d916e1f32428c84b118622ca427c86b10a11dee3bd884e912f06bc44b52258aa64892913c57f244e204a44bc555112d496e38c874ea4b32054458887ca4af06c40da80f4912f0fdc0e3468f912e1a3a92ac7e5115a22e2929c26d05a949462c685930cb123062c085830cb1225e46088c311251dfe3bf8896a47f0f9c91f524fa45222ca926c0c7038d492e100820307a9492613682a8a48f1c5c1fa86350e7148be1fe922e8f5322dc3d45245a47210a20ebc0f103ad1f8e45b87e2a48710dc21c853891d323ac4748024a48313bc282523f8a9e183c395523d864648ee13683ed07a948e645a8808a46f0fbc91ac169038948ce1f68319055148c615f83b306ed48be18f83768f8306c40c381d48cc316f4227465f915e1f0207dc65f0b16198207cc0f9002603ea437c8cd0852203e3c1880e8edf1dbc437857ea45b1d2446487dd91321f723ebc8c30fad05360a68024a45706c40eb48958d1e1cac44a88b5916e22d23d9c8c30f651ede43587b6a453230c4605227915e21ba912c1af01920fcc0e347818f021eba0e2c1af0389488e30383cf0a71) (ReplayFast.packedGroup 6 0x21ae0ff927290d31c74911438188660e02227c5d7089d217e33693268d6f10cc35b485b885a4c2a253c711094d21662a9924c8e5b1c44396420b83ea082a0ddc1a70375110e215844290af0e5c91741cf8352073a112c1f70449075e20b81d68e8b1c4c3a2474b8e261d2a3a3c7130e8d1d0e389874290231c4491f47298e221ca222dc42d08b51cae388872a8e931c4c3a447f590221fd23d8c8110f61211e4358868906721ac423480590d620ca3dec8050f791e2640287888eef217c3bb482790be209a3c9c85f0f2500ee44c803a9063226441847c991321f223f2c8ad0fc91f1e45687c68f3b22dc3ce4775916e1dd20a5c8b7029520b645b882c8ff7230c3fd47ed91861fb23ddc88f0f7520ee452883a8f1b22c43c6457f90f215fa42ac8770afd1ffe439857e8a37216428d47fd90b6146a3fdc8550a351e7642b851a876b1ff41da477d8ffe0ed23bac7fb0769052e3ce814a80771df401d40078eea001a3bbc777000d43162f0845ca12f018499d4361886a0d8221cc1fd25e5054e21c8152a017019496a47378e2e1cda76ec433253d3b6e03b845e998710cc94b49f780ea4a32457c5dd252905560d981548d831c6c3604277840209da3a6c7190e991d4638c87508ea71c643a9423183fe08c2243c437090d07060d781c0838706bc0e141c9835e072210ec1fd0439086e0fe821a842f07f410b421983fa0862225c4330895181e38e86068e6b1c5c39a47338e2e1cca398c7170e610cb6101832c89e310e4278421583fa08520e9c1b103a507660d881d883a306c40e847398e2e1ce2226c433089911262198448846b01d411a48a980ea4c92453c0712681035638c80d4914710cc942489f8aa2491a2b9c06100ca42321c0c4b1089903661e483c3071501fe03f819901b10ab60c08024854f15cc3244237854e0eec156407f80fe036411b806b21ea018c934914680ff036411b806b24d201fa11bc2370701217633385f08fef146c1da87f710b90e061c0910e910b17849354875886a4c22412d31925a512de2dc84b69003104491e4381870244ba3d7c7af076a1fde43588008f8b01ac37247a5900a1f1203fc07f033e03623d1c1b9014d05fe35a84ff06e205fa3cac12f01e908de0d180d880ff03640d1807e8467208c3cc80e280ff44bc862807f228e172406c823308d244f4987915506ba0cfc0cc90f502921e8c8ab879501b2066487a80431db601ac2f38087046e04bc84b822f039a2e923d1c6b506d613fc0bfc17f0dce22a43d247958492443a119c0d90466066487a423583fe0e1c9384233a25e43148a380d9029208d48ab8381221e01ac11982368703092403f4233a28e179c1194235885a4c32119c1ff046a08cc1b182c7110a425c41281cd111e1e8c0bd4237a25e01fc12d911e845f07fc11b81d081b301fc805825f225e036402d8795228d036603f900b0496443c98880d882fb0abc07040d980fe402c8a384710496443c0ff825f225e1fdc88f80d9070201d40c9822f218a0b1c442802b02fa425a40fc1ff0706179c11840d981b243d23b8c1ff046a08cc1be927a81b3402c03f825f225e03640d090c481b301fc80591470496443c01580d900e2425c40f877122ad207e03f900b08e213fc43a8cc28ee301fc80584710496443c0ff825f225e1fdc88f83830bce08c4442817d903e22bc3c2935081b3402c0a4802b00fe451c23885c9085a092c88781ff04be44bc3fb911f0dca455c98584ff1042207c412817d116222bc44787710f0a1e8c040817f06c608bc163909713ee0362372c1ff0dc9210645b88408d731ae40a98538913b13cc223c42b088d226e2e492d2910b0b2499e4875a63601fa3a7c1ff0e9d1fde805825d00fd1e5602c879503fe443a3cac05900ae443c87a874f8702498a372c5e7265d17e6961879480ff01fc385914e88c301dc93f4391886a0e4203fc07f229e176c21a839108c24d548874461a29e01fc2ed8457886a01e4230407fa29e01fc995444f8d3617da03fc07f089e402c035910f00d243d41b391470baa014c216914f0dfe1c148ab915509fe1ad437388a7111e209422d444f80fe002400c914708ae453c235913d0b66113a1cfc8b1110901fe8a7870b225e451c8a786ff0e0a455c8aa85d30d6a01fc805839f223e067c862835d067e1d3c89e86cb113622bc45185f90bba175c887915306d24d122fcc70522aa0cfc8a386ff22ae174c21687f7221e01941b481f70dfe455c38291550d6a16ac365889f1136223c45788750f86228c2bf8225268a1b942fc82af22a61cec34d865a8fef45648ab81ff264208d48a9928b0e7a335a1cfd14f22b2108c120910f0bba453c37f91570e0a455435a81ff046a067c1b190c5067e0e7c365913d0e9f16cc95d46cb8b5613cc365439fa29e1c148aa819f218a0cfc44e88b10fee0e7a03fd155225e115c8a7846b227a16cc40d90c506ba0cfc12c911f048e443c2ee915922ae115c8a78edd26424a248a982c50bee1cf43a7830d00fe2a5a9acc0e126af22bc3ca488d914a2232993c2810b5212749a1481b8b664c9a3fcc8c30ff20ed222bd14f08ae206c3858079221e01b49aad00b048e44ba40dd14f08ae1c2c40d535182120202661c02b26a2020240dd147103601a466190f49037451c805912f103601d4123910e903744bc216805321ea)) (q (ReplayFast.packedGroup 6 0x49cc90d806b225e42cc89d920300c2425c410882324ca1e6441d9143210602248a4920f020e038415792892526485c2c08671046613648fc8489008611328a4d1432106017c8c7806b225e42cc09d819920ce441408192b6a28b1a942fb514380be463c035803d026a021a89fc5c1043144ee02f918f19fb17a4035926a8f430a5410c41f38082085202fc05f043e068c8f28199220a0e3c1b38cfc80bf017c89d916480bf067c872913f23f200dc21581f3241e04ec0d191e5225e42cc02f81f70082021c0cc806d220a480c0a48367039a11a40bd92170f4216d43b9821901120a54841513fa27645942e092ba83e7087c89790b3227e485c91081f3034647940cc9105071e04442128367153107ce910819f21ca44bc85980ff026a420c2b6870b23ca10940f98489092e05fc8fc513f834609248f2513d8cca17c2897c067025e021c0209165225e485c453918f227708ec88f512f84aa447e0d191e4a21f010c04344c382d20fbc2a981c4897b12f429084c2a21b0b442f1926ea2170b443cf417b829205ea87bc5a721eb422c11950f38d9a167a875c035092e43aa878c7d10ef943ae26c8839106e49949578570a187018484b82b5268d43061918356a173179c949509d84ea167a84ac87d0be1424e98992d2a11b1814046827681c70174071505f8466125c82f508ba4b217c2844c5d726592c6e58d8232910f16a40448035050202a4443844481c707340715069892a4aa2832d2a920bf2c6c26c4cbf806e044404484970f4532b61dd81c69743168c33e85f082e705cc3b948b1883622662b3922a8f374b1c26c4233806a22c2117c5ab088d05fe02185b30899001e003817f033e068c1179089212208cc09a908f08421e6c84c870506ba427419f8cac8f37424412d908e846708bc0bf8007007a3304846819f03464244124909921224224382835d213a0cfc65f422f8346067c91f817f000e066444c879b01fe04d45d08233045e1c14911835d217232fa119c06120be4194884915304664462832c1cd179607442098cfd0736348a5d0d0f3218644b40e6913f045e1c141ae914d067e2e8244cc1a3007a41940358cc1026a2264911906783a2104c20b8e72a0cb068c3cd8135006108ce80582b10465417e87790eb048243b244cd0ef21ee096c876479ba25e01fa0bfc007033201fc44c819f034648fc456913d251a073482f817f045e1c141ae8ba5073a2ef20bfc1a3033e48fc456879b026a1c1445686ff251a44f402e817ea0bf44b4233912a8f374a3489e81cd0222067c53081d103a60edc28e8acb038a1e6a0bfd13f08ce43048a2910b228605242e9817e9133001c01e807f1132417c917910ea0bf01b493f9269213242340d182492121416e646817718bd330603580869133067c44c422f80d617741174899800e00f491781a3261e0d7491f807f223e044444c808300d644342369149218d2266987819900fe48fc0d1835d223e41a40e6811122b2074c00381d10a4e0f040aa84130ace10cc01e92bb089616142c485810dee009411780b1221a11b456484ff22bd225619481548f372a9c0f8c1eb148d00c644a91312212091488c4007833201fc003819f034600c491f81f120b6424c8459089212242543cd90990e0a42741ae833f09e63302412c55303851e6e031882483e301fc0cc8007033e00c444c923f03e2275455a89d7010a020c93841f1a0be43cc878924d011200d424b8061014e1e2c3c792af102e15c2018c899006243d491e913c806348fc946805d20ce119c83290c1011200c40dc81cd01be1e5c3cd878d0f76029c26381f0a0cf017489d906724c600d424b8089039a029c93e878aa51b43cc23390f0904b00d445885c9104949ce035888e963720ec40b40078086001c939905b033e068c9879089212242741ae81b9067e2c6c0e1855308954a161d2838ea4fb4d5c06f5273800e010c219819900fe067c0d1930f11320d7455a89d5197e020c85c9271a1f2488e0e68bcaa1f3074c2939222a17342e4877833f21f14936926905ea4c7419c0dc90c2a49b06e485c524790f617c291fc06d08bd48f6036927e800f010c003922f8b664d2a911c1d103a60f041e1852902aa49f28abc56703b1001e0cc807f22ae01b40358007221d455e021807f010e050c8ab9099221e068c9349091049242328abc19900fe117c0cf81a3261e447c1ae800720d207348ab9159a44611b486191592299488e8ae90c722b30cfc5d2515783a20b142098e72858707fc02184332576112c2c0929326460b14161838d065200948aac48301293b6676b8ed90a7141a687b846d21e5001e0d1911f033e4434216846d00c243dc8349111218e0d9c0a481cd011200c40fb817b2606001a8a4d15d067e2a4a886d149223e09248865153839a43ba2b8c4450ae24b4a8a7c5af228f1a4c2fb513fa21a44b4120911ca27b42542339092915b22b48a48473227544be0888ab4a23f44c4236912ca21f42642369094a1eb426423990929187172434492d3116f4b1c26e48b1892e4aa2456c46d08ce44fa452c0ad004907ce04481b90062029c0f987bb0f212266088811d20b5225644a91210482444244ac24904b6441a447c2c90f3f178c949415f82be1e7c00346b9a4861ae243cc06724d521de3888894845f06c4117457580c615d2439c3e925f1) (q (ReplayFast.packedGroup 6 0x486e0ad81baa42f03b416c520f9182419a901c5dd046147e641887aca3cb213c46551c1817e071a8c7c04b042945962da8216a2bf085c10a858100124a4a8acc5b522a7010410c41bf808a05bc0d781bf0a710536037814c8fef13bc3fb514d829e0cb2886c0712219452627784f4a25f0afc3ee877ca21701cc442422f89e608ba882c071221506f602281bd02de492c45250e58ff21f2c14550558b1a4d3a52ec6990bed017e052918f00be415452e824723c942ce0238218a10716fc10b50678bae17da7eac5b30bed29763859217014a463c02f824b20a912062e08a5c88ab012c24040a588aa485c8a4805f20aa029412c91c08aef1aec196445580be4154052825d238106f602281bc86ff012c2df835504350df642685008527012422540a5814a178c02f90551faa3f4c16492930462004c00482930d36485c12f825723ca45941bf837d22a60f5414882778c0a09da149c0a50592178c2bb80a50592178c94980090462017c82a8fd51fa60a4c90b825f04ae47948b2837f06fa4412149c05f20aa02947ea8fd30e16479412991650432086c149829106460f5420a80fa82e74b4c22a80df0afa05ca52ec04f2695227616393348ffb16cc1c04771809a11621c0c049070117e625188310ff912062da835104350b2e2ed836085331204303417d8bb617da071c3230719029690d805f20aa3f547e980e30012009c0be92170bf20b2c8418049008e01148fc916521ca08f412782530b5a463c8e091e50bba229c3b890b30532015444e920f021a02043c39265088e13cc052489d82721a9418d45f980120034005805f20aa17e48e08a5d23f211d444e86a5241d297602f905511421c2c8b2825323c9227602f905508d6480c2ed870b0bee47942da825322c917e602f85f920a90b2e0be921700be415416591c10bf309648a442cb82fa485c013800900be41548a6805f20aa229c94490b3055e0154044810101024d643c2417d804e0024005805f20aa092c12e8257231e47048b2804f0096011c8fc90e5210611dc0be920300be415414e85f9241e42cc163813301ed05f62d3805f20aa11dc12b916504ba470412f91e50496463c7ea8fd3225e17a4859877100aa0404149834f0102085c3c385bf24ca227490f40e3a436017c82a8fd51fa6038c841817d0596459452e92170496097c12e8471231e47948e0915924052976165916500be41547ea8fd30e16479412c82472382463c83388af00f21a94901846f241d0b2e02f905504ae094c8a4921682fb017c82a80291faa3f4c165920314ba42cc02a810101021e1c3c2878d26ae05f490b824b04be097412b918f23ca47048b2915980f217a43b8915385260d3c10a417d80be4154080808900aa454c8b2823d231e01e40be9288a2a7176c02f905500523f547e985b5043209e40548489089a47e424b920f0bee1a948e08243231e01e48334a5d80be4154897921714ba4704453914da31e091c8a4c70b23c944be039805f20aa092c12e918f25224702165c05f20aa3f547e9829d241e17e485982cb242e092c12f825d04ae463c8f291c122ca01c41638e7325260df41bf8581220b086c10c834f05220f52165c05f20aa3f547e98a5d238204cc453918f047a091c8b291e50b6a086c10c829305220d2c1ea82cb2501297602f90551faa3f4c121824f231e459403890668bf300a408082c4853b173c02d80290232042688f92d281c7486c02f90551faa3f4c14e916504ae08f41278253005a485c8c791c123ca229c2ee90b301c60a643b88079240617e408482c48bf3017c82a846f08d644ba162c0552291038e02f9055053a459411e918f049e470412b9217114e42cc02a825323ca22a4882802d243645342d991f9021207348a982af058a074452e8139241e11d407185f90101297602f905504ae485c2d991f904a6479411e918f14a6081c52b83a1269a480c2358a5ca29b177490d9153229a0e94991515380be415445390b302124a2403c92032166017c82a8055062204e4907846f2291453690d88a7216601e4901805f20aa22a488285dd055e4514907810d08de425c411879901c50a7602f905522a6479414e918f0496090c8a6515380be415412c825f229b470490b829500b90a7602f90551faa3f4c14e91c104ba485c2da83a704350a7614e8295043219042c0858306961dc493d8013046209dc1bf83d4a293425c88fd2c501010a761a7829c80bf017c88f40a58e0a487a02fc05f23820294120918e814b017c8e080a504b6485a8a1c5bf0435029602f91c11faa3f4c052824d22c91eee191841107191e462c0926a81bb0fb492440a5808201ac833405d8b6a0862019c1cd011209f4019805d037202943c5879126ae1eec06e82e903dd0a7614e8214a25f483c8fc85b30701419e2ee85b505874c8c949821b100208620fac5c10435057e1e182a880bf44bc859805f231e01ac161813b010e00f48418089008245940fa910f23f210ac013819f21ca068c0cc91e5220a0cec0dc805d0292057a161c05f231e01ac89790b3241e0b0c0438043007a06648fc84bd210644148338497020e44ee0e68a5e8587017c8c7912f216644ec035819f21ca03fc09a9083058647e42398467197e485c901878b251211849ab82af01c64412161c05f231e01ac897819903460b0a89dc05f231e) (ReplayFast.packedGroup 6 0x9441268dfb1bd64fc62ee85b30dca167c38386c092b34fbc6e88281077a0f3c15485370a4a13044ac8deea7df0ef41e782a912420f144a582d90a6e1494021804109824f7c9f7813127da30c29f7c1b503620f3c1e2894b01ea0b62604c4f3068230224b4c969009e010c6f049699bde0104769494b929625a49f793f0a7e73b4c2358ed6a7e337849f3825d2526177476f53ef92d2252c9f3824f04a24a4c2ee8dfa92d3252c4b48e1b04a208e471a92891c394f860da81b127c125a629285371242010c26083bd079e0aa44a593df008625a44ac8ed292d3010c1288239186212747b992891ded256e0dc8afc9297149429b81b503662284260892100820ef41e782a9129637441218e1d2526177412e8e3492970a044a58959893a30c24a5cdef04863bdc94985dd04ba3dca490c3bd079e0aa44b5895b077a0f3c15481b3078a06d44ac93df12960b540ff8025035e23ec0d8892103be25a24b0c24f1bfd252e9ef894b036a06c407e81b3036a4fac0ff8960a7bf4fbc9ef8e38a7df09f41408ee2a7d74fac15a82b11e1d4fae29b852d0a4a14cc72782b31ce14fa60da81b101f925664ad83bd079e0aa429b81b3078a14940da81b11e66388479b8ecb12b20a0c2608433004a07fc16a8eef12960adc07e8e5292b70ef41e782a90a6e06cc29281b512b63ccc71093eb1d960a0c4ac93e9098125667658283036606d44ac849d1e4610cc012858908994fae1de83cf055225ae0d981b527d5256e4b583bd079e0aa40d981b512b609fc1408e1b27d708640fe85870049256e1de83cf05524faa4acc1b3036a25644ad8024a7db4fb424c84951c514fb6718849d1edd4fae0d981b512ba25864b08024a7d310cc4ae8024a7cf4f9c11c824f1bc54f9e76382431bc14f8e9f18251048a3b1a9f1cedf04723c0a9eec13124ad25ae1de83cf055206cc0da8e3912d600940fe8ee304fa25724b5c3bd079e0aa44b58f0927ba08e477153e1826203ca4b5c537036614940da81ff004a10cc2c384c112d638e49f082191dc54f862198f770b0e178c13e895b092e3e8c1288a5d1f6d25ae2928537086613049f0827f12b64f8c4b593e584a238d24b5c5250a6e10cc260827f12b64f8c71484951c621a644b586811c914f8e13f8433093a12647b782511ee61a644b586811f094f862c3843327c20a044ad849d04323b4a9f0c2191c35252e0d981b51296252401253df84fe386a9eec58704314f160f693c4a7b70d4c10b53d98c3a189c2cf53b987ee15549dc92670d9a1b62405c7f110154f5e38e86030a714f5610081ff05a54f4e44b8045274d4f462ae8713034e150c3ce435586aa4eaa9e7c27305b11b66312861b0b3d1b4636886d90b3d4f362ad855d1aad4f2e209818703a14f26209818d03a10a3e31584c085130a3c1d58288a78f29040ef8a5aa78b07a40f18ae6a3e7240c0f488e4a09747cc825846b23fd4cce34a9332a78711d42399052a78347d4821847923ed4ef604b80d702852f2e9de8bcaa74f15549d353bda77a348a9dfc16906b94ef60f28d6ea7670f6c17193b2a77715549dcc3f70e694ede807915b0496444a92ad25506914da62aa9368a75716fc10e448b8aaa4eaa16dc517091613da16bc2db07860b5a9cbc3ef272d129e29f928d094d4ed617093b384d20a2a9d8c653275d036606c82d4a75f10643a953ad918e1d1a9d5c169274d4ea60608896a74f0fdc0e253a58182070a9d1c5e704614e86170938290e709a41728872a73f01c4739535ba6b622e29cec6452737103c2b28748a7331f941a2539782d207029cac4cb0d1d4e4e36a873327230d6c1ac816b271f16ec10c538d87ce487c36387b1117e4daa9c5c54b0e554e2635e84f0a70f1afc8a653858ff21f2c143538387c20c7c1cc820706864d941475381a252470c9bfc5bb042d4df63778750a61308843bec40703520ed43be87f10fba4c229bdc22105714de692a8344a6ef128c289856ea6eb1f449b653738fae0afa9b8c5bf0b761ce29b7c4cb0add4db613482e705154dae30a854b0e594da61fb9266a6cf152c253535f87b64d7c4048429075e0eb4145834726cb1f943e7535fa4ba1f8c9af524d8d8e49329b1c65325f94d8621483ad068d4d7e14583b3068d4d762db9332a6b7210c27c52ef844e4bba9acc6290c3e167a9aac085028d4d462018746a69f0e74959534789c6051a9a2c3e50d8e1ca29a0c3f3017e07040b0816723821484041802525b24bcc99ec12f01294cae05d932aa6770e7499ac30308514cbe3228748a65702bc01253278a5212fa992c5b926954c8621492390e5514be29784bea49b0f9492687288f6b1fc43da531b8bc608c298cc65308320b54986c07105b14c2e11e916ea5e702fc979530986e6073415c52f383824bcc15446fd8dfa1d4297cc8970aaa0a6c93352f38546059c96ac5bb04354b1e0b4835aa58b02fc44b52c384420dd295bc0bf03814a7e0ab835ca52f01c401252958c8a1a3a267c4cf10ed1fce3ee87f2a52318b4933528d917a211c2b7528186a249f6025821a8d1f1a3c3a4527ba5ee0a1a938c31f04421df43ee82ba90071c4c370831f1005498e2f2845ca4b31c2439a524da4aa0d1a91ec61516ed48be36a8734a447210c27a51f9814647e2401c8030e9548863708746a3f310f490f91f90941487e1f085450146)))) (q (q (ReplayFast.packedGroup 6 0x6cc0da93ed11424ccc7bf53eda7da11dc23c8f6ea7db37dc2398deea67f118412e933f1efe118299fce1708c20f3c0d983c5036a22849998def08d237cc93c82d9048a4a3c6f1533384ba118293cc3cf078a06d40d880fd24f20d82956c8851ed13a1e2dc8e86824b049408b8e30a507125c6b250c381120414861514f80c24d227bfc2511bc13a1e25793329c8317f4965446188c23cbc7108e411d0e3c9c7bf8de700823b2c12a81a31e3d3dfe013825f08e2092c02d8f1f1dde1b9479f819b1d5604547a1d11f10b53a1e2308f2f1d0e3d0c6f34e879c82118479780411d9608fc7434f4384963a1e9348eee8e9f0834151405780b6016402b8f271dde1d3c7554e419c82118479782cb1e763c8c0da81b31d0e009421a8f2708d2385a743c4611d0e3cba79dc5b91d3b12bc2264e4188c23cbc0d981b51c820094743c1fd03fe3b2c11f8eee9c833cac2308f2f1c4214dc0d78525036210cc79184bb092e241c4968e410d0a3d0a720c233102e20ec24b8473023a077c26f44619c4214dc0d98525036a11847208025086610d47918f271d0e3cac25d8e8b892e119c4e94e8788c221e4165869f1d0316bc2fb4e41859616bc1e783bd0a4a07f42cb82a31c821a7c31c8e7d8e0a1cd2720c461059616bc71085370a4a3cac9a58f230976125c4f14ab3927607744de4879836606d499f47a3856e3212230c4611bce1e8c79182cb10f23cac23a8e21092e0464956852d078a2acc0a08921229e1bfc79b8f430ea63cfc66dc73d1ad924861e783c5036a06c42eb85dd05aa03f243cc5af0d3e1c2c2fb8f1f0bba091c77744618f460b2c2d7803f08c21a7c2fb85d7124111863d18f2300823b2c01f83bd079e0a8c71081b11e564ab424b8879040e1184793846388ce2f2a230c3bd078a0f2c23084630e163aac1c68f3f1e3e0d5c1b58ca695fb162c31f494b8d3e17da490cf371d023c8c1de852d078a0f2c38286ff0e163cec7a187531e7e3c7c1ad84f30e7a0cfc66d47a3809e010c7658de704a62222165c92105961e8c791804f00863b2c6f3825704a63cbc444c70b1e3d1e8e1658e211e6624841de83cf055214dc292843b0b521274260894b05063b2c0258e810082379c01381af15fa22242228817103a1e3c3c482170b7e3cec2798b5101361e8a444c47708d622247974afd8082379c02583bd07962bf423b8f2f0e1630d6382835a95fb012c74080411bce009c2228817103a1e3c3c481150f47020400187a29297149429b843b09820b2c7108f33093a24841de83cf05522bf4020804b1bce252c61a8f1f04be1c147974c35929630262df93da92973a044a58f3a95fb149429b843b09820b2c7108f33093a24841de83cf055221e402881a11bce3b2c1298f1e911349fc7934879835e2bf401f81b91d010b2e49083bd079e0aa429b8525059638e444484c11eee30d46ff804127be21e47c88c091cda4f747d1849708ce30a2604c03f1d3206bc0828c089c2f06c45e54879910a0b2c4908c351bfe010477183cf078a08e41288f091f6e1774949887905b130d616583bd079e0aa461a825d1f6d30d61278ee30b6a090c12c82171e123d5c2ee895987464c8a444c04f0086258477148698112041405442cb90d20ef41e782a91242256414085370a4a0b2c21d849d098206c45c181af15fa077c61b42cb877a0f3c1548921059621a444489591bde01346ec8281035e06e457f488992b20a040d78043007e2224743811b181306e40428a389113149429b8043098200fc0208281093a256c24e85250a6e13041de83cb110a30a474584691d2a1c141af870b1111256e0d7895a92b337440218041007e4f7c70d82511c6a1c1470b8e1b1c520ef41e58e4106be3022434c8690596097471a85d71c6a0ef41e782a90486093c12c8e1d1c36389499185b50746085a443d3e905a2090c70e4869859624844348959110e097473493e905a2303e1218f02910f09744438f73009e30161278ede910f045c235888692b3221412e8f8c92af127423b844490d3093c43448898a4a14dc26083bd035e1ce44448c0515fa30ec61986c702b63a72444c49d27da3d1c7bf8e870d320cfc606860d181d21a6434807d27ce0a0449083bd079e0aa429b81b30a4a06d4450804b0b6a130412c888927b6090c77b8e7d1e2612744a5c4f3186522261218ef290d3096416585d712420ef41e782a925262224434864d115d221e24e888691131c2c768486980220ef41e5804b0b6a459496586b30d9e0d6a359c3cb0a661b949f842cb9242003c00883bd079e0aa429b852d078a14941e5853310d2252c16a8959049e097412c888905963b9c7dd86b31eb522261e585331c3638d471286b38b6a177437293f48597149429b89210a5a14cc43483cf078a252c16a8959049e097412c93ef09820b64013800f00220ef415482810d6622244ab849d05963da24abc281186122260d78edf1ee6012c24e895b1d291ace3598f730b52217c24e846b1107222494184448d67173c21682810bf6177461a8ed11e8e16d42d4885f093a167c44189570d661dba61ac5dd079614cc45486e5186a16d49fac59f27e34f6c3604c359da63a94774849d09fe30d29f7c00f00220f2c299804f1dbe4fc47684959879e0f144a582d50a4a14b429b853310d22484007801107964fbc4ac843b12d2) (ReplayFast.packedGroup 6 0x1bfc3858199071904262308109024a4f8c29b852d0a4a14cc93f829c854f06cc0da84330086009214ecefb04723b62084c12508c20a9c1e283cf08c60b4c29b829d077a04941518109005a11841658525102a20e425d868b092e303c08f8ec70ae639342ea808905624d2241cc3c5079e0b4c40a81b3036a010c43c80250b2e25cc9f5932927c52056233868b00864c92345ced31cb63bdc13e82b117f9118e092846108c61a2c9f146b388ce3dca345c2cb0b5e24848a34463879e0f14a0342a79c3a08e470d429d854e0ef41e7812505460b2c29b8525086612ec23083c527d20a7416a444384fa3b4a153c3bd079e049415182cb0a6e149421984bb08c20f14169897727d60a769a993e2824b04240da81b3114214dc29284bb03fa00b40208025024a11840d8829d08c638a214ec1b5036607f4020802511423a2c77b829d048a1c2c7b9429d84823d1a092c435035e06c47168f69092e241c49681dd1359045e0fe80410049042677f8e31005a11840d981af036a091411c82411f3e01fc7a781fd1142010422a92a1004a3dbc7478fab09e606e44884099808225aa016c117005a37dc2308e870d66026412c870b1e9d00b62218109036606d401688a12805042622186b3053a38b42378461022e0494153848905963a1c04c85af077a149408485c30b9e17542e98e3d1c3a39142fe8693110e07fc31b814111e64a8a14ec4611d0e045c3598099054e125c40a868b08863da423782cb1ae21a4c14e468b88c21a2c7c248158886118408b82a71d0e1acc04c82cb079e06cc1de81b511420a8c0da81b3114214dc29685250a6620542449353078a14b43a981b5036622840d7846f185609f40518ee71dd62d8c39e93e727fa1b947744443854e12242308e87022e1acc04c82cb079e06cc1de852d078a06d40d88dd1023e125c6f788a1054637849a9827d1c0629cc0a08e0f0ea603f462382d50e7a382c12686e51bd50a9e16584611d0e045c35980990a6e06cc29281b5088637444548de1114212ec6f78b47054d000e233803509b243ac41c80030f1a02a25a3c6931b0a1a2c70742a79be6119c01a811f036a06c470186790b9e430c4e88dd5107220dc07e926511160abc1538444915311842218dd10d6637cc743811701320f3c1de820504fa0a8c12693e71bd622a43728ddd1c1613fc620444388c21acc29b81b30a5a149429981b5088611bc23a8f69114220561278ed88887118408b8e870d66026422182590e163892221c461049e00a42308117024a3a1c35980990a6e14b4292853308863b6402d8259223e2052221c461022e3a1c3598099088609643858f4a8887045c0148461024a016c88f84428ae33dec2b88e5a8887045c23081251d0e1acc04c8259088515c68828ef688871c2c221429d853a3dea221c05b036a06cc45080291e8e110c932857093a319e426c48158a6e14b429285331db23b4402d881511521b94752885b1dd120568058ec6813314dc0d981af0a4a06d471a8dfb1f3e3e34014812508de10b402d93fb102a09f476f81fd114212ec7b98b4713a2274c04c802500963a54614c15908871e1c0404159a4ca1dcc0ac8442902b38d46fd8f9f1f1a04949fd805b08de00a429b81b3035e14940da824f1dbe07f445084bb1ee62d1c61489d3004a012c1068e95197a056c040881508854fee0d981b5092e4fec7b946b3a4d21acaa05c6cd0e69502636686c0a4f31c2c6f54e7d8b5e0f2c29985fd0b3e1c1c38086c08d6749fc3594c0f84fa30a2359ce87181d045e2308e871cfa37ec08b83cf0d660f1493c82d904864a3c78141179d0e39f46fd84611c6a1acc0d981b527f63eec7c685cf1bf6045c0148f7308d6042602d8108a7f722846024c0f9bf6303c2304e7d8d66118416585af0d3e39f42fb8e03079e0f142ee8de305aa0acc38593fa9cfb0ef41e78e7d05460b2c34f85af0d661184a04940b115e17dc2ed82431c3a3c3c77d90c31c9d502e23083bd079e39f415182cb0d3e06d40d988a10b5e1c2c2fb85db04b23d2c2358f46a8130ef41e78e7d05460b2c34f86b3078a22bca03c2d527d150162d783bd0a4a17dc2c587050e6a18daa01c029005e38a2a00cc2115f6077c5c04a8d951a4ffc53782e715594ffe17182f114f12a365368a8d05fa2a029fec24f04b23b4273ec2cb0b5e1a7c73e86390b1617da9fdcdeb1c1e19dc2118c72a7f30ef41e5916512d6012c1ad53f1877a0f2c2ee916512d64c8c36a804b20cf0e8c1ad46b3859617f434a906727e21aca73ec3bd0a4a39f2016c02d0052386a9fbd37d0cb14fc62d786390bae0ef429683c50a4a196439a86f90ea11ace16590671d0e11843598dfaa55b11ac4428f8c86ab012c1aa46b38bfa090c12782591e063b7c7a981ff0bc616ec4b586b30022167a833c2cb0d2a3a1c23083cf077a0a8c2dd9067255a4fc471a93f70bc6303a9fbc8851f1a016c08b802927ee3f0c12182591e063d4c4fb8f431d714fde38193f584b23d4a9f8c6ff05961a542fe852d078a1d4499fc5d70cb14cce0449348a55b3a1c16583bd079e0a8c6fd85d70b761a542fb5067836a06cc4508885255a419c6fd52ada55a11ac8338f8ca55b419c7b94e8785960f3c0d983bd036a385c99f9333255a22841518e86a55b22149f7847708e24ab29f7cdf308d237ba999ce1708c2)) (q (ReplayFast.packedGroup 6 0x3cbc7dd829d1f8d237623b825d1e763c8a345c02d1ca639a4345825d02111a2e082806d1cb611a4730444391b214b41e289050d421d4c4ad88e71f3e3ecc7328fa71c62110c18688dd1dfe07fc03589730d1523760d88c0e888739940818fa7079e06bc1e281b10886248416e8eff154e0adc46e8a3a924306cc0d781b503fe01ac3e280251f5e00fc39e8e8f03722942473c95b120a236429b83cf078a1494473830b061a0b740ff806b0f8a0a9c25d89211c2604744ac4921878a14b43a98111124238f47248e450e7a2b42490c1111241239e4bc81af0362239c7098e75023a15b447dc8fb154d239e0d781b10222239a4bcc95b11b2241435081b1061e25e470b8a4b168e01b461889d1197a11b47ca82b71df532f678182b71f7530c6734846d1cc12d1e0d882a7163724bc4d781e513f9292e0d88a4b16362d1c607c2b713a12d1e73484731cb52c6e7dd84731ef5292e78184731ded27465cc8c6b03ca323a4bcc5250a6e0ef40ff806b25260a9c2c0858b0976496431f495b827e256a4b9c079251d25ae3e8880c92b7241c476495991b20f142968753035e384c73a8aa715a224443ad862b159d24860d7891092333b9c12b8fba9223291c53980a31575241e48389110202041c6fb49119ba2043471849079baa384c08c8e64920b23641e783c5005a00cc16c890500d601d403c881f0282241c54382e9154d241e7558f271e7e13fc5644905879e23641e282d90066068c0a089051ca63cdc77782b7150d24169f58a8691f7237452548d98d2e1a5446c814311f5230e23688c291f71a5c01988ed836206bc473caa711ba28dc0f28a4a91bb07ac0ee8a6491b31a5c349802d00e2019c08488a991523bbc12e8f029153090c1258f2e9073088467f446184b23bca084c02d0012379c0848dd500e220e41de83cf08c20aa402e93e688c320e401681091baa01cc038806f1bc6379c1e783c5048237ac4548e0305aa0acc38084609153005c00c85d71cf920e601681091baa01c46f18de7048a37ea40acdf308da4fbc79d8df688c337746f18df3078a0f2c705839309fe0dc46314109805a04246f980771bba379c03c8de305620f1406b83cf05a61182084c02d021201d46ee80d71ba2379c01981af036204f40e68a37037237640d08deb0842296a230c0d7006606c409e81cd14a9042622980d71bce00b41e783c51bc60b4c03d82b11ba200cc0d7813d147606e40ca8dd8806700b40198e21022a040c6f380671ca500ce090811b021e37440338e12805b0b2c0168109020a00ca221c1af0362236446e81dd11cd0a7621382b5150104962c38589004904162dc80431d3900ce0928461020a00b42218041006604942308e1727c649a414e4443806611840da81b3004a161c21a8125048a096c43c81b117960a7410d844308d23bdc4ac8f4688873bec4ac8f4a853b094422184691dad00ce016829d054e00ca14ec12508c204160fe81ff27c500ce0928e35021200b423082cb079e06cc1de81af036a0a7434a93dd1cd2205408282a31dbe00cc13e8e9511f600fc0124105836606bc0da8041004a24641818904806704149f18edf0bc609340198f5313ee3ae240ac1b9033e3a5214ec125005a1184165829d107204947dd8461079e0f1416c8e69056a205241cc10927ba00b240ac1251c6a00b423083cf077a4a4c43c804105463b7c13e8bfc853b3eec7b983cf03660f140da8f0305aa0acc9f182410b76010410d8f53004a4a841a88fbf1d2a13cc4bc4125821200b423082cb079e0ef41e285af0d3e17dc2eb85dd10f20b5402093e105464fac1e783c505aa2ff417c82f518e504261658109024a178c14e88391f3e20549914839805a042414e81250bc611841659323107216ec020821b04b60e8c7a74839853a20e4230429d805a04240ff82a71152244414e857188da11cc7b4429d922222a408481250bc64a4c1578461053a047c321802d03fe0a9c10f88ed1ed215c42e48061266523b60da81b3021207fc483802508c20494882829d023e14dc292802d054e12ec24b814311d9241e23088a90d120b2c084802d03fe0a9c09285e32646205414e811f20be241a488c46111520b2c084802d03fe0a9c09285e326462054882829d036606d421a8025008200fc4838233102e1e3c1288e4d197e39e2483c041088522a616581090a6e149401681ff054e12ec09285e326462054230829d079e06cc1de81b51ee6125c4548435004a010401f82a31dbe3a5413e895a91530a9c7b98f8d110f119c6b248158bc617f429683c510290a7608481250bc60b2c2fe852d078a4c8c14e8e35102b1a4c9fb429d88c2042409291051c26044c01681ff036606d414e8041004a050c479429d84a2386a092c125005a04240ff8461036606d414e8f9f102a10d401280411073094403f4815824a0a747cf802d021207fc345c2a71ede06c47c4846917950a76016810903fe06cc0da829d008200942b9c1af0362118e486893303ba26ca14ec461005a0424092829d03fe0a9c1e783bd054614dc29284bb1862110c24b857288873dcc1288ed2853b09e404c844303fe0a9c14e846308e638d413e8ede88c707fc153829d08c615ce9f28e1a88c7047c13e84971dbe3b9c58d89d0888738c413e807e853b110c7144003892e000a092c1090bba00b499183c50796) (q (ReplayFast.packedGroup 6 0x3e442348fb7014e017408084c105521a9409d84e6820305cc0d18f3304823d5a053cf091dc6068c11d8f56814b0ef40d783cb058a3edc0528e39059604047bb80a724ae39b470b84771bfe00fc02081a31d323b8c7ab83570372040c19d8a3c814f0b2c92b81011eee0b2c0528e39058a3edc1e781b3077a06d470b846908ee3e446ff8435110a009405382ab1cda07fc78483cf035e0f147e582dd056e238447e809b129104060808dff05960d5404341018596040492b8e6c820306d40d9843306aa00940ff8f090596029471c82c51f6e0f3c1e280d7020223a42388f91110a3f2c16e82b711c10d560da81b311423b8c1628fb70086095c6ff42cb814a0b2c1628fb700b23e8c0d981b5036204ec6ff8bcb08ee3ddc45082571dc502961628fb700b23e8c1e781b3077a06bc0da81b1014a04dc09c8dff179611dc7bb88a1009212c41aa40a5858a3edc02c8fa303621e547bb80a5007a37fc23b8bca814b0b147db88791f2210d40d981b50f0a009478481fd014921e61628fb7036221e45e5479580921e5243cc0591f4611c42348dff1eee00f43cac4b125bd1e1e23592d2862b08f477142c580b23e8c1628dff24fe3e440d981b5062a00b479987fd1eee11ac4ea89d7004a093c0238ee2862b01647d182c51bfe49fc7c883cf03660ef41e281b503621a9418a813302722f2c2358f77114216cc8a282ab0bae177416e8312862b01647d186a5058a37fc93f8f910362495c27383150ffa3ddc2358bca862b1a9429b83cf03660ef41e28525036a130445085b3228a0aac2eb85dd05ba0c52162c5370a4a05fc165813b0d4a443c26084e682ff04dc0a0c03d010d029611f8ee280b306c45e581411cda01647c882c502fe029477183bd079606c42368fb7261e206c7e7835f1d320d045d2898b039a0a9c0348ebc80b305fc02c8e3900920b1403688788f0b06cc0da81ff00f200920bfc0a51dc6016471c84c50a6e0f3c1de852509721e1c1528f3302fe1e144b04787898a149429b84b900b238e40d781b5058a00f409a80cc858b02947718dff04ae3edc47380a505891e161e783bd035e06d401e813506ab0a94069414180b238e41aa8f3302560294771925700ce37fc038814086ab029477180591c7213141e783bd05be0a940bf812912c105fe29b81af0a4a06d406880cb009212e20b9c047035e06d414a8135019502960528e16822f090c79940a580b238e402380a5022e37fc23c84751f6e3ddc40d86610b6a05661de83cb0e160d6c10d4117814a016471c8047077a0f2c0368f9108da119c7db8f770b6a206c330821b0157068c1ad40a580b238e402381fd036606d44508025086a3ddc2338f9080b3025c0528e6d015601640b98f088157056408b8dff098a14dc2928097097e11d44904059822e37fc02c821f005204640528e6d048e23747ab80ab00e601bc7c88ebd01021e14957885b0e023f4a055c15908aa3a642da81171bfe00a408c81b3036a22847bb8497037202043c392650f1a08bc0558fcf04f24f6a0acc1171bfe3b8c0ac82571f6d05ce03882cb020b0b1c08241599dc6045c6ff80a51cda093c79988a7028308f47844117814a39b404b81b50362019c3ca82ca814f06cc0da8116814b02946ff84c50a6e149404b84bf014e01b47c881411eee01b47c881b1179605fc2368fb68283125c44340a7814a37fc26285370a4a025c25f81b3035e06d40a08f77092e278c0534141812e0f3c0d983bd035e06d415388a11212278c15580a312b9029e4f38b4f004a00fc0dc8e98814b041c06b84c50a6e149404b84bf079e0ef40d7807d014a0aa40a08910814b23b40148055020e022426285370a4a025c25f80a51eae05cc7e5895924ca1e3416288a31eee10ac24b847513c2111405380a90b56056413c8fcf06aa3a62162c2531dc505ce4768029020e022404b890505920154447897300ea3e4475e842d01021e1c3c292af26ae05ca052c097020e23b401480a51f964c447c8846f0589029602a89050bc60b244fb8973103e3af47c88f4301492566410879700aa038415789731f2211bc84b48ed91da3c22490c8a31eed241626285370a4a12fc23c84751f6e330c7bb48ed848e2374473c70b1ead21e643c926a91bb3c241258fb691b3002407e4443836237ec9f68bca822b077c5dd4105836a06c40794099836a06c4082844301320b1c079c07101f9026622186a3020a1a8446c866501320c3c09780f311ba14dc0d78525022a38d47e38f030ada08f476f85bb0432013c02584bb1ee63a5424b81b916a5045623c824b04ae3c3c70e8ec70b8a16ec9ed82191e26013c2d290f51ded03ce0d78df71bf6383c6f18dd10ada08fc6f085bb27b608640d08e0712d2376427981b916c9026622186a30d42041408a88ed013204744738dd0813306d40d88f9f1dfe37dc03380f30616026411f807e822b045447648e780ce495a08ac123022a38c246ecf9f04963bfa221c10511b2110a345c54f07d61caa221c3cf078a00b403882d500ce06c4221814701f1110e016807100ce042434f88a8853b3cbc2388f26820b23641e783c508861a8c34f802d05b2385c345829d027a0414034806b00da23744738f2308d23c9a473c3cf078a0b640d893eb13a123760d88f2f1f8e3ae465e8427039a2e5214ec02d001200cc0d1810911ba) (ReplayFast.packedGroup 6 0x4fb48324117852e1a849f8863c8223026408783bd0a5a0f141e58117022237846f582a71bf61a8437f870511c61d5470583591c0e383c3598e02822305cc0878099022e14b41e2811111da3d3c35086ff11c63d843aa8f65024a3d6a088c173021e026408b852d078a094c088807f0d421bfc47187551dd23bac77381258e7a19d46d84117920a37846f1823b1bd502660b9810f013204943858116824b14dc1de85250b7601ec14b804727b6013c25d8878822f15c408281b1033604946fb8dd5022e3772092c1b111ce228408b88dc813305cc092800900f60b14350815901310b1638582c505360494004807b02e6043c1aa8570858b0494004807b01fe05cc087844309121c2c2b8807900e2238c3cd891911ce0b1440a88a180fe095c7cf481588de425c411883b09b219d43388fc68f3737dc6ea8dfb1c0637cc40a90970ce21e6a221c125001201ec0b9810f035e06d406983550e1615c21aac071027d04960b981b3077a14940da812506aa01ec14b804711424f6c221887981321cd431e43558e160d523bcc0fd027d0d560b9810f0ae2041409f8159821e12dc1aa412582e6043c2c085830b7216bc2dd8125088615c4949830d02b115c647488ab1bf5110e29b8525017a12ea1aac95908850566184815882e724840b98571026604e41aa85bb00f60a5c02588790e161c149fc46cb8ef21b2a43cc217036a06cc45081b1179621e4125825f08ee11c477b8f471ed20e849a6487983622f2c0da81b311420f3c0d783c51ee638d474a8e69255a11ac0dc8f8d10f23d4c9ed93111f7e32f416e84f3161d0d560b983550f2a25660d88bcb12b2095c23b8ed292b306c45e588e91ee64c4423582c486ab0d540b9492182e6002403d8f3b12420d563858354924306c4474807917960b1423584711ee5239e73482571c99238e2f182c92659237675c82571d490b167c682571dad05ce08781731bf615c409c8dd10d4606bc0d88bcb0bde0b1446e88e3040a01ec14b804b12d237640dc88e70b76085c1a98deb1c1e10945a048e79bb206bc70384f316cd238e6f0823f11c50b163ca93ee82e7043c35183bd0a4a06c42d7870b0bee1c146f58bcb02e6162c39a82c5052e18e22b9c57311cd0d561aa8905920a094c1238ec6920b3bcc11e8ed091db3d4c12b8ed08223097c08848e991d23c0c11e8ede91d3092c12b8ec691cf3d4c1258ef291c749a46f148dd821e002403c807b1157378c11f8de090f3097c12393111e051e5625787858b7211222b9c25f048e3c0a162c6a3021e0a9c0888355280a12bc162823b04a6378a162d3f31bc10a9e12a825f1bc104466fd82531dbd043e087817d0ae601ac0d88bcb06aa07fc153811119fa0b1409d85718d4613aa162c2c504aa15c403f42c5858a3e7a2b9c111021e05f40d1852d078a1e143ca85af0d42113c74085d90eaa15cc7878f171d8e0ef41e587051e360d6478986b3884a1cf419e8cba8ae70f14296810f02fa04440d187850f2a16bc22786a11d0217643aa83cb071608ec7738ee906d23bac212873d19f5044608781a3036204441aa8bcb00d607fc153926911b90d562d788aa8223068c0da81b10222395c033835501e904460d1810f02fa1e147a98ef3079e06cc0d783c5036a035c2b980690d6621e414d8e250206044416e8f5b056e238c51d88e10372009401f8e8490f31a8418d46b381ae3bcc29b83cf035e0f14292813b026a3894359811105ba3d6c15b897517fa2c3415380a309763212359c1b3036a0c243598f5b056e25dc4ba808500491ace35090888ae7068c087817d0f0a3d4c2d78eaf039a113c06b8ef3079e0f140d882dd1eb60adc5cc41118b5e113a087c1a3079e0f140d881990ae6019c03582d3010604447578f1f1cae3bcc08781cd05622952088c5730106068c1e583c5033201ac1c48067001221e447381b1039a23a40198111021e1acc79548e994b60e6c52c48e79c9e090472948dd9ea63d2c2348f46910f16ec15082188ae700b401e81b3036a06c42b98b1b004921e6753824104763aac0be8ea48f2b3b7c11d8f028f0b1e1412a82491d8d1e16768823f1de51ace25992de86ab04a4097802c862b0adc82d8b98859713cc64542c58d663e320bec04100f505ce35085af02f904960d981b5024905661de85250c7a18ec2db8734822f07340888a60814f13fc64640a58bbe197203dc297271d01660528009014e3ddc70b81731e120164736807300ce01ea02cc1731e12385c0538f77014a002402c8ebd00d201dc03dcdff1f2211c47db8661062a206c2d9815880b3035c0b98f09014e3ddc052800900b23e8c1e783bd078a06c403d8dff022e0b1409b813b1e660b4c15482b1227e07349ef8b7c858b05c40b98f09014e3ddc02c8fa3035e0f141e581b10f2a38e40e68a3703723a640ce8f5707120d9c52c4117814e3ddc02c8fa301fe1e540818e3880f705cc0b880a501ae01f403d80a71eee01647d1811711ba176c3528fd4822f05cc08b8f0882e7385c0538f77014a002402c8fa300f201ac7c88dff08e23edc3fe85b30bba45141e783bd1e660aa4127805d1dc5029e0d88bcb014a002400c80a71bfe11dc2358fb71f221e147848315014a006400487851e12176c02c8fa3022e04062da9144814f10ec052800900b23e8c29b83cf077a1494035806d1e12))))) (q (q (q (ReplayFast.packedGroup 6 0x3bae03590b89dd301ac9914e038166380a525c41914953b9e2b088149dc71dbc9234edfa02608fc8294ea7864638f4400871b1d4d3b6615c83b306e53b5e882838a9cdb39b468e4ed38ace035429981d52456190c36e817101ae48c2768c3df0e513b2e10f838e9d8f0fc49174ebd87e239d275cc3dd07b62c0a757c62d09513aae1e08dfa9d4f0c8c40084110e3a2282752c61d05310de6714837906b9292e32b865514953a763088d969d3318241454e958c5e08da162c0d50c960b12747d24325453a2e31887389d0f179c4744e8599320884689486b8836159c4354e7d843e39e606b82b89ceb18ac39b4e6d84423282734c41b0ace382a732c19b03a9398636787969cb722ec3a24e57887a1282729c203161d393e1cd899c83af0fb420b9397246a02cc062851d0a46075c70d80249c9b14749934de78616379a724c0712525391638e827107a938f61f6820f0dae0d6270ec3ef09864e5c91a851d0a761ca43618797277e0f0470e436f86de0aea71cc75b1b590ab60c282ac9c6b0814361835c9c63019c0434e2d8c1e1bd613482868193032437a49e384d2278a714c20f1c4b1b5c1ae4e21916a1caa70ed22b008e4ba270dc1b3064a48ea660c0f11981385e106816b06b9384e852939f22d1383e10283569c1737ec9cb4e07841a4b82701c0c5004937fe35a86ca9bf748ac04589209bef159c3e04df38aae14e26f7c091124137ae93086189bcf0dec376865325fa106413689e09bc70ffc2008b9a9133120c490486b90d601c444c4de18bc6377603a92929bb30e6c6854dd584420e6c8b44dd187920eec1e789d499fb0f241dd8358998303bc0124cbf8b12161c1e483bb04e60d6c1ac804b197b058c01246cb8d9608ba618c35906b6012c10c4c29943a287c2cf4c0f8c1e30da602c3270d9e4a725b3c54b0a9e2d4a5a3cbf111522f4a587c325004926861cd89a094970fb491d924b064e167a4f1d3730f4d1bd62a981c88de71bd437949e185aa25dc16c4969838a25a40e349d5a49642741ea49d188020ff45d94979808e017244ec3ff113925de038932292d301140674961838e071402292e8913b0ff4632435f913a0d7a4acc959191d256e107823692b3036c5ee492183aa48ac03780f6923301242264911896613a2483c06b1ce5241627492ed236923b618382fb18990d2e1a583d491d3159c20d875491cf195c2cf48e38eca36a2379c6f30b3d221e30a888691bb0fcc06482a891871f449d948ab882e0b723d0c0470f4122a6306938a9143167c4448229071522761e482aa91131bac378859e910f027c1454879900a1f4a42ec31d06b5216e1f781c48c9b1934328859e90b315cc9a0482988ce43aa29bc75f0a6d142e08988c285b7142c16d4815881a4cba3cdc55b2481045e2e281168f330bbc9ff428f8aa20a3a3cbc3ef258d06ae1fa92f8829706ac0a546358aca18d230fc4090c3d12a61f884a88f1b01c444e47878a8e4d12117c037045d1d161f4936a8d670fcc8e0468f80c6216a324c66d0b9e0ad42fd8648869b06bc42c41d78362075a150c5bb0541053e1a6814e829316f40a44675809e44fa21cc04f0871191e0e393d3019d18d620787468c3f1584910457d8dd61bc49ec4573817e4e5a2b8c6ef0719145632980d486df48a43a487450a2a0dbc3fc453788061914178868e8a67159c20d8750896b061c209838889531b543994461a4562f2a221c2d505b2022c94b43cb8aa6071a1e2c6350e6d0dee20c865324b50de6367859e86ab1bb499c42c58836159c06a87510c9e4ce2153c41b22ad0a8602382a104390a7625484b50a7105ce1bd83ad06f105662fd8646829f053c2bb4149809a113208bc5a310b904462ee8cc109c217da087d08f214208f47f6410b856e0162084c06f031d038603780fc814f077469940998846271202cc37118bd015e00c92d68067169c222402d80b2026408b80e111520424092802d00f2045c0708109024a00b40ac88a900e201d41e783c5006609747c68eb91cd2015c08882d91f763f0c15a80a6806700cc070410982123cbc12b8eca8213097460240e1822e043c0848de71bf604947bf40578bfa045c1e585331152178c0ac89f7006609741278f8d1cd23ae476f842d00b6042c2dd8125005a38d400c800900520224965821b04320d441a982791d2a1b040a4881f055e03843cb87990f1a1dcc41188690afa1e1c24488a31ee500ce08b8159053a3c9c797805704ae172476592d3024a20a40198e210f1200a4040415982b2097c12e8f1e82b34fd479741178dfe056408b8125021e04242ee870b02e6118477741738486091c78f4159822e0494016800900ba00640fe85af079614cc38286c10b3e187c7404125808e221a08bc10f022e379c6f0810f049a49e208bc1171d961c2c9fe411784a6093c4444111879e0f1440f930d0dc90416027807a8133016408783bd0796026408885bb00f60a5c025821706b61c140928105022d04962b98dfb1bc609246f541178a6e05cc292811100f6013c02384bb004e00240258297040a0264087888f022e04940ac8f4f04be3e7a0acc1591cd2097c72b4159920e14dc29284bb035e01540ac8e351ee63a540448497085611d44f08c29169d056648385370a4a12ec0d7825f1c4a04fc4884125920e009c6fb89691ba2380c24b8dfb0ce2) (ReplayFast.packedGroup 6 0x4da430493bb0d86122c69f81e101fe23b46d4875f280643d45c58ba9073a4d7a87ac48b07ee06bc38b84172496280462193fd07b643d2a01c3170ebe500aa0ad4151a7d08b6116838ea4370f8c90d5419896601fa9fed3a702c24ff49e5521b8a92486a9c5ce73120e01d40d249a1834e06a4577434da6ca0a220ebcdab03ae0e549528da91a7e079c20183df060e10a440488b511522d746c184c3074a43d20ebcdab27fe0d346d492a501fe06c49c5826d082e34fc1ef8307282a0fcc912922f09d23ed48ee924b07aa50644d081d721e950660d884171f6a492c9e587c1065214740e2816714023302a0ac1e716b950161cd8b2ea7170d3495280ff01f64e2c69f81e716ba489491784e924250d361a693ff9a7e07845ee4e1d8aa6059c9ff41db83b6079c0f08aee83b72cfc0ed8bc2869b23b495280ff069a34fc0f383df16ba342c6d090f50c3e493c70e50f58806342c6d08e9d10df21bc30f434da82a23b407f93cb0f8203bc28e8d3f03ce2d7491b8a0121ea0ee41a68968a1eb501487a9417873a33421a6c2030699505647692a501fe0c5ca01541387be0e5c3c39411a4724aca1a6c3b906520d346604f6f82d23dbc9cb540f82ee4b8a986c03d03490cce0d3930d066606ea064c3f3019150361ce8d3e9fa7092c8ba490581fe24123a5c4090e950b0610391290582085c3188fd2a817081c6215407a1064dfc3995405896a0b1c9e5434787b20d1aa01c0fb2716471274ed3e319a1303e6078e9d189d4ffe06381c2a7fb4f4c66053fb85360c5a267c3df099d4fe61ef872aa56b179495a48998a5222629eac58127a9103e203840f1a3d4fde13483e10ee9237631788dca7eb1b1c5f153f387ca1cb298ac58d26294fc62b48538867349743ba8339050d455e6078d97189e18446e34c0fa2ae18346075157a2ae31321e2c3f507894fbe1fa940aa11f007400b908e8047289401193ed87ea0f529f5c21b046d4c9e9938d1ca7d316ec31b53e78dde1d529f2c62d253e1cca9f1c3971a154f86195838aa7bf0c7c1a253dd8d2a08da9edc75b17e516662c885970cb1008e2cc802306591d2e2b0874aa7af0f9445453d58b06198a875d0eb14414b5e96b8ce2a73336b49c5cc8f0c8a36a29bec32907194dce3158730a6d70ff42018d1ea6934e641da46318aa218c29a2c0d5059a22c29a0c22905b918c631890f38da61cc239bc5510e6e1cd4310863121e54ce62ed859ea667190c06a433386760ccc878d0f105094c361f0930ca65f1f941da4337866e0a12994c21f01ae0b4a993ccf50eca346a167cc710eca327a13bc2cf04ed4c363d387ad0ff21f441d9833105094b8e20486e125c6187a724d3cb030e392425a530b844e0b4a97cc26d24920a9402390778b6a086a160d0770c8244a215ec2c1075e0af297bc5b5046d42661299098a5df03fc4ac80f921494bb68ce867b23354bae2ee8976a5cb1a6c06a52df8a9e056c92652db8eca468a96bccb50eb63392964c18106594b1e12b91e083eb013c0fa40f780ce03da956d2ad19560e7467a52ad87320e6c65a529f85520a948a1c04722854a5e023804506ad4a3e1ed828691cf1954473527f8bc6196293cc3db051549a6817902b0d0a40b2930c35b00960d6292bc2d905aa01c496d52478026002406744d59b5213546b7524387de48c2920d08900820d5a918c1691f9e4e5a917d2ed1b5148861249022a38338243908e00a2af18546ca514784e602d48aa5145819e072289fc6c3253d447e2da85b106b923b64768c2105fe3562887c75b18a143d695291a29eef17cc7bb50eb937a1d6c51350b3840207fc16a509da33a446414190728f6b1ed41b9508f81ea4f52844c3571f8e0862832c5bb0c711d2e370874a91430c8c36b86cf1141417e38e92c8831b162c31c418b831a062c012505ba03201d41695045808a011c1ae501985b20b4c7f8c5e326453fbe20d8dfa9fd7002407b4277812209da747c555035e4da474785fd01a93f562a887370c423a3a7e9c09b25c927c60d792430aa627c27e7cfc721660d5a7e5c41526f93f1e1ab85bf06b53f0e2b08da09f7f20b4420849f0a2e13d27ddc3e905163ede97b872c9f6734cc7d7cd970eb636627d5c157274d14661348f9489470a2c87287d30a322014251436f881a1f5c1b74fa784d20a127d1c75b19453e7e2068645057d3e561f4874525ee221a7c8c405081a347a7c6c25522dd3926724838c9f13102c2068bf49f0b405c802825520393dfe327925a9d4b192c7524f7b831e06927bbc5e70e193dce18083051ab13d867b09121261640b27b0cf610496095c883487f8fd621fa7b7c29506ad3da60c492ee9d1f1c5c29980d50ace177c7474f65a05e45d411e91289ec3401c11f90148cb7178c32d4f5b85d60c1464f4f578a5202cc04a4f5384b20974121917a9e9f090480c4f4ba0a609448094f478a46216a7a1c46920893cfe811902f048a414a79dc32307113cde0ea806f24553cce1f6816d018a0702797c8b31e5748a430f4f27a5d60742791cf1f1bda096c6fe4f1f9bd23c8412f8f309e373c8477882471bd13c5e1e482a29dbf3b7c8114f139fd63fbc12a8ff09e1f3d9c7e4825f1c2139262f38e489e13231430f4f0389e214e277fd17f2046094c88b4efb86461bbc1c54ef789e24f5a779c075111d3bbe98d93a324b5)) (q (ReplayFast.packedGroup 6 0x92c8844fed9fda428411d82531f0942868bd823d206d3fb68989111048e40321afc3ed009201341af4feb9ee645a48b7825f20293dce7b9902d049240927b9c24b048e466a7b7c32502c6055269bc4cd166d01be03780711e7528de9e293c703d6079451b4a85950a0b8c5384959898e129a3edc9590fb52fee2a0853f1a6d2c3e9258b0f07a91f6e3ed8bfb05ee2a024acc30112b1380e7b783011c053dbe52a82e914b5380e1758b94879703041e54c0f972a0b845c04b7d97020bdc52d437587fa0dd25a3d36714d129b620292c2944b150429f853d1b1d287e17482f516f9256617482f514d924fe1ed83df14f524162ad8500894709a425147db85d60b845374015802a00240b747cd8ac605dc0e744d5a6da1f3440a44cfa26a1cf489b4385880610045fa43798c224e0a167d3bb26ba4da2160c5b70c75075e33a937f0357190425e4173a232463c8684123902a493c454410fa49e1caa011c023074e008c0b982c10986122c3ed8f73021e133c482410f81fe008c0b982c107de48d428e8169272e0b3c0eb831906363dbc14a93af0406195432b837880473dcc0b982c103ae03fc011841508320c6495692ef01f225640879369274e048c0ce8fec821f05cc0eb8023083203fc7b98319099e2892084c31f27ed008e7b981730582075c07f810907e61f6c9128385255a06ac48284cf0a1a4f4c10d8023021d06ae0b98385255a04241609225143e06ac2678f7302e634fc0f083d913a22fcc9228b46870b24fc0b982cf03ae1c6416081af02120fcc92586ef25fe0e140e2816109a924fe07f810905820fcc0b982cf03ae1c640d7924b063209b41ea832909ab0fcc37783a525fe426470181c6870b3dcc0b980ff01f2256426a41099ee605cc16081d701fe0c6c6d4893f07760fdc50f90a1040e42ac7f59327255a0e146078e1d042a4464087870324b6449c32b90bf05a6441c9608371021243b285fd34d13ee447427f90ec9fd71bbc1d28feaa15703fc18d8f73058244a49c082151c3a455a847c207196924fe7b982c11fce03fc18d8173143e4284103908f255a44646d4810f059e075c49f875121531474851c1a1038924fe7b980ff063644a416081d7127e1c0460791210aa619ec34281c72832448a850cc2103c22e2a50fccb503c22ea2087cf7302e60b040eb80ff144a03e44ac810f25de3bbc850819d274e287a847c2c11fce03fc18d8f73074a423a84cc189044e0e3a7f5cfeb211f34fc6688c43073a50727f5d08322ca1c327f3c641231e07027eac5af0b6e1c32091c95901fe225c0918911214d289607f80f9144936562dd821c944b256485444d581fe13ac26a90a6943b18f4908493f8dda1ba420c8719091624fa267c7db1a7e078426749c1887208742dd84b8927f06bc1fb855527761b4c925873713aa0ddc0a7801b001a45123edcd5903c22fc2302c15107a9133e3b28bf2859f24fc0f089c082e7075c38c82c10ace03543218f5b1ee6133c20d81d5116214cc0d7817307de4e5c1d3924b01160ab437d904482e7075c6fb8a251ee614cc0b992ad0e06468a0b9c2c103ae1c6429980d5083622c42b386431eb628947b984cf03aa06040a8860507e637dc0b880d70dba05cc32a82cf1c3a506c8978a210eca2872167c0ff181e18f46ca922f09d2371c6268615236105ce9938f73143e0b3c15e87db0fe24ab40b942cf859e328250fd3271cda08841674605835e492c1ea8605143e09da7adc41b035e1c641fb924b1d1d303e07f863d181e13a491791b0944b075c07f8fd4943f506c4f8c0c50d7f059c0e044cf93e2289450f89c1099e289450f876513810e166e08d510eca370a0a8c38502a10b060eb80ff0582076c35f89171eb63dcc2b387c101aa22c488685330836075479b86e91fd6002c4908fe711cd3fae0c085df055a3304a0d92d901164cb42c1923327d53f9e10881990dfe3d8208dd2ab1fce046c8154f5b81fe076c7ea81d6922f24540f389bc8d7f245c0f389c08d77002c7f54023a11e09b438f8719054a0a8c30486330c46495c016865707aa008c2cf86bf0d761d4428e8734821f075c07f8f5b1dde256407c810e9e273c4c12f9098a123424485582571e253f569a2831891db432c86c823f217d17f68519091047e42aa286c6330da61cca160c0ff03ae076ca0188b101aa159c3e0910d0836075429990f511da14341608701032e0e9c7b08641042e49a431884e8858303fc0eb81db2806159c3e0841b01aa43d4476850d283e0b041f884a91faa17f493b42c1a5ce5054956937f22ca4bb4160541f83b622c406a85670f82443420d81d525ce507c1f886d509520d747ea819126a63d82a0fd415255a50761039118a4d34aac934541b99820292a0acb2303ce32d2a01d345062d4d7e96d8c429fab06c438c924b1fa905460a883768a1b14340ed52db840e3342286d35f03ae14cc06a850d074e075c2b387c121ea03fc18d88ed28062cfca0292daa807079c69f450d8836159c0d8871911621f040ea8277030214329afcb7303ce356a973cc2103ce2c0a897c9c1137a330287acd5903ce2dc2286c3f925cd0dde35f832c857f0c7c1f181a704d2101415f912f0fb21f6c28687a924ba1fc40dd828506760dda0ebcdad03ae34fca0a90f5078a06ac6d483070ebe241287ac1d7282a225c04b93a702ae) (q (ReplayFast.packedGroup 6 0x3cc421181cd03722b9a593c3bf079a508405587051f1e17967ba84671f41006e1df83cd288a010404385e500360efc1e681fd033e068c593932b1f9e0852593c041021614d41e880870bca51040d1819f03320f1c04a812f01ce50ec85c8f3b288e2c9c2338efd1e9a09047944b27877e148c0e28e2b1df23c947448f491d6606e42108367164d511e7968f5104823c02a20c17f026202522f2c041079a14c40fe85e5004950ee1e883bf042a086c2dd82a88bcb06640cf81548217042ca1d85e52882511c0d193111e92092477c5447a87617941df83cd288b07d498780aaa8834ce47ba85c1257150ee0859339287612047ba543da4ee4b46a208f04820b14d4291810525a212faa1dc10b049612049888ef8a87317ec333861898b73de4a148f248bcb042c2408df0821710d438e83d10a6a1c6c1e9852b078e148c1e681fd18b611dc2f29277256a167c2f0845f00ee01cc0368ddf07260b746eb8de51c1a042c702513b9bca09146f447a59e5a091478040ab833e02aa2f2cc5b08e611dc1b08df903464c442bfcf5104923c021b0c5bf0b7616042d3842b078e0f341b0879100a601dc03c806d1bbe37947008e091bae172ca1a8e050bf60adc2bf8e0d0e060e242f2457f83ee1ad41b8857f0f4a0892081c10322754cf68e08e1098b74ce4a1c8dfd00da1e4499c94391bfa01b402090ab086a1c741e885350e360f4c29583c70a460f3429881fd24ee4ad42cf82191f8a17840cc819f03463aec1c681551eaa0dac012932b267a316a86cc3d10a6a0f342988131026e025401290d90332055299cc1fd0b6a4ce2a1cc4751f4250e43818fc51db63aeca1d934d1e0a0dc4a1a943d288701cc22f544184863cc2a1ac71d0e321784a1a943f8d3a1962a1ece6b1e0a0f441e38fbd05ba0adc62f543b8e060f1c1e69311072550e67aa93110def091c78245e58e361c642f286f6a0d300bc83452778e3a1c6c21a9276870f1c6c38c85e7070e1bdaa1bc469045d507e38e8719283d50d638e83d1078e1c642f0910b05a6198aa19c7031f894ce638e871b086a4ce2a18c047052a50be09592e8a8531a8ca14542d8b4e3e1a4abc0290b46255aa15c49d088950a638e8717052e4192a13c47108ee3db2a12cf8708d63842a11ce0d1f3611ac7c148fb9bca3bf42358ef883b728dc0ed88faa843508423684731ed950867c584691ee1316e7988f0507a20f1c16a8fbd05663cc47aa842118b5507e2f08662a83b17242e58efca8373e3c7ba846b1bf950662d385a51f015056030889aa14301ac85054038ec24d42560d40315be185456054038c22183c561445b80c613fc22d53eb86a21902525c71914954f1e0ea8bcaa78b011c14a82190b0237728a1c35322853bfe77f82470476404a9c0c0c10979393e72789bca6bb08ec8ba535ba74645fa968c2950ce9220e14a897890bf1754968420b893a00d4441885e807300e4105505784a6415a908d1db084a4842993c41b03a9331e6c084a9198d33a63b08ce8a03708ec80d52f3a0261c8480852efa5de403c81c823b203d4bbe9778253048e444a977d133047a45f28a8c06b252517362e69150a5db105c2b388b103aa060466052698daa49a2938c2fd0851469e1cb8428a34b106492d45db8bb61172310c621053142ce3c386c726b5424603892889e273c4c8484feba34e11dc23891a49d1f0fdc7474efb87463bea285c0610a153f0e1ee8fea8a1b0fd428647cd880e1f325b3c55d1f850f3e2a08b66877b0f3c0168609077a0aa2401c40524e1110e8598442881310244014f4787e64bca1a5c1af06a23d1c1a552e78812316a633c40307fe0ff463352c386b21dc41ab4feb87ce3faa574cbaf0c3e2f2247bc8f715d1432e10690ca9c430f7c71052c180260024069502ba05608f48b64f4f9e9e45dc12190309e9f09647a75027a04e45ac1239194a55715742af855b17dd49de2f4859ea06740c42349032a34f469c23591aaa3a7472c23591d2809f013c2255029a05a409c2349028a4d30fc439c40df87820edc1ac405580aa037a067c01b001a033a91ac239049e406a8a2c1fd2289381e1f682a51c0e0aa2919c5550e713c8e1258ef09e3f3c8c78f4feb87d63092791cf2304b209747aa4f539ea63faa917c2572035441e26984c7220d451610082a496fb14fc29e8d2e966b2df41808b34a26f16ec31f5135890212f2822d04525d142e69cf90b901c544be29f853d1579441e52281eb15492d1e5a38a52a03b228c2248edd0b7a0d727f1c555112e022c32345b18b6216d41ac411d823a112a5a8c5410a7a353204ecb451a72027455849eb94fa2a3c1718ab086bf150c29f853d16a1013e027835e8da314fc29e89ea824f0fc43688738823b0fbc0b680490381046e08d92ab023a049c7f14f539ea64074122825b202d40767a9901d048240da87ad29701a53eee30a82691f7543b605e8024997b16ec8a94afd8b022bf259aca5305ea2df2551c5410a7e2b0a521ca43154607a459a4a4383da07ac5214ae9924a077c48148f783ca07ac47b4045808a32f208acae9022a2cda574c1e503d62ba286cc03f1979303e50f8c0ea19705ac02850bf87ba0f6c1ef8b04a15701b4850c041010d0d3e0208e3086970d3c1a54fed953207a45934f859fda42ac850823f04ae3e12855cfed04be09247c250a1a012) (ReplayFast.packedGroup 6 0x1a403e8f1f089f50a412f8f588633004410d832f00363dd47e086b50d963a5c1a8819f06323ee41c9d4291e3d0c6600d831913b5001603485bb000a0c1433383198cd23f22182c0691f7219bc7ec400580d216fc2dd85a10ba6006c0028fb91ef23f442f8887d10f6499495794370d1e3a6c0ca8ebe800b1684034801b000a05f439e8fc882fb1c646bf40058bf6174c21687190be221ec002876f1aee1b7c6bf40058ba617c443d92af000a226a0bdd08b0889048633385fb11aa28bc50d86df1dc501a6034817b024205f42da81d900360f441e387170e320c6437f88af05aa0e4c5418c83190231fc18287571e890e4e03e8719072635fc55c83051e363bc41d288388727191455b82eb1e821cf41c943198be60c621c9cf1d04863d1218cc5b500361c7438d87170e3207f42cf89dd11d6277c4d383010eb63d12090c0690b6a07640bd801b03fa048479c817d8d4a05f427341218e3a1c6c09088eb0486167c2ee8f1082f716d40ec806902f604cc09683930bba0c6479c82431e210c6600d8719089e1a7c18c8d750c8a35c2227c17b003604cc09683d10a6a0efc291871709820aa418c8d731aca30ac17086151e690e4e2da871d07a21c6c1df81fd0b3e252c00882a904310c660bd801b179603b463d417b803614ac1e3846080d3006c29583c702f601a418ac13108c101a6034869f09d505ee034869f285237a42da801b07a20f1c38b871903b222bc7028de505aa0acc6418c7f19021d5c708406982f601a4700417b8b6a1c7438d804122b2040c04384eb0be6015a081c3d1077e040a034cdf10b521c1403486ff1c1901a67048df10b6a006c35a80691bb6012c83b832f0e3238448e08cc703b2042e39e8e0480d3382411784f310324b3c99e86c88037042c00d80690b6a05ec45186ff28460c641c981d9062a50942e08e050b9a380422787051c11173638e87170d3e18da227c73d089d170600d817b11460c64034810b0726509418a85b503b21bfca11871d0e2e11ac7be873d0b823e042e686371ef2113e334844e8b9b199434f844f1ef117063828068889f1c5c38c87210be637321c9c39308de11ac7b843939bf2119c6f84315803605ec451831900d216d4a12870b0e0a07f438d871d0b3e1c5c080894b062a37a46f691c10846272a18cc01b02f6228c08580690b6a1bfca11871d0e361c5c38c81fd1bea3db423a8f8b03b23e5c7ce873d063217742cf8705129628d47cc87211f250c6600d817b1146042c0348df511f61c2c1238f4c82f7120403485b50036042c08286ff284605f40ec817b1bea3e5c79481210e323e7433b873d084e35842708ab082f701a4082817d0036042c18c84e1115e1c2c47d831502f50c6600d806902160414a1283bf02fa16d40ec86ff2846148c18c9225246e3f9a18cc52b078e1c640ed8e65062a38146f48ded0e7a108c6ae8ab103d22d1218ac46b1e4a09647a441d98bae29720bec1050a6a148ca148883098105ee6f482411bd9041629a85230976049425c406980d2006c0858481283501a600d810b0902509c6fa84691be101661248dec8037042c020801b00b241dc034817b1f1d040e09b813b055101a602c81f5008241dc00d806b00d2040c055c0ab1ee9040e2348f3103462c9a034c10b00b207d402090770b82086c2dd8215078e006c033852b00d2076403585350a4604ec14a84c1020a11a47dc8e6b1d7638dc24e8102820b3dd477c81a304923d2202cc3c70036019c295806903b201ac08583d1079a016418c817d020a17042da86ff089e0e4c16e85cd08ce399c7808eb7062a3ea22e6c3d1078e0b7429581d91df2397c75983151ef9041608288a28b8350842f2417d80b2042c0be85b50b8250847c7417d82160c640be8f93003601ac77e80671cc601647c580410a6a148c10c8279052a12fc71788a30932041c04494211eda3e3c01a86ff089e02a47cd8f971f3a1e2c15b866b0bf6222c2e643198036020c08580590902508400d806700d601a41df83cd1c06068c0cf8c34856b19e41598c9081573be41228f2480b30f1c00d806700d201ac00c810b0e3a0f4438d83cd03fa02ac7318efd1d6a0c647c785b5056a167c1698f290bb20ac41c980591f350c6600d810b02f701ac77e824903463d32055c01b00d602ac2348319072a09241df83cd1df2067c0bd4319877e0f340d1819f1e9205ee987835a8157006c041806700d201ac02980ab056a39ac7828ebb06320abc0bd83a71ea905ee2ea8367044a1f0c98181cd02f6067c74b431998c61a7418c4c639d763c1473583c70a5607647de82b7039a2e6215ac01b01061a9427540ab8036020c1e380670a5601a40ec806b07a20f3416980ab1c0617642eb8393074e0ad479c8e551de20c5475642b5878e0f341c9852b03b20ad475482411d610ad615a8e510482396215ace891dea3c6478884ff06d60ad46314e89862a09047ae4e03878e0f44169852b03b239ac7988ebb039a380a593cf0504823d52055c3c707a2006c033806b05a6020c00c871d0e3607f42cf85b5041e1f6c798401b8082042c043801b0b0e086410d8573010e10cc593813b026205fc1df83cd0332067c0d180ab0e0a3a2485c84691e9a096c79450b98a560f1c91584331cbe3c947a48eb3039a10844944e898a560f1c9158fc91d2e3d5475d8e371cd6)))) (q (q (ReplayFast.packedGroup 6 0x3be42fd9330889f1c7438d838793ae167a089c37f1eea16d40028f71003607f472f8387104620ec089844f1e4a1e8471543878e3a1c6c80590971df23df44eb92ca8227044c38e871b0e2e1c6441d888d09ba19247be85d70b3e282c50787591f0d0dfe0028f71020a006c2e4837f1cbe50544138881070e3c9414b8ba11ef1113e24c810709b10a5e38e87170b760a5c31f43878036096c12e86891e9237c495094190be10dfe2e480051ee2006c1bf8f2504b6097412286891e9237c477c806725421b94a0c8f830be221ec957868f03323aca1bfc52b06fe3d2412f82491be23be409782c7120e1f0407c437f8b92006c38c81a31be2016c125889b1df2209c03886e5220a0b1c4408f831efa31ec6ba86450e7a50b42f843058b4e16ac7e0410b82d20342034c0352855009e24a84971d36049470c4005860a042c361837f000a01a4013870d003614ac1e3825f04924f1c1c381991bc9009e1e3801b0a563d8c9e383870332009a085c37f000a01a47aa8fc5044a37f408583870ded0e4e34e8056860b001403483051f821bec7e2430586fe0c141bf800507261bec7b1439384be089437d8e0c860b3d7c12f824904b6382478a83051e790dfe002870906fe1c0c7ee437f8e120014034801b0e063f147c185c928323f841bf85f110fa4994a1b81a11d3d0dfe33d868700be50a47a043198cf617c20acd4190b924c4a002c0050336042a099c01b0be1042e00d809d8a560f1c9e34037a6261a3a002c319000a042c3328069006e1a7404e8fbc806f006c29583c7006e3c7a04ec0691f923d542e9873d026606646fe8f1f048e027478241339eaa1b741e38719079a3aec1c684ff06d6346204ec06928523ee42d4802f00360274410882324ca22342228159093a0abc9e28e36813b3f247aa8535077e148c38c90971cd604cc3c68e370982071c04e410b8632001433285d300d2006c2d3810b06fe17c443e887b24ca4abc445868f1d6206646f68f1f005e092ca14869d00663bd47ac8f5d093a056471382af27890dfe33285d300d2006c29a83bf0a461c64124825f04b617c443d92af11161a3c1128f1f1bbe379403294290d3a3844702909702b2375c1578133278a13040e38dd3013b109404e410b86fe097c1128f1f0d3a042c708437f8b4e19942e9801b1ece1cf42f88f5d10f61a749578f1f0d1e0664758431980d23dd47a4825f0492096c6f88ef91e4a0c1609d90a0804f009c77a4225803614ac1e3803783324f1a013c24b1bd900160028069004e00dc7ba8fbd044a0c147988fb900361c5c38c831906fe36043ae8d7886ff006c29a85230e321d5c307860d185e35b414a84c08633006c38b87191afe35f43ad8d28860b01a47ba82251f721c7438c830524fe3c12182c0690d02006c38b82411eaa1c246be87211f81089600d871d0e2e04942dd94290c6e419471b8f31091209e401a8305088a205c112878f1e0a21a48828e6a860b006c2d58fc10e123d542ba8ebb03323c7a112d4291e62006c40992af0d1e090c75d817b833237f201bc027000a174c00d871d0e2e00dc7be85a7044a3f3409285bb285218dc71f8f39091200d4343817a844b169c2e9801b0cf617c443e887b24ca4abc3478ec103323814017895704ba111471f8f39091204e4274417d9cde3de403085a72125015e38e87190592196a01bc5d300361c7438c80fb1182196415785e3006e21ec02b8ef90b4e17c433d86871e1a50a477840578ba6006c1e883c7048a015c2f882490cf6092c032817d05a604c41a7417da852068c7ac40659c0250a46f440578b4e168c62d403780d2006c957868f006e169c2d194191df23acc7bc8709048a0664a148f72806f006c957868f0cbe174c01b8065048a0924125822510be1b8402b819903463ac202bc5350a461c5c38c8df11bd237b4a1487a10e1238042608dd3238212746cd403780363be475481991bca097477894290f423c3470f867b2116255a013c00500d21c7438c8fc91fb63e1c0138f450cb2178c01b402780ae3f6438c88c10036009c3d08e4b093a00cc40992af0d1e3b0c0be8ef31e3905f6124824b1ece065c7084027804e00d410c82951c95015e2d3801b0e3a1c5c09285bb285218dc8328e4b1e8a122413c8035088a205c3c788691cee441401bc2451e39001602b80050ce6199c3378f4528523f62002c069000a160402b85d30dba006c38c803728321c342f8887d24ca4a040be8fdf1f0e50dc751403788a601a4002858100ae1b7432185eb0ba6006c38e871706fe1c241828f871d46169c01b85f110fa21ec93292af088a1a3c2448ec30c6e01d47ec849d1c9605fc787430580361c640bec73d1afd04867ac825f1c01015e034801b0e323f2439e80571f7250a479886771afd015e39e866902f90016034801b0e3a1c6c38c81fd000a167c02b830502423f2439e89de8243174c216801b0e320c642d1812086331c24034801b06323c7c2278392863300444ed80870ce619bc09d8f44860b07f438d871d0b3e004410d80570ba601a4216801b077e1c641e6831928320484273830506b6067c1c9c3931c010c1638c801b085a174ca0c8121065e0d444ed801b0609139e38c801b085a174ca0c8121065e139c1a885a1060b0c1433994291d063c946ff8f3c8b431c64517824b0e7a0e8c9918f1c89cf) (ReplayFast.packedGroup 6 0x6c09285bb052e3cb412e825b048a37e47a88f0100821f14940943b1f621364749403784f2014c002800300ae3e842d3801b1f4a00dc7d485fb0cce0264719849d023f37ac0344099800600147d280571f4200dc7d4810500a602047d6801b052a3cb412e825b1bf23d4408b887d24ca08bc0ce8e92806f000c0028fa500a6015c7d085a70b92006c04c8e33052a3cb412e825b048a19fc6fc8f511e021f142f18fb113ee00dc75b40998006001402b8fa10e3a0f441df8719012e0aa40838f01049609246fc81a31ea102062d3801b0e3a1c642df80991e5a0a5c3d08fa51c66127403488170fd6047c13c94391f52041c780824b0492020208fc5bf043230240208f5104be37e204cc25d04b602066fc92a11ea1015e38280050006006c08285b500ae016c7d482971e5a049471990c31cce1c7438d81fd0102177403893230b3e004410d83a31f6a047c7964081800600147d681050b6a015c02d8fa9052e3cb4029801b07a20f1c78082d5056609047a884551d2613cc63e40578b6a000c029800500361c741e8871b078e07f47d280571f52173c2fd80810b3e17642ee8fb11e0202647198979052a3cb416a82b3048609046fc8f51254211547d682cb1d2502660fb85a9085a01a4409876f0d6a1c147d64081800600147d280530b6a041404087a11c6612744f34081800600147da8003000a3e9402b8fa91e5a19b4008805d07a20efc15480810d5a02647a84057800600147d285b500361c741e8871b077e07f42eb859f0022017402b869b1e5a0aa47da8081023f3d4421189a68103000c02980050e2e11548a18e931f5a13cc3908a1680af1c742eb87190cb1000e00d871d0e3607f400180570b6a175c1c3405b8e3a1c5c349863680af014c02b8495092e016c7dc81251c6d016e040800300a6015c24b871d0e361c5c38c82c900b604942dd8e2302f638549658e4b0a16282c3ac8a0e80b7000c040805300ae125c16485c9092a016c332801b02f90206001805300ae125424b805b0cca0014082801b052e3ee471d87a1286216fc73781592829016e00281050e32009c7dc8e3b023e23043d040578006014c00281050036016c01383051f72015c0408f3080af009c7dc80571e0a16a400d87191182402c3d088211c6e49940344305800a016c0828d8500b6001408280270cfa1a147ec411f8592018e38e83d1078e1c6432c80fb0bc60b4a02dc00300a60014082801b0cca016c0318125052e38dc08f8e15059344141648ef104ba096c6f281a31de90b261258245049237a40d18f2082f7388c1228e1e80c7016c332800300a60014082801b0e3a1c64358810700c6047c0bd94311c3e092c1248dd30346389a0bdc3d1078e394470a824b04920a546eb8e590c8204d41a580d0823f169c2e493132829018e38b8fb91f9238dc3d085bf1f821c846c3405b8cca000c0298005020a006c38e87170e32016c03186b1020e047c7dc8fc91cd616a403482cd10264abc33185df1f8a1a3c75d817b0e123f043908d6a82f73c147aa824702f5047e029801b069d041e16485e30cc5018e029866500b600d40018005020a006c2dd8297069e3cc47e4811f00c639ac8828f0480c7014c002810500361c5c38c8243048237f47aa92a125020c147e08e97088a13cc40b8d911b1e20ec3ac84de80b7018408388288007014c002810500361c7438b81fd0006016c332837f1f9a04942dd863f1c7e125c0318fbd069f172487b40638e36274c2f9935880b7000c0028053020a006c0138fcd092a018c7de805b1e7202063418d6880b716d40138fcd092a16a400d87a11c7e00d40348817103a1e3c3c4834f1c0a016c08c8080869f16d43d08e3f0a6a14ac291853122b209e41a78e71020e0224054434f825e0d3a031c0530006001408280271f9a125433e8d8480070014082805300c6000c00d80f5004e3ee43388d7082270a5409a8215246e0342013c71d0e2e4fa2001c005020a014c031801b0e3a1c6c38b81fd0cca044c2dd863f0006275c9ac400380a604940028105052e1c7438b85bb0c7e09e4001801b08a6125c711825b04ba09147138dd31c3e4a0495080410bce009c721821b1c8e13661978dfe88a70014227c10500363592001ce371e62047c0014113800a0414029806302261aaa1bfc053000a041400d82b48227014c00281050036044c15ac4951ac9044e0298005020a006c7dc81130cca173c00281050036011c14a942f02f9018e00d871d0e3607f42da83870b6a006c38e87170bba17cc31b80f500c61e84089d2831c75018e1e883c705aa018a07ac4950cd63612031cf0d056a3cd2029c005020a006c38e871b0e2e1c640fe837f1eea16d40298f790c6e1a4c7be8f8713ae167c2ec8f830e7a35d2029c37f1eea00147b8871d0e32014c332866b267e3df2029c4531efa173c002811306fe3dd47b88105003635942278499112238ac413808b20164b4c77c805300b6018c2ee89771be23acc094818701e9114e089860906fe3dd42da80051ee2041438e83d10e360efc0fe85d70b3e004410c84531c560aa424c869b13e5114e1bf8f750b6a07f438d871d0bae167c008821b0432441477c8005020a0f4429187a11e4a090c6f88129246e381a227c37f1eea16d40028f71020a006c0fe8d65093238ac3d08f25089e170c2eb85dd1efa)) (q (ReplayFast.packedGroup 6 0x1949a688750332068c1c6406580ca3c4412481a31eb9019600d80598a560f1c885846080a7001421a800100361c7438d81fd1bfa38146f885e10b3e16fc70480531ba601945d0887d24ca08bc6ed80811bca09146f482950c820d4402c40818bc2115a032cdfd0b96171c6f28e0d00f2223c3728f1e80a7125433e85a30466205c93287eb10fa17c42bc85cb0c3237941408079111e37a2002c00500a500de01b823280a700046f88495098a113a019c2dd0f450016000866b0c8618242628105003607f4020800500660b7c355806505be01b43358643086a0f441df83c70a46014c04082d912e6091477c40818252022c970802502c20712029c2df0c120f441df82a91c5612641408c38806700cc0294037a4ca00da032c4951ad1014e0028041000219ac3218609098a041410c8053052a3c9435584951b09014e020821904f2168c000801b00a638ac24c811710fe50e2029c041043209e42e285a30002006c24a9439073e00de43e8ba0800b0104000866b0bf6182400d8f750b5212540028f31006608643d08279023e38da019c06d0f2100163218001098a041400d82df0d5635a2000c00300020014304803300a601947c780371bf901962da93391bea45640ec810301023e5a029c03300020014001801b0e3a1c6c38b81fd00a63db47c7842b0b5216d403284550e123a347cc822f09e6204c04e859f142e1c847ce409d8b86175c2ec85dd1f2e3e6c77e85fb0d6a07dc3b7406580063d34032810104b23ca2032cf4d0bba091c77e4053803614ac1e38edb278d00ce019800100a6000c03282251be9019601b80651c09014e01980010006014c7cb825d04963ca41c98efc80a700cc00080532622092c788405380a64c44034c25d1e45014e38e87190bc250fa019c0010bda014c04e81211e3e00040298121022202742e280050cce04cc0ac926504be00142d1801b0a560f1c7a4802f00d200cc7138489286211820acc5c50cce168c00d9094826700142d1801b212a37c400285a3003649940348dd306c21e82090c111013a171400286670b46006c090887d24ca04cc384931102fa37c47048069045e374c0ac8dda82fb1c2493280050b46006c1258ef91e2a01a41178e1f1cfe056614a93ea826737a49888f22824300142d18132822302742e280050cce168c001801b1eda3ca46fa81112116006c0348e2f052a450c3208f9906a208bc746411184be3d3204ec003006e3ca409d80818082190c00d83d1078e42847188efd1cc60b7415b8c7a806f006c29583c7006d014e00080050c12014c040804100da42ac081879104310206040825d1be1020600080530b8a001433385a30036082c040825d1ba6450c704908b003608bc6ed83612501020616f85ed1e3d014e00180050036168c7b6820b1c5e091412e8efd1bea01ac0bf40058006006c0298f6d1f2616eca148f2901023e3c04e8df50082086c19781111f2e19cc12d8f4d25420d447cc80051d19044604e8df5197a09e40928e2f006a02047c794291e52006c34a8027091200cc40b878f10d2398c882810b848a3bf204ec0811f1e50a404cc25d1e510206a148f290b76173434f80811bea090c4578efc81033ca400d83d1078e010408881d91dfa3e5c16a82b318fe19dc7ce405383fa10d499c80531f7216eca1492771e623c141218dfd008201b485590d904350196988943480a7014ca1480651c02006c090824b1e1a17a44fb809c80cb04ec8554053a622006c29583c700a63bc4125803700c9014e00d852b078e091412e8de5006f0c548554001800607f40828f8b26723e840008fa50b760a5c93b87a4800300dc7b880031f164ce47d085a7003600047a880531f52045c43e926500d238cc14a825b1e59014e0008f5100063e2c99c80811f4100060018f8b26723e840298fad006e09e47b88dcf00361c3c04c8f01269a01e41b183831f6200044428fa88003171c35a85a7085617ec333811725f621f443d87410e7e0e7c9328871266e50e430b81f9000207ec373849109361c8c3fb84468133000c7c580531f5a3dc404c93391f42092c0ce8df88133026499c8fa10b96169c00d87191d2608bc932887d0be2045c33288c11f51026699c8fa10b9607dc2d3842b086a006c38e85350e360f4c295852303fa4ad4940859f1f623a4c2f086b5045e489c7d4405380063e2c99c8fa103fa16fc93b87090afd00de0018f8b26723e84082801b006e38cc02b8fa51ee2169c034926510fa014c7a881171f52020612d825f04923cb46fc92731e01015e38e8717226d014e7b885a700d2499443e87031f623ed42e38318806f000c7c593391f423dc400d8125008e19047d28219065e16fc7d6803706a23a4c002867b1f6900de0018f8b26723e84082810a800b169c11786cb24ca15ec84a40038036001408280530006015c7d085c90b4e02047d680991f4a00dc0ac8e33008e190410c810b06a23a4ca1b881324ca4abc43e817d1e5a19fc2f8417d8b92006c38c94311cce425c7d4913d1181042e02382190c820efc1e68f511f8e097c12d8df91e5a04d40854159800a0414029800300ae3e840408fad013200dc7d285a70b92006c38e871900d2499443e8159231e0d447a8824904b63c047968117020e3ea20acc5a700d2499443e849d1f5a1c5c74984f31866363c30785f08133) (q (ReplayFast.packedGroup 6 0x6e20981870742038a00cca01020a26cc00d831913f6019400d82cb077e26cc2c78019141e500c30f86dd13320e949e5818701da4a4c1c740659196211c00d82cb077e07240be86d100ca15ba165c9b303da23ca0e4c9b3059628020bec1c902f9113e07693ca888f210c417435184da0c2416c4065898a01941a84445882e485a21bc4d10132205221ac55d102910ce05f82a288471d649b343cd9dbe08f412b918a8707097c12a9012806300c41c1824d04a208e48bd4383870608ec7c643c78dfe3e121dfc55d141d0e7e236847920790e4e03f923520550e1e8849119048640221c1d169047e466a1bfc12f000d0d86837823f21010d4e2638bca86a3279c26389d6869f44a48b08245222d0d2e04c874886331d84507417fa08605fc824406381da018a16ec10f2735019621b843300c905fe234905282674f0c9e040658aa605fa00fc0ed1161006e18c801b003e0b745e5834b06a204cc1a78065128207944e241338b2a161c099406589a214fc3b1860d06a624e449b89290ab6019495343538a7e157c0f2856f094e26e44318955116a15cc3c3898686a326b40f2892c869f251c0f289ca8697006c00f82dd08c50c6600d801f05ba118c0bec0c1112e05f216ec5950b1e0276458809d01a9007e00f83050836159c00d84eb086a10cc0ea8199140a23cc4eb84d705ba412c234831588e240fa182c6ff0a65007e49981e311e5006e082801b003d0b7621a843323da01648ff401b803626cc165c1eb1219006e4d9859d0392006c2b38e8f0a664c9c36e817105961d9c50542cb93ae279c4fd89f5098e156c3cd925f254d0b26103800685871d9c768415988320562082c9b30037079449940118036004200fc01f02090ad600082c285671b7414bc413030e038a119c3cb02674b14099422f8bde1a42082c567020908963169368841718ac9b441d98aaa0fdc9b48e7503b107ee1fa862d0e6507e61fa929083ef081c17a911883b318b43234107820e474c81b41c9886e10cc2a984e102ff030425d417d8b2a161c21b84330aa6030426086b30c7105ee997834282b3194c16c41338c764da2090c3f70391047e877824f21f904662a993a4822f22a430688bb022720c425041118daa04361f8835a82170c8c20a8570820f40cc2388477238d041628a810388362482080c3e5248a1e1a07ac4151df5037636e80ab8aba500a04ec0ed0cb9026694d856e81031094213919480f314740e240698ba6116a032ce2110c5018e20b922a80b311dc7a1405783f207ec3ba40538616037201bc7ab108613da01acf4f204d00ce2c0858b0c7500be7f59028804f0fa430785410e55006e128801104aa4662008d1d9049a46ba002c3b70381000e1769294800312040019311000a000c99c800100d24b42000c01100064ce40028001098a041400d81fd004e3dd4782802f0b5212540fb8445102600d41238f550e123f040298fbd0066174401b4053886a1c7438d87170e3217842cf866311820c3456187211f9100ce7358f0507a20f1c0198fbc806f3dd42d4842b006e3ef42fd876f0d6a50ca01bc2cd283d00d60019339000a00042628105021a046473594311c6d009e002802704963be2013c0010022001400d906924ca21f4125825f1dea2e842e387031e3100460088003004e4c4478640278022000c99c8fb904960012008c01100064ce400084c5020a07f409285bb052e49dc013849702f638da013c1fd000616ec93b8001098a041414b93390155004600084c5020a009c7bc82970021009e0019339000a0004262810503fa009c7dc85bb052e50f2013c005005e00042d392a924ca21f4001800500021314082801b0022097c12582971eb23c343818079111e017c7e685c70ce217c2008c01100064ce400281fd1e623cd412585bb24ee3bc2008c003267210d40028001098a041438d81fd04ba090c7dc8f05004e015c2f493588007001400084c5020a000c0088f8f006a3e4c14b8098806b000c7b680111f1e0004002801b0e3a1c64834926504ba092c43e8f291dfa041c08b8f96802300140018f6d005e00042628105003607f42da80351f2616a424a8445102e1fac008827900a600dc7cb40538cd64d0a008c0031eda000401a8f93092a0014017801b0b52111440985b508561c7438d81fd22ca0174008859f0bba027477e8f99048e0d4c7a640058002131408280030036001499c8f6d006a0ad47c940378e3a1c6c2eb89d30b3d00d600193391eda16d400084c5020a006c38e871b0e3207f4092805b1c5e3e5c24b8f9d13a6167c2ec8cdb1f350016001801b000a37d47c7804100a601647178063000600d47c9806b283a00da031c52b078e021c097846080b3014c0208001098a04142918112806f00040018f6d003600da029c0031f1e3ca4085800300023db47c780351f26131408280531f2e1aac07a4053800600047c78035098a44143588062806b000c7b685a700021314082801b024a0a5c01380571c5e3ca43328279006a125c119881724ca1e3c43e88691cc6042c8828f970b8a17c2002c001098a04140fe800500a6089470085bb052e49dc89d4053800a10d400084c5020a006c38e83d10e360f1c0fe8fb91eea04942dd82971c6e49dc2cf8f31092e3c142f08fbd05aa0acc63c400580360014029806500b23ef2032c3c7079a) (ReplayFast.packedGroup 6 0x8342df407980f207523c7c5930c751e36375832b071915262a4815b09f11e2e004845e8e470fdc91945d183a6074428e85d0836706cc28583bc8e3b07d425e467782ae06ea008c01100fd16b627093808b4f0e8c2d344738ae63d1a1b8c2df06e1016623980588b1f0b9c2c744ab861e1e3221ac75d0869042e1d1810a807316b401c438b87860e2a047c4ab011d009e3b180268cbf1014769433987c20ce2199c3e706650dbe389836e8b4f10442d344098ac21022027c785009d16561f488868b1f0fa471643d18746163a1c5c3d10b290d3e19586c080334c7400c88b085ef09b446e40cd840607fc1c5405b85be0bdc02d873f069d016e3c582f705be197c02d83f30f1e19dc391405b85be08040fe82a3019a02fc02d897111c207b44bd405b85be08040fe82a3019a02fc8a28609005a18bc2c481ff0e3a105c92582d51e3a016c1228fc8819b4514317820103fa0a8c007801d019a19dc3c7465f8f160bdc16f865f0f1e1e4416f865f0e471c8c47a88e503d6235a3c8c65f0cef19dc334478f91fa25c40f5897a8e7f0fd439f478d81863a523c5c2e9135d1e2638582388edf1c5c9f6464788320f52219c3f308650bde16f895105ee0ba446f89490cee24740f28964869f16442c482330bee08e20b7c00f004205ba11cc1ff069e08e48ba823f237908e611c8251231518e60f589fc86e307fc0fe83870472093c80b42338e820dc4323823307ee19a2119c7410c8e08ca1b8c371137a18e450146478b2e164404e46398e82165c2c887690ebe289c04e86470c7219a2323c3b7046708cc334416f82de191a119c7410b2e1624119474191de26bc0f689fc868f0e5c18f83468e7f18b48a247378daa227a391c91701fe07b48f946d983fe080436c43718e460dc44e147238ed21d744e646498c92260c1cd898085ef0c0417b89508d2b1a5435182d68e3b1c7449288db03da24ea38ec71d03ca078c472471d937a078447a471b8b2e162496292250c6d1b6620c86d88e1f1d6430f438b874a0e2a37bc30f02851bce141895c8dcf1c0c37d835c8587150416146df8aa24dca36cc65305a919de0ff8201082e19da368c71304d219141b746b58e0614ca1b8c76114590da63b38761146104862aa812086cf1ad41b3836921f90d9e1b8836722d11ad68d0836722051a3e0ff81fd0d0f44a49ae91a28d0b1fe43f08207068919ee3d7921e8cef03b4169434f83fe07f41a7427da266467413e907a8cdf409411e91688cb319bc4fe81eb03fe080c4c188f70d0e056c25a89950d0a1962337c647033207fc38286fb071e19ec0ad865983fe07f432488ec8c8f191c32c81ff03fa1c147c246598e12191e33b898b0cb2191a334c8f71566245232cc1ff03fa19a47f98ff5047e1962334c1ff03fa19bc85d824b0cd119be11e82570cdd1a1e4dd81eb1225196e3af92e28c8f16442c4800f002e07f43238915034a49ac9a589d90cb626f40ee893b030e26741cb90d508d6435a323c64703d606940ff81fd11ee26ec0c389951f0a1a160fe86ff060a273437090c921b60cf487446478c8e06940b8891311ee240c0c383051202246c1cb831f0ec24b8a33bc6770d0323fc33dc98d03d6260a33bc15b121119be38590cc8cd31c2c8634667917622fc3e8880f24f20ebc214465f8b2e162491283f30c6e451232dcffb1ff23fcc2348fff0e161c147fb833d200119663858ffe8c9b193432c90e308ea437232cc46b08de437a326cffb1ff2119c7fe464987320e744ca464783fe07f47c24639835e1c5c1fb924a856f0adc4ba46218c3618843a9851d0a52499c1dd86068c430edc1e192670a42181a2c3c587251518662d088b08c2f2ad4269c4d309a22b322fdcac114e229e43068a7a8aff0b642bf82d28be30c8c8334517893e145c27b427584ea18822f6c41701da0742081c567020517ae376865723490dae17192b28033039400c411584da0b4c924811505450b062aa93692776172c160436786d60d9c8b94369a2060da487d45e58e6a1474292875124960d522ead22b0ba30edc0e345cf87e24e4a2e6c675197a12f22e5c3f527de1434933862309b9172625e843900fd171e277855b0a05170e0c181890631053602484b7089a16f439c408f8bfe023c2434019803205322e0c01925d9049e00c81268b7f006472945b580322c3a022c0190089062e00c818a855b006415645ab80321cda2d4c01927f9169e00c88a08b47006447345a1803233022cfc0191495167600c89d48b2b00646e842c580320b122c7c0191d4d161e00c86f288870064221435580320d522bec0190af915fe00c8e408af700649ac4579803219322bac019111115c600c93b88a6b006436c453180324f620dec0190379142e00c932a89ff006442c44eb803243e2273c01925b1137e00c92a289bb00642cf40258032009226cc30d05ad127623688b72829126e1d19286892f01b493585812571118e27784618a8e42ca22dc0430895115e2ee8ee888ab01ac2c0929280df0064208826d0646200470d81b5077a4a5c012806f26150d5e1e483bb06ad05f60be9401160607745c54453915a01fa1dfc20705110c6600c80b121d90b2e00c80b91149045600c85bb1c81029e08a8bd3014e2d4a0e4cb030c222dc20bec17d03be079457d417d95c607ac5c0410587421eea032c3d92675)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146a27dc4fb0a1213f22cbd1e120a6091c8c545918b2247dc23592008b2311dc23891f08b131a2c395854b14890436191810c8b0f09b4185929e8afb10bc218879c8af72ebc54c81e319e9037e06f8f3a8af30b2c65680948aeb0584165457187b649c229ac3f71fc514c630493688a1718b435644ffa05e091c8ba44eb826a09cc04a44df863e493226ec4190612494a25cd2c5275200cc9b441b38b6e17fc012400f801e06ca00cc00f00310f4600785868727003c2e14387801e172a160c00f05810dc6007861880df003c03742cb801e0b2a18cc00f06310da600785c0824f003c0934045801e01120c5c00f03150ab600782ac86cf003c2d54355801e16a21a0c00f0b4d0b1600785a2848b003c2d04239801e0b12119c00f07a1080e00783548403003c2be41ff801e15ea0fec00f0af1065e00785748327003c2b8418f801e14d20b7c00f0a6104a6007850a81fb003c27f40cd801e13aa04ec00f0d6d016e00784de804b003c26e4021801e009200ec419082a08c200bc1c103860edc28e81d4801f26bc007823905ea016a007c021046605bc04e80210e7e080c00780170f7626d40d193a70cb2240a00bc19f02dd003e0b7819f013a063c010873f0406173c07e868f019a003c00e839d131a1d844c9400f802e003c0b78087004202742cb85910b1207fc100862b1cea13849a586ad076e12f4331812905a5033600b800f02de02740ff81fd031e00c404380210e7e080c2e780fd0e2e165c2c885890db20334324801d0aa218ac73a84e10dbe4d2c35683b70df212e42949304803b027486881fd2232003c00e93a70b32034c0dc9072831f068c0b740fd85ea03f20b7c09d00421cfc10187bb02de07f40ff809d031e3d847b2802127764da4383869f070e0e4c2b684251379063e010809d0e7e03f417a809d00421cfc10181fd0f76260c103818f0482090c12283710e1640320c7c1ff03fa401412c825d06e21c2c88840fd813a254402d896505d21d844a486d912dd008601089af05ea0ba402d80fd013a0da436c859a81fb25fc3b3897a804303f4010809d03fe07f4385819d1ec103f604e868f01fa0da4066866f135d03f604e818f070e066487e868f013a005c00e83690b361bcc36c80fd039a42920c7c021013a063c3478369019a26bc337838703224c7a0c7c193031e4c7c1b44193832600820c7c09d0f11008604e81ff002e00840fe823906ce0da4066818f0a660d040cb87011ec10d0604e81ff03fa00c437c835d0c9244641a090d08c731c141ae436783fa07fc04e83671ec202740ff81fd034600c21b3c239013a07fc38586ff071e0d9c4ca866913450d060fe835d0c7e0d0431c46698ece267231fc09d03fe45c411d919e8c73260c4c88767131908e604e82390e161a3a15bc40d2459033620a80cc813b1d0404e830f12ba1d0404e830f0b2e16240fe82b70d4619a409786810c7e001c10386388d031d043348135112e04bc15b809d0d460c3c10181fd0f76001c10386808cd32c6c15b809d0d2e035435081ff03fa1f0c7c2866906d2225c1d3816e8cd307f404e82b70d4207fc7c287c316361a5c06a8741061e003c00e83690c56034c38493ba856f0adc334809d0e8204ec35287ea856f0adc33481ff230a19a415b81ff232215b44fe42b78cd2208c3a080d7013a0c342cb8591163622c43318821056e08ec11f91e30e164852411c66903fe07f441192ef0e161faa411c6690e8207f4097909b047608fc856870b216120860ff81fd2226426c15b91628fd707fc0fe87c5a76e1f148c3823d209d1f1612b823f203d1c6e10383488cd319a430493690e3612a40b7c16f136a243c0f58a108e3726bc3a08669026a225c38d466f8736393c3b389a28cd31f1433786090e82027418781ff03fa0da433488270fd6208441481e510461bca414c9c70c2a26a2413c09d0e82162400784e126964e02334c1ff03fa19a4411c41b0ace0c147328f848fd728843f589648f8b1d04337812f0f8a0da2410c741013a0c3c4a8876712d91fae30a89ec8de724944a18767127519be3a0809d061a165c2c8866f0de6198c34d874103fa07fc1e6812f0f8b22c458d46f38e82027418781fd22ce1fac09a86f3210d19be4108741025e208c09a8609013a0c3c0fe87c520ba19bc4ae47c58e82027418781ff056e1f144ae482383fe07f488b909f056f1d0404e830d056d20860fe81ff079a1c2c40946398e8226bc4c58639121220761f783ca8cdf42d4141909e8b3323fc10388f8813b16643a085970b2219bc04e86688cdf16643a0866f16361d0400f83128b3326bc2cc871b8c7224222ccc9fd0e8219bc2cc81e5125e2074189466f8e3619ba40ec1ff040203b4455481984d23e7a3ddc3a70b9d033637780cc8b37165c2c885890b361eec4de8a210eca30a240bd07d23ba12648f34133a78204cc9058477209919be10081fd017e19ba409ceff22fe44e411e903a900308ec8c547f7a3c245fc11f91388fd707fc0fe919322ce08f482c47e187d24d9c30a927a8f8b0a0c83847c383fe07f435083cd879a3b7c88b824b22c11eee3dd89c30ec6271a3ddc7670ed228aa1b4c36921d51ebe2a0928d0f0d1e9645c88bf0fca203c9b0466f87e60aaa1b4c369139a1d644e3438783fe07f41c383710cdd1e8e3b08ae08f434c6c9d1874c8f23) (ReplayFast.packedGroup 6 0x226e30380249123224401046f38de6165a44ac4d7099a361218ad04b00b20c548f64591880610349734211842208da0bfc59102fd22462739154904f02cc413488d899a3622445c26d06160a8a444c3c31e6e139a443c43d1a4522062668d2c90ff14f429f8bce90fb1b1c5e7487b898e4a9a43cc4e707a921d60f28a6090e3078c5de486983da2ef242fc51108c11e8e42f87670f45217e5588759155d21663ac8d428f1f07a459c414f829e453439185850f1d21569dd81930e0e1944357432d8aaa0cb2150d3ab05421c8a2c3c3f50c5a161c0fd46218ca618849d8851d06f61bb43748829031e43ca41cc50d040520be0ab83469053080c8d24337a4ba0f641ff8269066e4fda413c0c50041208e28680d5104614ca196c38708320fdc0d787170916209c9dd93690d9a1b4c01982c50b3a4bf40a7832d019e0482413c3f7277618c41b386cd104d0e1e286838727de209e16286ed2349208e37482c48d7b1af40a948218ed2368a3ffc6330c4600923f5c41704da0fcc3b980790b9609141568f57245501e60c0816100f11f0e18f92de8f130c2c92b47778b96149c0b088948e7f368439f8d3c8ee70fcc4f8474182d60d5a39fc1ed15911ce632282b68e4f1f4435fc20705091ade35b86be8db708c42c685810db63dda37ccb2d07322c82379c25f2441197632e88e88db3151c9fc4017802e1ffa35fc01710a91ade00b87768d1f005c3b945958a8e1b1c9f9450f85ca09a42ca4339916a1c449fc87270a1e0ce217bc30b05ed1a0612291468cdf133425346698eb21d9c6ab46599d960ae230cc3231c9117fe40892390ae1175605193b286b318241ac8205051917462ef932d0951173e3f687d707fa0ba41108ed88b830b2c35f4213842638922dcc3f5078a11243c285bd0e65005e00b89ff03d626c22d5c269100516a63778fcb0a4e0cac97f92fd0c9e192c0c790f300490cae19594088a371c5c76384a907e21b5428f851d0c4a186c2f2820307821b043a6864f031d142632586208a0f18cc39c45019f0a3d4c1878674818f02d40638020894b0b2c44b401988360062218c04908a110be3258202885b0ab40ea414d823203042a98e1d02c20532215c3f3256d005e00b89f886fb4d9c1719410839b1b7429940179216005c2e04189830606241654073855a074200bc5b900e6005c9d393d302c20734217842b126a3d6c3248a1913361c4c4db86e10ec20df2215d3a702ae10ac218842d09ee20fc425890512624e9c0b093d31eb6192450686e1132d10be9d3816102ae4f4c2158431085a284c49e84f71eb6192441f8a29133e212c2b086e10a01073630c8a130a8a27ba00bc0170a76141c2878a25246e14245114017885610c4216801702ae059c0b081cd128a288c50a863f0c9213dc45889a5107e28cc42586e11209073600b816102ce055c2158431085e1c4428d84f7107e2114424884b10621e0c2d58097017e073449585a9123d073605f8097039a17fc25289ee8b5705a40b0816702ae16ac49e898f0c921b1c4cf8347137d16ae0b4816102ce055c21685c702e217542bec63f0ba1146e50989350c7e1924458899b0b562864370837c802f10c4216851b1426285449a89e90ab607340e08017136e0fcc0b8876712c6140c42893668a37146c51189ef127a15f425289be8afb10ac21893970382263c1f986c712ce158e27a92bd0e891296215842f012e02e405680bf055a259c2f6861512fa129443c93b28a3728242ad8431085a07349cb81c107e6146c426850302e2005c49389230ece15f228dc42b0862210445a84f50d8e26244c2894d0ece4d9a0e6c097017202b405f81cd055a4c7c4f2895f085610bc30a84a5106222ec9b384230ece273a0e6c42b085e249c48f892b0ece146a039c5b90b9e158c50481cd0c3210ac2188897274e05240ab857509ee01cc41f45638b72073430c85cf085610bc50a89e9112e4e9c0a480970aea01cc4158531094901ce2b181a9086210b4217884b0ff601cc28146198a7a14fc4f44073885610b403941cd8b9e158c0d4842b086210b42178a23142627bc44b93a7029215142ba815709ee20fc42587fb0a0601ce7b581cd00e639722e7c563035210ac218842f0e22173c91b93970ae614ec04b87fb105617fc0f289670b5227ba2ffc42b085e254c2d489aa8b9f158c0d485cf0a13284c284898e8b73154c2e080c1246e071c44b81191c3a0ee41db8161029a27fc0ab85ff0b72175649387670c3105360e383b70c7e07442ea8185029a0ab231fc0e90c7d19269e583b10c7f03940104619886224d423089228b73156c0ab842b086210b44a28a151392006429e84f7146616e441f871306fa212c36e86e10a0626940b883a5071917fe2ad85cf03ca27222e7c1a903ca26dc28489848b97105c12281d08afb151c2be45098e2210ac218842f0a8e1b1c28445c193fe17044d845c3855a4c7a2e0c1ed11e10ec607493c886fb156c218842d120a0df43bd83b1275916e63b38761146516ae50a8759143116a630a84a4829b14a42bc414987ee15540a68121009a052422685b90e4504361d1810c8b4f1b0c27d437d886210b41be449f893e111c27b45a38d5a1b340fe45a19c4223122bec42b08621e1c36392be86fb15f41be459b86de1f2a2ccc78b0895146e9b38615117620c42524509a446)) (q (ReplayFast.packedGroup 6 0x203c0328cd116ba26561919242931b0a8431e9157132a1d944c64995854236aa4c9c1dd16e526462b8842905e22ffa4c7c8b5115236aa4c6c3130606470a150c2a1131a36b208ac5ed082e03b40c0818502290e1e20c8386931b4b140a8883985822f720a8c3f503620542160c1dd16b90a861508da8857f0b8c15f86430ea50a8641c82a1003e36b2150c839131a0b045ba8c510aaa225c9d3923705fa184404b81570aea339415080832706347c1d28227078e4262160c41916ba06bc2aa93a7246e0fdc0b0832b09724eec160857720bd20e641c898f1b5a159c45887c11886323c06b889d01460bf430893b30f961f5c99992f4931f36b47ad8b5c907320e44c6c1dd17b920e641c8dac9317132472b483990722d742aa8897274e48dc04b815726d24eec6218c8f19a2342c30486c327664d941a3483990722d724c4c16302d6008241cc4b926d21ffe99692fc870f0e1c28e93af0ea2195441c432b9f961bbc97e83a50a4e147432b8655065600943698fd50e611cbe28f86230ffe1cbc41c86c089f730840518b3e888f111c27d4987887a0ba48d448c38c2a230c9b3498590661f4a19dc7e1067611824c1c61526ce028c461c8c31175197e95988070fae1fb432f498185be051a4bfc61107b613524bec65306f61bb44f0497b8bea18a435845e18bc21172427c2cb038d1f7e42787de8bc3510c2f0931105ad25e62a586b692eb17d40124823966e1da45aa480b9016215a2e8c27300410546411841b01aa14cc98f85d1014a0544722497196821d8c5a1496f8f4e212c3cd496d8ec6350a4a9cbc50ec62f1a085d2fd01ea378408547ab85c23e9a37ac3f10daa12a41d183232721064610386f482db1e9c3d589530ff505961f980bf061e05b40e086b302ca147431f819092cf19a46aa421d843a2a324b2c50903f207ec28e850d10721b343a6864f0049258e2b3841b1bde22c24afd28d27ad0a4614883568bcb0fb438c86d50952143431185e492bb0c2438c84191c3609b41f681592632039c00781290e9e16d24adc27312711dbe20b894a81c70c8c20981b10ede09bc1f68e4501c5255e0ab810c92ab0f6417a8207251e0ecc1a1495390860b6a086c6d5021910fe686843514fd052e0a5843e92a334f42b7886124520f4a1dfcf2b10c1062e17c83be81c70e8c36a8e3d24c2065c0c580e28323074c0c8813c929b1a549b4494b81da416c2f649498c3e2caa1e9c61f19dd08ce2ad8da680df08cc1e9806e928f1d846d8411586120d4409483f524a204524a2c761154d250e13390f0928329ac3b08a5a927b24f4613876918a924f63b0875d18451d663ac876716f524ee537876114f924e620892cc8c6f0fcc05f8309249218dc1f9826d017e23e2219c30d035e0fcc13680bf046610cc47c927d038124de07380eb004124d63b087691b611d665a18759168901be1d1806e926722d4211493189962f7a497c4cb094d24b630884cb12521f4c9b6492b898a15ba494c53f108e20149bb477d863e1df2493c4c70add1d0e2ae80990e852496308923c9247132c5af4921898e133455a48a1898e35ca084c40d0e260422440c62912b5209e3068611171d1d5e1ed83df1875048e3ab81228f33220455344e789ce209a2e7c39b0b9d17fe3b285fe8b8300342e046b78eca1ada10ec79901fe0872336c6830cd9134e2698616912b225445042a1808e0a82196c621065920661738818923f237c95248d78802235a2c3ceaf0b0d0cae375832a8cbf106c32f466787b6199a001c40d00050b060c982c080df0fb4037491d87fe0ff462e491b87fe10045cb491787fe100c547488d911a2b4248acd2d098e348a489cd41099634b235bc60d27f110fe220843f0d6d243e67c9367182124362af8bbc86d70f6c1b5437d87be0df237bc1290ded242e6a18d3b0f5e32c2484ce731f0919ee1f381a7063e19ea0b6c3ef02da070247acacd150e1914568479998360b9417f8c7289ff19146a042599a8634b44398c1a843b0c1c3cc82fb1801048610e804b008e0482121d0bf11ea300a120c241234645fc121903a848313fc12c824090f3095c894437786ee21e212ec25d0486462a127c25d049e4582482c2312636177435449038706414a480c5af25ed23fe28e931691fb0f240aa84e690030aa447c86368cc34e8c73986610e191fde03f87f7206a08f48bc47f784a6406a379c7f71002092412a91168b2f165c379903b049645fa47dc07f11f6095411d918291f7476411f9178900320048b044c18a3a14a42604673a36619b49038673241919b6336867f24110906120902291f30aa42dd82a2904f0084413809491ef2b3c3b38aa691eb0f941f18b4291e74de49f9485990b23512478c7670ec236ca477c3430f0621b2476caa70ed22b3246fc8df0ed21d843b38dcc91d71da4473c7671b5d23966a088e18eba351246fc8df0eb21d746af48df9ac21d8c6b148dd99e233b421e8cea91b7135c6a040db81b62ef22dec3fd07fe29fa224c2710049013e22485bd009d235e20183fd176d23562668b4e9183150c29e8b3a916f150c29e8b5891571ebc6a140db81b631aa448c5f30d322782240c481046d134e26984d71ae1141e1fa86d30a0d02de44880b70041229624093250555228656684cb1575191e38c826d0c8d180e3018093090d227e26b84cd1a69) (q (ReplayFast.packedGroup 6 0x28c13482e307b20ffc38f80030cca347c1cb82a50ed6233c96e84e70cf636f2273c0a304d21c541108207050a1f3c3e987c70fca1e0413193df243e169436442a584d20b8c1ec836b054a202226ac4a516b90dd613482e307fe1f643f782bb0e7a0dd2252c3d9065e15541fb81c5112e4eec0ab80970d864ab424cc3ab0e35124e1a383ab84d20b8c3f387d10a620a2a16dc2db07561bd466843ab98860f74171826901460eac6ce4337882639220ddc2e307ba069c3d4833703750b6e00182db16ba123e2458cd085b70b6c621422d83260e9411642db85b62d721bcc07f093244ca16dc55507ee071444b85750312025c0ab83d926d24eec30486c327661f3c3f2871b0c4a186c1ca8193045b065c11642bf991e310c2d4889d05b60afc28d8cd0857f09a417183db16ba028c0ee8379057e2f8c1d5d21f0e4e1eb21bccbb31a2622c406a921f01ae190c4f142bf8ace22c498f841b0a66035c0b886dd057d0dbe42b87f325e90b6e2aa848b07ee4da40e293bb112e18240ab86c3012e4ecc3e787e519a20d1c68542bd872e0ba432f42a5a4ba1afa107c3970cbd048e184826d08e500ce1038cca8007360c69f820f0e76000c48f803302460a946e38bf10a96113c15b8dc11a36455c2d0861e854b0a945ee82b7861209b43b742a5880618f48ab8dab07be152c35b88bb117e1f44407830326420a942278dd8854b0e548e18b8b133601945d4899515de028c8428289026a415a091c1231b51072621091e8824700cc10784030e76000c48f83031b560f7c2a5860d0d6e4c844599229024607246ec412397363b9c5f44115817e18fc2be818509cd00ce10784030e76000c48f8033022a048c136830908e607745b841239b8e152c1ef9157189a07745b882f526420e541cd839d1a36265467041158e76247c08a826d061211cc4c9854b0c1a1adc01688bf101e263418183ed1e8a24e44c741158e76247c8ab81dd16ba0c0c2018dab07be152c9908395282e26546ec40e382ce070a019c20f000636a42b28dab07be048c64740039a7e083c6d4803300061cec08a8bdd258a0b02001c033258a000c1608b5d073a0a946ec80e319a10a961ee854d034e1d7c3898b9b13362ea40868be902ae2f8c773856109de23143d4879d0376123c249853680070c0c3af92c50806000c5ae83dd0852201c9148bdd0392342c64787ed0fae48a4322881504420dbc2ac82bd0766035c1b9817103a507263e08559102a323a001c3030ebe100c38981a90aca07745888645273a231446488cd10821f74407898d08521b541d383ab1c2e0aec1108b2f021a0c8c5b5815716ca38f42a284ef089a1e740018493091a124483c91c902724652001c2db00050526201886e806736a4201875f00660c0c0e481491d720adc21483951bb21c5c2278b8b0c22019401682a517510ade75c875f100e202491482b716ce0cc66d08d0b0dc24d4215bd25d0f52113c5c58aef0c22028c2a6818b0376255c5d441498606225c9d3848b02c2129404b815702924ab415b8331030a17b2198cb8b06f22ea20e4c1c905810a961f886d5064624e46188f69197d072618180330ebe100c44b848b012e052495681c90ae20a9421441c99012497462181c919a10ade60a82b712d615c215bcc1519560726308818a82934e9c0b084a5074a426437d93ba806700cc2cd875f0806225c9d3848b27a6058404b81490c924ab42928b6706620f642c7414997362e2c5d483db0c2201944b593b480670c4c181875f039615940ee80331d722c440be81c90c8a14dc13484d5098a4ef415b403383960c4c9d3848b02920584252918f01060c0c9b4803317963a0401789731ec1166e2ea8c8f1d722d746858c430c8a0bc43af859a8bab17543e093cb0ab2035c43b8c8e8bab1d7c75c8b9b17162bbc30880a309aa15845f4459b84d2166c30885d490ef1d7c1788645056e09a4621458f9322201c914861f1b4114963af8c1518ca0f6c3088b6709a90cc6605897f18b10a961ec8c0a8543191417891c4841f0a8469f412787ea09b4152924908321c6470d820f0886195c32a859f0a4a049a150c2a10662163c43b8da893470e7408048778c1a36aa2c7c58f1b591dbe227876e8b1f36a42c7826d0612007c23988770eca26764c98bf290ef163c00f887717b9263e1ef840126420774a02498d880207740328b228b1f26344ce8303131e0f7c2a5858f113a3764990499b87362eca4c7c30319422fcc1ff88b1263e37dc06b8171133634742e78807131d26364ce88778802072c1818dab07be152c99081dd10ee4ab42b9940490ef0f7c1818b5d0d6614744c6864310ee13245e549978a964c824c7d2b300ca0f74671857316e5263620a93e68b1f37dc5ee4331854218f48ab898d1b96372448f8c5107be152c4548fd705fa22fc40783311946163c5fa844f1a3e4dac1cd93208b1f314417e83df08020774990806516ea0e541cd8ce5132a347a198c3df115222ec3e888b30e220ffc134837d26da163c3fc809701460cc45ba939719c926366d4898d003e2f7415091570802265c4c78c4f182a0f7c2a5876527f20c0c1cd9244931f10044ce898e933f04e403f498f87b6263a4cbc2a1132e26763b28daa931f263c4048dd90ae1266e1cd8d1c9333020c010499788020a848ab83a503ba36ac2a593f9117e) (ReplayFast.packedGroup 6 0x169613487e0801708540f9800b00121de22d1cce31816332c62c837d196916866cb8d33123604046c64005874a00122bec12f26be001a002c30d061e007416f80050d361a740d1857c8b372e2c1038ba88afb005409f857d042a163e00588d88afb4c6c3218cd10afa30dc6cb857f97a634cc3ab8c871a061c440d485aa8afb310c1fdc207276e0d8630a8daa800b00741ca830d061e005417684c50d4a04ec5e58cd106c20814381800524b6090c4d0817d014e0fec2be857f0c2a356c2c5c1dd17e515fe8fc857f1a9115f62be8b728aff07748fc8be28afb1c445888b2f16ca09a418f86c726910d865e5836112e608c473987a11dde1604004851d076e11340e3817d014e081c2be8615133a356a2bed14122b611a48a54361800a05f40538361040e356c30a93b686c305f40538207276e18544ce42ed8d4e1c1c38085f30bea496c3a683c10786149c29486c1113500762be801505da18f457e8697061a0d8400e881f24b50d8600a863d0d2e0bb435086a306c2001638181a1000a496a1b0c01526fe2bf40be80a706c211743c28bcb25b622b21b0c07f06c2081c0518b2285db0bb42bec30f0005155e898849d22590bb617680150c7a0c3434b8afd25fa08c42bf83b7002a07042ab857c8aff005431e830d15fa1a5c97e823105da1d4c28e857d802a18f49bf86a10d463e1426c81c325b605f2176c0150c7a1a5c350830d26fe005457e92fd0462067c7c242c1825622c20b9c17306060ba464f417398e20bb46ac4015802a0f1400a82c11d5e05ca2b2c237055208341e1826f055a07540e8852701d2262447e41739a7e33440b98d82858300541e28002822307745cd4045855a147c28e81d503a60f04074863f008a055200ac2c1002a3af4088454d86464f2c0c383b1074203944c4852485af016c2f382d68a4b49040d2401598863344160852502221544105862b09c2135473a85090e620ee41db86c3035614dc9568d3f113a0054647871307c209a45ae81a71a160c7c342401587c2347c6518dbd16ea0ccc18f8269034e056c10393491cf600547644537874a3922298c7f310ad149608882c1041620e469f45098aa218ac39886cd1cea0edc318850904063dfc01241119a7e04446c141ab887206aa273c0e7279d13660f9837e813b393425e809d0ea1135618685510c56138431885a30e61123e32081f30279112e189814287bb308459f84fb034e4392198c3311b590dd61108c8e8667328c1108d1e8663191464742c1858234fa052c53301aa1ba477b80a4858336a462180030aa20f7419982c100c615642278ec726d64ab46d6875f0ae2201c914833086670f7419983dd06ea112c75c84d51d3a323c001855109aa0bf41348dad0c8a123c3e5889324d2182494782550d19135617e8445100e323c6d6848f85fa1b44685444b87ba0b041998c8f0f8215649e580d705fa09a439c8dac888b10a4959840319450f76160931f0ace06c40018551030218c429980d50dd23bdc10142c197ba0dd41604367883218c41d9836707720f74162827500490f76366929c8767162c32b882886eb0fdc1e5800286671d7c6d6412187ee15549b88120831f0e84209861882e7044400181f903f6147429d86c302e607741998d9d02b6342c1a387e91066063a199c7c117b9063e6b78da1087a45220b9d2c516b9005600a8e728223000c0888173061a33441d386d509521eec31283c107920c9c0c781fd1eee0b5215fc3c1045b0f24193857e82e705cc08880030c424dac18683d9057e069c1168c1518a20c7c38981dd171617b40b88c4b0dc2215c3f787f10eea231c13383330e9508b615f8111000605cc116862126d60ecc18f81a701460dd438983d9061a0bd41038bdd082e250c4a543b387b20c345d9841712960bd413384e686eb0f64197936b061a0dd45fa831f082e252c17a820704ce0eec14294070f963b343fc42bf865e000c088822b0c4205cc1868b0316ea2cbc103822d15de17b420b894b16d6061417a83bb0dc2501c15f83b3076908ae2aa83f7038a225c0c985750ca203ac115422d83ba0cbc0b9811100064ab41168b5c876b449c38086e51ec10ece5b2808503e6112c5a5843d22350b6e16d8b74845b0c342aa83f7038a225c0c9822d10aa15d4328812d045708ac26c43759a3e14545d94359863a0ecc1f883590e650cce321844480b714241bd93b10a3a016a116c32f061a0fdc7f381f682e7000c08886f519a2310c1ce830d045a0e9437a82bf089e07745f182f5040e056c0b942db83ba2fd215fcb0316ca2c8c10382f5073a44648c78675210643448ca84f3233d08b6186855507ee071444b8575010603ac113894d028904460888c8e837715541fb81c5112e064c0c485750b02162c116411180060afc16d81bb1b5a044460a8c0b074e312c6248c2d203a1b8421e839b182a08841ba411180060b6c0dd833307ba15340d382bf1b5a1c4c1ff82e304d2028c66883a70952182414590e50fa60c743c0867702210cce19982bf1b5a123c59183a704422dac5b28b4b203a1b8421e839b06eb473c9d1917686672cbc2458caa837706ec62142a5863e1c4c40183b50e7a1fc453641bb87b20b6c1ff8003057e0b8c13484d50a9a028c152871303760ccc404836b09ce0c7c110837489cf028c10382850fa61e0490f8d12854b)))) (q (q (ReplayFast.packedGroup 6 0x8fc101925b076e0f2c0be423f8006189c34b861d07a20ffc16f820704d208fc1e583b70406496a11fc3e50e2226849c2831f1766077459740058c3a001200ec4e100fe0c3433280ff22660bb434d81a30b49001618686970c4e080c92d83b703ba0f2c5884003800a000a003c00707f50016187823f061e0014186801d22ca1a84352801525ae18642f9940d040e01fc00a84651f660b7c15283a50aae0de409a9062854b3ecc24a82310c2a0cd46ad401d861e007411fcc4319a20b7c187830d000a360c1f080150afe0e742228809116a00549b38daa827700546d5401d847e0c34187800505be005496b861907c23ecc00e8395255a0e742098c711aba356c9e587c11c9209a4389840d0c2a04ac28e831d0772071c1ee401d802a0c3c186813b054a10e49bf8217042a07cc00e42a58276005400292d7061e1864103830d054a1824003801507210a9609d8015000a0c3c30c92d7040e0c3416f91330d462bf424a823f061a0c3c0028015279604bc30d413b802a00147d992d7061e186418682df027610e49bf9083231e457c1b0801525ae18641f08207074a0dfc6388d5d19ea3e4413482211e0e0a921bfc01525ae0b249b58f071e16433c8c0918d066613cc3ad8dba827700547d9830f0c320d842d18015061e1864103830d06fe04ec2d5846486ff168c00a830f0c32081c18682df06fe114a02fc2071dca3b849b584510666207c98d805f0e7a458a2d5d00f22b61f1423889732295114e00a86a7074a114a2d2d15b0f8a25cc882914b093a426a229d31b0f8a114c19ac3e1040e4dac7d782c90c2a3b1419a8dca8b4700541878619061a0b7c3048afd074a12561f08207046211446388d5d19ea3e4413482211d8a0a92228c3e1040e4dac1648ec91d8a0ccc3ad83359942181468e433387c2328c2fe8d1e85930ccc3ad8e6c847f0c3c16491650d421a94228830d002a08fc19a94171a7d0cd62d191e7227247741038c37102e12542fa891923a108fe18782c922ca1a843528451061a001416f801525ae1864103833500fe44cc11f837f0aaf402423a8cc322550b2618782c90aae302c1ce8c208aaf0b2400a82df061a001419a8cd08593155c18781f30592114418680150b46502c89c455785920c3418780150aae0b7c2d2825504a6414a2d2c5ab073a338c6058ccb0b4a31622abc451061e0c3416480150b46502c89c8439042e08542c0800924d6155a164c30d061e001416f801525ae186410383350592175219ac20707c20e746998c711aba356c5e18f8904d21c4c30a81a9270a0a1c19a87d11cb5175600a800525ae0c3c30c820708a20c3431286a3072210e410b8215003b457c2c08009003a49ac2ea43919f0a44c480483fb12e60e4411f4625802a0014187830d08a2186e96b8619040e168421c937f042a457c3538009003a22142eac107047d1686898900900fe11e4232c5d51a4d114616f8005061e0c342328451074a00541ca85a30afe0e149808429101a1f2440488b500fa310c10382611cda4d9c2d0461984ee3082232c70b074a11922bfcc21040e16aa232c451061a11944b982311ce616040048bcb089a05fa232c30f08a2119421c8217042a1604004857e8b5730842d58d328aff49ac0bf8bca88cb0f34228c395061a0c3c00282df002a0e9422844538afe34ca228d2d708a6235c980827708a21c443ad846488a3372c5f98ca108a23472302c2690549114e61083e108a517566bd875b1af115f61dc815488cb33946518bf51a3e0ccc134877c88a730846388d5d196a2f0c67a8f8908a309a40d482a484ef443c6274247803a0fec6ee8581042d00160028257048e000a12fc2770c09095e09788b0848f001497282490a660c3c98f8247046a007411a8567002a1404232823f020e1f0495642498d2e0352123c6b5000908fe6168d790c2a359a11ec23d047e095c810423da31208f4828401d803a091c124825f203d091e8c38247209d0fee1fd845104a609548274451a072095c8ef43fba266456c12f900e859307cc0034005800a000a019c6651f0a3c4c4b9940b0c3100161fd8005061e190418681350272005422886a10d3617cc97e8bcb255a08c422e857d0fee1174621861b00660b22228c3fb000a0c3c320830d026a04e400a85d50d4e1894377870d1f0a25cc447800908a22f2c62181070266114c212908e8c4b4c6c7c245d58d2e2bf497e82311f0915fe30a8d5a87f70014187830d026a04e416f8015074a175417686430d360fec61b8d970afe332a30dc36118850fee1d2931b0c82310c1fd8cd08bab00540028139061e1a5c3508afd0ba917f6134831f27091756381874d24b614741db90a30c8205f4960926b096e2f2c96d8452800f04bc09d80068afb40e48ed846f23a900160028002803b477c81c824b22f9002e1038b8a800b002c34d830f22ca1a94002830d003a17cc97e92ad179608c422e857d0fee4bbc1648c43050641b411e8fe485934024237912c80170014186830f00161a7409d82c90872085c10a8581001249ac97e92ad0aaf041c5e5439188e244b2164d2fd255a2f2c7c289730cc2041a005c30d061e002c002801d0baa04bc18786650d4e193c93980ff19a20e441ce82c918410e4647d85fd1886081c1c885568c33155c03f45d5800a0074353813f220a3e122d5cc711ab6) (ReplayFast.packedGroup 6 0xae65b08045a46e4e5c05c80ad00890a9626b8b5e850f39f425a4103820607b41438a92852f1b8430f91e50f350a1e24581f0850b07b4523410383da2a1c0f68103152607ac0f683a70166291a13dc2e904bf0e6c0a4410383da097c5494093a63e060445885670e3206c42a98103012614e427885850b1a164c37482390cb9097e0f683a704be07c42619397246e2a8c28e8dfb272e025c26183c108361e5c5708a7d13d62b143618fba84c31f7c3cd425f874e07b412f873f03e205a49cb9237012e14743e08261246e14743e0873f159e2a7453982638846493c3874261927e2b0c5428a71153609a438788c524ba22d41428e35058507c60f681f084bf07b40f584c3148d095e42e87f881ef2c1c30f8af8818b0fb41d381b108260c8c14b8e3d1c8a065a059c169272e216c06280b30a3a0ab40e980f70349092e0f48b60848f130c8229396847f4a3435b423d8ec2335a111c5511d8d085e27080c30c5e1c74255401d9c3a04641e5816107723da400e41ab83621c6420d80d50a6622c412f931e81a7051409e84e101a5064627080c1028505ee32986ae813b0e2c16a405f863e10140bd405789c2075a02ac21727aa4dfc8b286a880673edc14340178f0e1b1c0ad9254800f05dc3da87cc800b060c9be40039a7e334409d8003006648941ce80330612005c00380050006015420183ff113a37dc651405587b20b7c08082df0852201c02a8b5d01860c2407d939923d2421c0dc81a121cd0156184931f1162035c0b88df71932173c6894033802e001c002800305be00cc02a844f2559015600f83d900aa310c307805f16ba04640ab809d00ae10a204ec80924ba1f8c4aa405f803e17fc02bc44f26d501566e48403020236e2019c0050625005e0018017244a20e200bc007000a000c16f801707b20ebc1d6841d08022e2c5f8800b0c1e0a1c3e787d10fca22ec1a1881102ae04645774017873a005a00ec02101ce451a00bc00705be04040198c490006154c16f800707b210a440487e324ba001400e860f002d00ce16f80070202001400e817d0bfe2d9200ec9a31b71005e06081c302ae2552003c0151b56238c002ccd11a7e0c3c62180151b56005c0038005002a0c3c98081cb061a000c270866509120b7c07f839d040e11144038809101a1f5c92e87c9003a0ffc13487ab050e025c30485c91b5a136c41b935700aa00cc685405584d2081c1108109057209840d68054803b0b7c1868015061e4c041ce8445101222d43c38c98802f04ec003800309c2007400b80338f824f2c0958e4c802f000c270830f003a06ac3ad8711002a0c34002801704d20ffc103839d2602001c16f8d1f063e00cc3909349034e05345ba4033840e0e7402f9132803b00541868005002e09a4103839d061e4c0400184e10cca0b7c30486a126fe0a1c03f87cb0f9e1f5c3e3803309b20072019c75b0e22005400b826907fe081c1ce80ff05920ccc22882b904c625cc24e8ed4802f3e8c65040079a7e00546d5830f18860e740028385000e0b7c388830d002a0c3c9808445101a1f24404925d100e1f5c00184e10cca122407f8207006609a43d58339012e182430586130b9202745ee81a900ae4fdc19084db1076005a04ec223057617141314033861a323a003c015000e36aa00ec3a50b41001e71c800599a2001c001801d000a34fa00ec4e1061e4c7c12b853304924b9411a81ab07990016002830f003a310c00184e1061e06ac10384d9073a00ca00ec005073a0c3c003940b0006138418781ab061a44e4176869b2636068c1e64005873a00541879301000e0c3400182df0c121a5c313861d07a22274214880924ba001462781911941001616f839d000e0c3c18680030c4e1a5c30e83d1113a18240808005047e3122002c30d0009001ea06800309c20c3c00386090356005400e8c211ab6081c390823d08364c7c16082570a664b9406a82350bbe192c04e824725e508f600a8d5b0e220c34638830f184209a41f0820700062f0c0d4840b26920c7c13d8cf4803b005400e830f189e081c003873b047900ce18684e1061e03fc7e592fd074a00ca11ec00309c20c3c30481ab00fe199424480ff0ed6234441e84da803b000c270830f000e18240d58721003a106c98f82c104ae14cc97280d5046a177c325809d047a4044123d15d0496445200ec0070e421c44304830f003a310c1ff8015061e4c04001830d040e09a4123827b882a1c64270801525fa3f2c2968e4d018242341fc89a107aa0c749a4424784d2081c1ff8015061e4c0400184e103560c341238bb304420c7c9a48ecf1d8a4c6c1764247861e09a41ff8015260206a49a4831f1a15007600a830f2602000c270860903560c3407f8bff1736081c00e8c6525fa3f2c1d284d900671a6c726812b0065007620081a90c120c7c9a481dd04f62c441e580c1076e418c72686fd20d5001e00184e1061e00741ca92ad073a4bf4610869b0d2e081c0d58006803b000c123830d061e0b7c00a82a51ab62fcc6278ca12602081c13482870f9e1f940ee8b73079604641dd8157231e3a941a1831f003a347434b862707a10a9669f83350006091c18682a5000b00145cd4247861a1384187931f04ae14cc12492e5048e207c0d587c4866b0cd41878c42866b081c00184e1061e06ac00e42a5861e000c34b86270c3a)) (q (ReplayFast.packedGroup 6 0x171c282887b04d6174c8a740eb81621594075831926aa0082318c70d26a61d32312c48b0c3518760bb82968c37079421146199686009c5a0461789a22d22309cb31004e34321f8c86110c648a445a83f126ce2ec45e8861f17ad0fc65da8bf90c3e2fb21a0c16907de06bc1918411068217c20a0c1411ef50f9e1d083e685af35840138d62836b194c16b91a4821b0e9c1f88717036a0432305c6530d590e0e1c1890320750e0e1c192c722710e0e129838322c1181657e86a8836b0c8c7b48989036a256a2e4d05b07761722275c5ed030a06040318529089e03b420b8085055a13ac2e845c9a0b6172409e452f8d9e14ba0aac199263d006e191818700360e847b487c12796149c0778989034a05542e580410dcd17f60f488d4845b1c6420c8e1b07da0c24061822d077a191a116c3ed04da0c2406180b10b4a0aa447c822d00410a661c58298893b135c5674495892a1272058c27301ce120c0588094845b03ac11645e591e22162119c55d046514be36b82c501a9147e28f852e8bbf07440ea92f11c99175e726804911fd0d0682f83408b9b04d42e645d5882e416c0e8424f8baa093c7a545d5a37a21e4817425d9e7e09747e991bc8b6316c461845d18ba240622e4c3c91f9d17162cb805d102516ae0a284b302790b461688e8712ed1696184826d07da1d3a2d1cdb109ae2b4204cc55b09ae0264773423f8ece132c11f45a197ca009c5c3459384d215fe9b383e90c2a0a322b2c1450286020c18c455785ca4bd22a6c5f30d361a8414c80248a5b02144cc45258d5a1abc279c5f302dd0a3645988bb0ff21f4418e8e0f051913663b38da4896b09a4170937a88a311445de42d589c20b5224ec8e71a8112563b187691a8512360f281df167911960f58aec88a700fc5ed81e51a79107640e841c88a307ac575444589962f32215c5410a7a2f9a211c1df167110762618a368057110401584f687f700fc1fd44159732078c54343fb9732079463543f98ec624ba1f3c32307de05a49cb83dd831214921e8c6d51d8e1794254850d0a3a0f04311872f04061c342eb874c875b2a043b08a8e8723150401384d12519084e57b82fd1625034e04c861e807f00fc1098c6a814b159c0d880a48033138400c40138026002404180e901a50dfe0d8877307e601e43e08f371fde22241bb81c107aa23a48a68585047241521bcc1e91631084e109803f19610db601881f31ea5096603893c8842709641098259007e159c20d8e0b06cb0cd459c42a583d20a9215dc1e916b1096601f8259057635121acc4350c3e33da15dc2bb031e011459c854319de34f46a086e10eba19143a1834389a2348a15dcd4506f20aec1a1840d0e26069c1d388591a76306c36a8ebd09520f9c1348d2d0c12348c48a80a306b10aee69e8379279a063c1b282bb1d5e150c6778d3b1a5a350c30f84ef118a232c9e888b5108e1a2c246856e86cb0e9c0c7840d0e26069c6778d3b18361b8430f83e704d2231446387750ef61e6c1b6836526b647aa1bcc04516710d8646588470c2e15ba12cc03f066a09621acc43d094220ac41a87f90faa0d621a1ceaf10b10cd60f48aa684c309242b74259967205a442d851d07de0e9c0598e0b078248c2124c86110c648a445a861f121e33b211ec259154d040e3618f76818b10d45af404d949a293c0138a38807f03140818c568033030408c8019007e01340a382490b59040e0628103047a0d0c13081eb066a332458f8cd3199e3d6c08a84cb0ab633542538c06814b154405242618206031411e8343263e05c445880d707fe1da43b380d50a66337c67386430dba054460682e325ea098466c434383d60d0c3b38b1f1eb633521a1c1eb068637dc6548b1f1eb6045466a8c0707360df21a1c3391bee2c746538f5b022a300c174839b0cbd0ce60a682170a120cce1fc81aa847b040c0628335047a0ce40f58cc919ae2c7c1ff8115180e334c171833286731da4674423d818a08f419a80c5020607ac1a18b1f022a06ec60383db06710d0e1ff8b1f199233541ef8115180e0b8c134837d26ce1f8445987d7067208ec73c93ca822b10ac359877302c2148408a433999ae333c13d8ca8866b040c0a680c503d62c7a199c55d0c8a18449ca43219266231216ac0c30c5e44d425540c5818a040c02281eb16190ae64918b4e850f15745b140c582060314109c16511624c7c07282ad074e084c70b86fb0a65084e98f88b101ca0ab40428df710d60e9c18283131ea505962b3841b11624c7c79b80e513120ab411c83a70425031608180c5050e24d40b282b9258a0aca15cc28702ca063c0f5855d258a1cdc15c835f16be232c423936f169d0a1e757816589160a1c0b287690ec207ac5bc41658916059415942b9886a343430f8b6c850f122c143876105650a1e24581651d7a07ac5838b5705c612a41d38b69203a2d34263843d23ea1a8c8d4416583d60fc42a6848b15fe0f6c16a40c582060a1c062876111be05940f58758818b0a1c08181eb008a2d8c15c80c507be011416a42ed87362cb216acb5b04f62caa164c94916b50aee06183ed0c5e0c3c2b24287820607ac1438761008a1d62143c1eb008a0a1c5b142b383d62d8a143c1eb050e011457f4287808a42fc1d3826905c601140f583ff16b60acc46487dd04f62cac191828727950ace05582b31291) (q (ReplayFast.packedGroup 6 0x61c9e5855d0c5611f4262856f10c248a41ac86dd04e902e6069841d098a187c37088c5118e22d43bd879b02e2090c01f8787054a2c5405c8b42854b18ac1b4847c8487131400d841708fa182431582430e56092e1258a4e809b0fe42ae82a50ade034c43088630f824f2c0c38413245222d428e83590dba01340628275874a09d2026c04d03da186457d435981562ce213ac78d071e0e348828229077209d401286d31d150a961528a4680c322d43c38b6080bf018402f803f06b207ac69d81eb02b60ea66a184631a790d6659c805f00c200fc5868b5915fe0ffc17189a316c10d1617194128173231446688b5101e1e1c05c8b3104270e5c1b5405f80c2084c0f5834500bd0bb62ad8d3c80bf0d64270862b00be1f041d882ec80bf0d6401f8c6b00be306c0d38cef1a7a0424784405f9a9e33ec00d8c2704d2056c1f181a700ae0e641038eed00bd0da61db8e7486b34f341ac93cb01ae31ac6a2840d09fe1d2446487dd183620646a04359807e351463593cd034e0d6446288c911961ea43ee884706d2486c04b83a901ae306c084881919ed0ea6495844a86d330740848cf086b34f341ac88151b45084e0308213068b142498f8181014908be2ad8b5a8427018410987c127960ec406b822f09c218ac176ce4d06320b5e19484130a6d08be5b180c511921f745868b5f10322bfa109cb3900c2084c633822f05d20bd457b422f965600fc1ec862b0aa20c7c1cb842910121f8c11783450d861cc2117c20715fd084e59c803f07b2319c5b18213018a2334407839d085103160628b0c84270ba41094061803613ac00f85ed01da113c0b8818503020c6409f813d098a138416f806103d608bc6598d4f1a8e33c418f839925c508be1198951045d092630f8d3c845f006c65d8cfb184e0c7c0ad83e1040e0e6447792a680c308cc00d856f167221844369229101e03dc1ed8061080610a44a486f880c32de45998b2507fa019200dc01b0a7648dc45b401b865e006c030803f008a13ac00f80630bda03b422782330a3a06140c083a7049202c418c8989027e04f426284e105be15bc430886310ce21b4914925d116a1dfc407822f05da306c16b83690c3e33e40138cf686d335540138d5285db07ac85f80f70c260ff41cd8428845f1b54934835d0c12081411781eb01ee0f6c94783af08520bb44a4839b166508be11783d31a7908be6b0822f1a55092600d8061065e00fc12484170bda03b41868181030a113c1b4816b0ba10da620b85ed09d603b418683a7089e1722124c01b00c20cbc01f8383074e113c00f8045049207ac27182b9049207ac31e82330ade48441b48925169d092611989130ade218c1b488b505ae09241d48d548707018c28e8ec686d32184914836903d603de07b8b0086d3309c1248c1e81732c140f58c2480c3006c1b483ef246e4e5c261851d017202b403083a71796047491883c10b7e1d4404186ff24c605fa030c38306d2006c1f384c3091601845e592ab07e211962b783bf898e2f321c1c01b06d20f9c261806117222dfc5c38b830aba2f2c5c483bf10f50c6e18d8bc886d30184228431b83d62bd2168caf103d62f12131cbc703d62bca122c4651781006e030832f0036122c26182450296098c1fd84530ab60b44431849d0add0b4692e88b5168e07b45e3850f1701098e2619397248e033c0b483a706820502122c4c3272e033c91b851d074e0cbc01f8417245641141229307008e1c141c1414b977607b452f410d83da294a00dc3a7065e28dc01f801b021a14bc458851506d205ac18d82d106ba01041828f52821b0cbc51b803f082e006c086814b07f21cfc1d380d3083a131430f86e1118a231c45a877b04c60aec3cd817103a2075423e80ef0a4e147429486271ede03c44c485cb034a4aec01e84ba85770aec55481eb1491098e2fe8799159e07ac49f8589148a185451c414b87f21cfc0a580d3054a098a086c3f9065e28dc01f873f021a134c75e8a43220e034a269c32f146e00fc08683f90e7e134c069c55b01a6107224eca61090f07b43cc447f890e37ca23ec1d50bae177a20ecfed03d607b451f43f987f229440f58ab087f307a40f68b4484c7127456f414b8e7e052c1318b5f03d22b32131c73f004e22cc45e9229108e156c2b782a50b46073e30f8a9c8297156c0a588cb108e15bc1528a7909ae29ca0a5c0f703d229ca030c1e50abe072c30d841d04c6018460e8d2f26ce22f45e58847124d01861d382630c364e5c91b851d02d2072c20e83ef039e07942af81e300c22a9c1f380b9015a2f2c1c8814b1a6a157c48984a68753354c1fc8d3080c30e9c131861b272e025c91b851d02d2072c20e83ef039e07940f1832f14de253c60c83e7017202b46088c1f00c2308c0a5d3b127161594918406182ee13bc388855f0352132c306856f125217e44308863117a11fc23e87b3109620b445492b10f9a1e6c281898b09420ea436286cb0dc601840a542638c4a098a2b2c5bf01061712131c1e51a85073e30d81cb083a18940f281cf0a0a0f9c2b28c1d1a5e353467882631a8d159630d8625039e14141f381e51a7a1874677450583ca09ae0f18aa6839f4e5c04b83a702d2072c20e83ef03ca157c0f181a91ac6309c5588d391a9e1c441f3936719f6355c45988bd080e05dc27787b31096211c2c9857f039e) (ReplayFast.packedGroup 6 0x2b3c53983451539022e015803d00ce00fc6fb8f5b0116323469e8da518820d14684408b807a00ac98f8067007e01840b88df71eb6156c045809301561e1c459884b039a1e6a055c8a11b0d024e29e856f0f5e21b46228d0f1a86203c109408b8ab600f4015931f030222c431f80850836159c79b82cb00ce00fc0308df71eb6022c64987af098e31ea045c55b18ba31a448e8c89072e1ebc08084c51301019e01e802b003e1cfc2ad853d00c24c7c0b888b11eb6145444a856f10c2212c3cd86dd11d20b34033808b0f5e02d2045c01b03da32c2033c89509d218f42ad808b154e17ec3d791b114f60bf456f4061829a03dc049403b83da31b2015c02b007607b469d402b807600ac563405f81ee105c0d88717274e15541aa83f702c225a413983d50aee4eea01dc02b007a00ec03080670156017c39f40b583da350a02fc05f090e00fc2ae853d0ade1ebc43092290c3e343c3e0818708264f2c1d2851d12c20ee405a80dd071902ae055803d0056018439f93a702ae00ec24384ef0aba14f42b7816d10c502ae01e802b00c214d439f93cb274e055c01d84ef0a7a083c0e7406780c200ec0158067007a1cfc29e805f014207b42ae879904c102863e08187074a028428e8167261a070a02fc05f12422aea02fc05f0115019e01e93a727a606540714061815600f401d802b0e7e018407b803f016a019c1d440b58aba22aa033c15700cd01860f684ef01ee00fc02f806702ae0182033c4c501ee38742a9801b104a071405a83b7055a22640e88f27138201c403381a50e160f3202fc55d00bd02ae01e803b00561cfc2ae84ef01562a9c9d381570036048444b80f7007e14f4105821d062e236c2b78863108213e43618723096601fc19e81a1233102ae0f680f7007e0f6470e8897016a0ab49d38161018e157429e820b043a034c1b080ab087e1b741d28259071d03de70e80e303021a0415640e3882e172c0ea816100f2149c2be403b805600ec6a240a18f82061c3bb403b83da2b42015c0e31a76038c60d80e31a7a038c01e80cb01ee33bc277853d00c600fc0a680ff036e072c1178d450c3e0a5c46288c902f205d442088b5021207bc3c381ad0f72281c6c3868f0412057422080a1005600ea117c4ef0a7a4e9c0ab8d450c3e083e462816d908213e436193ba81ef038c01e806318d5038e01e80e3187e032c031803f029a03dc6888c971b160e5c107837d1b6d03de0658063007e05340b680f71a0e0b8c1ec839701a636fc1be8d9081ef018c065803f274e225c0ab809701ee341a0b6c3d91936318417a80d281c700f40718c4100c62ff40658c1300c600fc1ec827b188d038e01e80cb00c600fc071816d041e342417194131b49083e03180cb007e4e9c44b8157012e03dc684416d80c63232071c0cb00c600fc0a684ef01c60b8c134816d041e3404687833b06f9083e17183d901a6504c6d9416d8a7a4e9c44b8157012e4eec9b486c30c1213e44c293b281ef09a417183d9072e0eac1b5834710121b0c92e8e990e45038e0658063029a038c64a8c8518be324c190861e81c713bc29e80cb00c600fc9d393bb02ae1b0c27c88490f060d1c62f40cb80c61f041d88413074a147472483b90652213a031c0630bda03b428e8529030a0604165857901c6008205cc2fd15a901361ff8403162d00f605c803d02da032a01ec0b9009a083c01f80f7017200f41af931f02e237dc39f841d039a156c3cd88530ef61fd443288570ade34dc520420f8172013407b80b9007a0d7c117873f263e05c428a81cd05721e6c92f856e81ef02e407b82ba82db07a456340f7817200f41af80cb03d607a400d83f914de2a44552855d243e1ea443187990add032e59c8285017302e406581eb1a7502e605c803d019607ac69e801f007e22c406b8df701ee306c6358cef243e10143d387d7096903de6fb931f007e056c0d3817119da3064634831f080a14cc36e879b109a4fdc0ca8ea0819702e400f8df7167200fc1ec8aff16562c34171820e817302e40f580cb1a75034e1cb8148819700f41af80b903d634f4065801b1962056c38984ef0ab6069c0698d2d183605b490f40d38ade218c6968c1b0f52487a065c55b003634e46138cbb243e1ea4431887b1a5502e601e835f0172032c9e580d70f8215640c38b6315fe034c5a784c71691034e2b7886124521f5c1ac86dd161a10341348b3905c60e9432c40cb8172006c58f8b6315fe032c40392290591032e1f08b39161a2cac1718397256502e600d803d163e13ac076844f16b60a1c1af80b9061a0514262856f10c248a44a48b6281730a1c1af82b90ade21844369229101e03dc4a48b33168a2de41cb83fd0ae100f645b803c8117006c549406188c22b3a02fc7af159d00f602f803d009b07ac19a403d96b200f498f81710ace017c026808b0e7e4ec401f85330dba1e6c030884c8117106c98f85670e3206c42a885150dbe226435c404d9bee4c7c0b8801b04861cfc2ad841d039a1e6c429877b0fea219442b856f1482135c5a0403d96b2017c39f801b00be090c1fc855d09de013405c87c12796061c28e852901a6092c3d787870d8e118426288b902ae210c27a843b0976022c065803d074a0692069c05f01721f04294851d279618ac06986bb25e20a3c22c8730848728f40f68b1881a702e43e0851d0826))))) (q (q (q (ReplayFast.packedGroup 6 0x354a15fc027258a15cc3598cb11a5a132c2af853b12be350a032c065177a0ae60458027017e0fcc0e081570ae64b1403280c503ca0ae415f8bf717ca118c5f542bf804e4b1405f857307e607040ab81e505720afc0f28bdb03ca156c11f8be0857f2f545e7846317a10ae60f28ba4824f18341cb9320805b1c641848419051e386c09389370c1218cc15f802d247509861d383d081172ce40638065804e045459c8027022a2d7c013811500ca37dc15b81bb011605445b08b0d12f222fc40782f104b22caa045c8b1263e05c406b8df7004e045415b81bb018a2c2c59482f104b2173c4034065804e04545af8027056e045402681bb018a022c1308979117e203c0324261804e04545a7408b804e045413080c50a7e009c08a8287057215bc0138115056e022c43042bd89a21eba062c027244a2ce40139225018e1224013922504c203146fb8b39004e48940dd82b716be2c341788b5928262caa15dc5f50a9908fe2a5823e800f101c00340b38ae602ca00bc3e3002d036620880d885431d7c150415192ca0542152c54709bd09661ec825880af085c02b42978ae60f9a147c0bb0b49063e227818e85130fec62c4285865e114a13ac32f07f509ae1fa93e4818b2d7c30b802703760adc13080c5050e09842a0856e818b21844319229116a03143c38b6884c309840f58d2d047b07ac11e8d4284c32d3c11e8b60848b079459c423d878a009a0eac0b903770adc01f41b590be1eba019c207006506b60ad846282f72eec0f18aa4804f009c0bd8c1a831709ac5de414f9552078c5df402b978e078c5574027835a05ec0158027121a25645e54027804e05ec6a140d3977e07545dc4027804e05ec13581b4804f034c9d38897012e055c0d6817b0056009c0a781bb031633c20a7c02701a64e9c44b857502ae4f4c00d8121035a05ec015814f012e352c0c5c1d51795053e04180ad012e08f467780dd044e0e941e3402781a64e9c44b809702ae006c0d6817b0056009c9b4822b0c122f2c0ea8cb3274231b2013c1b501a6225c04b8027003606b40bd818b1a8a053c6a0823d99620f844968c6a831734f430e861f1966352c462861124ba062a0dac17b036904ce1f08207026506b60bd80271a5905ee0f281ad02f5075629f84c7087a0754431856f0a26144424f41d5905a210428b41ad83ca06b20a7c55507ee1cd436986cd0e3206bc310832b08320ecc2ce814f274d06b60d6802b17b506b60f6802700560754069801b0ab606b41228a5714c608f4534849d0f5d08f644b832d093a4da404b8609047909160ea8245035a156c0158353094e2f8212cc3fd234d09160d680270056034c9d3889726d2025c304824504562f2c1df823c848b4da4304855507ee1cd43698719035e006c49882cf0c764bf4300814f07aa106411ec9290fa64ecc5cc41ad804e06b210ec4f127e107560ea821d004e00ac00d81e52556091411e8bca848b218c45a8be126ce0b0c43e8ba2847b21fc232422f840e2eb210ec02b01a6023e9d38161112e155438b81af26d2064c2b4808f0b1a3c0a0eac1e50056009c10e887f03aa22f4423822e83ab21fc1ed81d4843b0794013802b01a621fc10e822f97be4aac222856e843b2f645ef886d101e219c3bf8863108249749d38897012e055c43f83db05fa11145ed84ef09f21b0c391860905161a4414483af04aa15c2109cfab09f104360868b8103c629ba086c1e5021904ce1cc93de804f04cc013826b026606d2107c1ed14c104ce01381ed005621d2013c0d32752009c5a8811902ae00ac00d820f042632c4099843b1a761b1c3c392bd09f904ce0608e1d0232058427085530b5a12ec24180210106051c35081331795084e06980272752350a107c0d32752009c00d8d431962083c1a18d40841f009c69d802b121a1eba0aecd430f5e34ea013c0d307960eec1eb811902c2055c70e93a90182009c27081f7126e00ac107815d03ca00ac5ec415d83ca287c0ae86c70f0e0e743d2415d83ca0572107c1e500562f82013c1e500562e14069802b2752079421583cb07ae04640ab801b0412009c5ec88b910862e94363820f0a2213e2107c02b17960e445ef420983ca2f820fbd155133204fa013c01b004d075600d8be1004f009c39485a10d8e2eaa0e7c31f07324c220e6c4e1061a194c1bd86e90a4906d60158bbc835b00ac5e6417b80562e120bcc65302f6182c2d7882882eb0e740fb416d82b20eec0da415d80362e92084c1df1779038e246824481bb0e9484c8411000a008205cc0b903ca07ac57240d3805602e4063c1e508a102e659c81df08a102d60c392c881570c7c1cb92e2812707a40f58a90811748a40628b6280cf07ac69e403d83d6351201dc3d901a500ae055803d0056022c03080671bee02d405c80c71a0e00ec69d8397012500ee01d8a8881733d6c6cf40b5815600f4015808b1eb601840338df7144a145405a80c71a0e34ec1f283fd072e02e40f68a748173185499081ed0171031e55e81ed1a5d02d656b81ed1a9902ae033801b1999024e69d837d187d022e01e802b1bee019c031803f263e0604458863f0836159c79b85c107ae022c69d82bd1a0d022e01e80631916019e033803d005601847ad808b0e7e024c05581ed047902ae2ad8c8517fa19bc6494093807a00ac0458df700ce3d6c01f8aa7150e) (ReplayFast.packedGroup 6 0x1b7432180d702e22d6457f8b0d0f361f7c97a41b58e76199402d871f0eda234c3de850912ca146c07f81ef036734b45de8c1b1a7632c4299931f243e1b740b8896e80b7016c0f280070846016e02d8515000e2ef43b3826280b7001c02d80cb977a023e3b38be080b700fc045832f0665001e0478007258a016c9d4848b097206d449e93bb26d21b340d993a702c2225c38b84f1037e055c04b86090d8615a401f80cb03761da43b08d21045e32920ddc03f07c206ec5be84ef1a8213e43ae884526ea31da0dad3a702ae4da444b80970c124eec3618f5b0ffe06d43b48d0d03ca2e745c68209175506d65be8c6b196234ec6a08c1b09de0b9c13483e109f22614145408f8406001c02d821b011e04863b093a702c24f4c01f8649192a1d849dd8897041610c42aa81f926d218243618897274e055c04b848b024230f468282e327050486090822f19fe305c68a82e1040e131c21e81b5223508be1048c468437001c101808f00b631ac00393a702c24f4c324805b007e082c44b8157012e15540fc93bb26d218243618915043633b446e8cf1088e128210dc91516fa086c9d08c18843734ec27784f9108a20c444384a084130f6444b93a7012e055c2494203800e082c7ad93690aaa07e4304805b0916225c04b820303ca31ac65889151a5a306c1f082090fa64ed2104c80509422f2c21e8d3a8407001c02d93691eb615540fc860927761b0c0fbd3a702ae225c04b848b0b52303c0968ba5274e055c44b8097170a07dc9c18b9283ef0e741ec93a702ae225c04b8498825b2e7c5c09383175d018e363861511e5001e00388eb000e08ca019cc230ec63092003c0070bc900663638562800f00cc00c84e10aa6030402d8e1d09861acc1e5811900ae0ee41db83bb02c207dc06b812d00c6001a0b6c6ed1efd001e5de8c6b19de001c658412d874a4bf43778ed680c71d9c2b681e500fe08bc5c7403380661d9c10480330ece016c01f80d51bee4c7c29981151162190c0b886dd01ae107c2138c93188a0dbc687403380b62fec031803f022a01140d583d71a8631ac6968d3b18361b1c134861505c200ca031cbbd03522fec02d856d00c64e5c2b983ef02d209d41d380971796102c6a18d2d1a76306c388843d04d20fa430a828d0e5a128436182571055018e5e58bfb1a8632c46968d3b0d8e10f427784f5107e210c3d988b90e8a306c07e86b3061e02fc28e813d1f96035c3e68cee80b7080c03193a900b64da49dd85b707ee106438c81af091617ac1c386cd0b3a0b3c8d292fd270e4e9a02dc3f706f60c34329816d00b61764357812d112d018e10d876700c6082210dc21b046725b46a0421d99721d8c65b421b84064ec4294851d06f61b74329830d00c6048c91b821b1a8632c45de8d2d183618549b18cef02ee34ec3cd88510b29086e06084e11c3a12ec99286ac842304640b080ea8407179411593692776155438b8063035e1b3425c93a70366058410e411389f22f2c422843d022506ee6a5875d1a9d06de4bd8238836b225c090899e832f0ffc4d141078c0e080a026c10703be01320aec3f5061e3abc316850b03f614343589315253e17cc2244107820e009c0ae81b5037606dc013830f046635020aec1b7177a06d40db802703760c3c489819705da05720cbc02702a20c3c0268543032e4f34489856f19de218491482491a89065e01383f5061e138c4898309074a1f0420993cb030e0ec429b851d0256039409781a508be0f24194850700423b7402582ab0c46065c1c788a7062a348a0dac027036a0adc08341b5836a08440838027037622c498f815101ca03a40c082ad025202140a384c5036e0bb4271821b046734ec176804d02b608f415e84631a49086e6af87af1a9508460da8233036e31ac6a2804d0a86348c21b8d40836b06d4013808b020d06d60da8027065e06ec083c107009906d60138217036a08440db821b009909162c88c77080a33ea10dc915279a150c2b78861245235146a18d3d0e1e33ba108c1b5036e2ef401381f90a3a084401381fb0d9a18b4286826b120a09c401285f304b90846042826b078609bc21641b5836a06dc9e68027122a2ef46a18d3b0f5e06ea0dbc1eb009906d6026802703f214743e0810783d62ef2070c2ad01c1031e0db81df05a1019609e8237010a086a026c1070abe031c013804d017e019418780fd028e131496285731215041e0638027009a04545de40c7804e0194187804d017e07941f983cb03823b742b981151796031c5d18ba7087a46a40d0842123a1031e013804d022a15cc96280bf07e607041e58065061e03f40a38edd098a1acc0f28157018e14747e58107036a009c02681e5022a2f62083cbad17aa2f9c5da843d072e06848e840c7974a2f8495587af17b1001e1108006818b0f64174934e809b013459c4007863e0e64003404d804e019402680c701170c3c11c88b1263e03a4072862903020ab40948210805f041c210802e809b022c032802705aa06ec0268b4f050e2d845a484c70f5e2d62045c24515d501360328027061e0a1c013862d07ea1ccc36685b90a1a0f141af8eaf0b0e09ac13880250be61ac435484c50c862d3c026808b081a0d2a045cb4516d2261c5a6404d96122c5c026834a80cb009c062808b258a02fc2b983f30382055c15c8cb100ca0afc6a58d5f08c6)) (q (ReplayFast.packedGroup 6 0x296019808d03da0432047c0330ece1da40468dae806702d401b8033011e3d6c2458b9e811f00cc04680b5006e001c0528953007e14bc1d387eb048e22c2019c08f0066031c1c38c1a818f00dc003803f146d00ce0478719011a02d401b80a512a600cc05cc03f0a5e105c70d83a71c2e0dc2047c0c7011a02d401b800704f2023c06580b90446034406d8b4110462b9c17f809f007e035445882cd09d241d206dc1e9018d02e6063803706f1023e063808d03d202e2046c0db011a07b407c408d811e122c04640f9967207a406d408d811a03e206dc08f011a036c2458108811f1794046c08f0a3600dc05a808d1749023e0478767016a02345f0408f811a023a065c4d7006e227c1118cb6816b078c05a80ca821b00dc0038a950ed22a4205ac1e3016903e601b8cd70ec232c205ac0b50396001c3d180db091628da06dc037000e2a443b08a96816b078c00380b50a3623da05ac037000e2a4a046c0370a2a00fa033d3bb10821b0c109403780ce1d743b480371a89019e046876100ce00dc472408d80ce00dc6d84067821a0cbc003811b04164da40ec93a7112e064c11285350c1202340ab809700ce07b40f180b500be194459a812d08224d0205ac06703c607b4086811b112e025c9d3800726d218249dd8225041614d42b6856b006e02d49e5824519de0c7c6a287131a5a31ac60d83e105ca128a05ac1570d8615b42b58007029e044c0a54067821a046c0c9832f27a608949b48d95000e082c29a83f70aaa15b401b893b00ce017c328894103ca081c558807f0d2a08a42f380b5073249642674067821a046c1128037000e24ec06d8897012e4e9c9b486092776082c29a80f902424f2c05a8067154d04860ab86c30ada15ac003894103ca2a94089c73f09de044a08dc0370bc904360868037000e0fe43b0878e821b00dc084c007128a0fe207cc0070759036e0038aa90ec22b6205ac00715421d8454c4037800e00dc05a80db070e0cb41b38a3709d203449a280f902aa046a07cc007154e1da40f58a4c81b704240f181ed0ada02d401b8007021a3d6c2aa83f726d2071c20a80f9178a036c9fd891105e6429a086c10903d207b459c4109816a00dc00380c70ed207940f58a671eb62932065c00711d9031e0038aa680f306c41f98f370ee601e41bb40b5892a00de0038037016a031c7ad8364818f023c05ac037016a001c28a81ed0b5216f439f89651eb6031c0f581ba818f14543ed40b583da00dc003862112ca16a454381e5021a296451b8067a7761b0c1044037806e019c003808f00c20d92047c0070315019e0f280b500c2023a01bc00700ce00dc1b280b5800e1d9c0f5824a80cf001c6fb8505019500de003832f006e019c2bd876703da07945344067800e15b419780671bce4ec428e80b5021a081c272807e816b19048c781c280cf001c1cc856d065e105403382210db613948bc4067800e10542b680670442042409080c7016904861758427154d04263ed80b504622bf448240b589ca45b2033c007062215b405a81e503c6019c54040b5800e0c442b680b500cf088438583f3018e019c14a80e383420702063c3f321521e8205aca5503da2e52033c4e500fe460c0d1922e806f06bc38c85150472106c98f886b0b0a17d44b180b507aa0fcc18886b506d9001e00380371042019a052c0a50ed2087201bc037018e04240338761000e08ac071406387c2018a084c0370bc9031e003803700ce1d8406381e517dd031e003803700ce1d84063812101c707ac5b740c78cd2259c3b08dc4806f00dc003862109b2019a01bc007050a333c003803701c600dc00380c727764da496285a9112e4e9c3618609012e055c0fb81e5183e33cc9d08c6e818f00dc03380070ece07945f64067800e34f201bc007050a1c640d883390ace14cc06a88b1263e180c0c093890a72019c01b855516b500de26c8d3c800f001c01b876911c100de01b8007128e3502052ccb70ece339a003c0a5003e001c06387690211031e052801f000e00dc0634007800e1da40df4007806e001c5af40a5806e001c052876903d62d7a052c00708462ef40d3875d02ba02940a88d44814b00dc0d3875d02ba001c6a2931f0302029401f832f03662ce20d3c0371a81057601b8494806700cc3b4876718a502e64b887690ece2dda032c2150b1e123a02dc16f0d5a1ac401ec64b12e900de01b81b500b602e401e876103be2ef419780648173001c05c8761167102e60da8037000e016c5a2832f03ca0c6c032c383007d00de01b876100b6001c1594037836a00dc2a8862b0e62138400384d5167223042ad8d3b09de069c361856d0172056c2a4883f10921ec490d8097097a12fc3b8847b1d221fea01bc15d037e077c0d381b500b6001c01b830f0a1a07ec31681f903aa09ac36186cd0a3a0f8c1338271004a17cc35486430bc607bc277815b0a9221243d887832436025c0328237026208141a483951ea507be6a78bbf08121f0467840379836001c0df8d3b1a46230401b8d2c82bb06fc0da805b02ba07ba05cc03f017107be2b68007118234ec6918c1b006e32bc0ad820700fe10e40f9918f042a1e2c326403789de10f4658815b006e487a0dfc007167105762c3815c836b179402dc05b000e186a02dc1b500b6001c4b28621084e07ac20f8451037714cc06a88b1263e) (q (ReplayFast.packedGroup 6 0x1b1c2a380f88017001c030800b003600ec3ad803703c236b400380230a2a2f7201bc0070036002c01d87650eb600dc0308a9f15ba2b6c6f3851506f629dc53286dd02ee215c3f787e302661b1c569403b800e00dc00d800b00c2023404c803b01ee0bdc4e8805f17662e2c1cb82fb0165017e00d81e1011900ee00380a103c2029402f8d031b3230dc17d803a80bf001c02f8c1518a20c0401d40a58a2a0132050c00707ca1fac6f381e117ea2ecc5e9854b27ea03e204cc00700c2026407b89d1014207840528bb3072e02ce0808be28143489404cc00700c202643f580a11b06017e00393e300bd0286003871f22ae0f946268c15186e0c1c1cb83fd132d026600383e513a207845f88bb317a60c1c04c408d800e00dc00d800b07ca018454f831f072e02840598a7701722afc07b8a6502ee503c56e837b0dba0bd404640b987fa152c30a82f5264102ce00380610fd6379c532940f15b902860038a9f07fa0e5c18f83e515b6027c55f922514ee0bf40808ad2813f001c1fe80610a9618344bc932111660b7c17e87b324521fb453b861f04da1fac56e8a65083205dc3e6932906e500de03080a1006d017e17d8615013e199c9b3400b800e36ac003801b0166018405c80d100be034c06d820b27764da4361860903c22e2c5d98bd3166a002c04f834d0265036e003802301a7001c5328a9f02ee1b849dd88570d861fbc9d387e3105d034600380b9003602cc03087eb0b0e008c0038a65153e2b6c18f839702ee196a05cc00700c20d5406840b3804e0184196802a811b202c12c4061800e0184046828915160e9c24584c3246e3284643851d0a7602e45cd87c1016639a46328c7117fe328c370889d07be18542b0875b021e1d1a05cc00703c231c2046c0d3006e036c1d384c3272e02cc91b80970a3a14ec73480ef01e2006c04686c31d561e5a046c3df05de02343ad80b901f33cbc39440f1800e2aac56e8abf14ee1d6c46140ef800e122c6d540db80c2032a069c061006e1f0428e9237019503469ff80328197001c6684061800e0184647408d800e366428c8c5080c3001c030801b00660bbc0468e39000e065c6ce4079800e3672030c0070066006c0468037065e1c640308df7263e22c42b3841b01aa05c406b86430a661b7403c8d9d000e0bbc1ff86c7018a09a47ca85570a62340a062c007188502e60038d0310e6305205ac0071b1902662a581268127001c685408d800e323c0038033003636ac01b855507ee019c105822512c24f2c0038225094a310a033c007004500de01b804d800e2f7201bc037003500fe0038c8e806f001c0f08aca8067001c565402b800e36b2013c0071b55006e69f8007805607b40f58033005607b4003804d004e079400d87eb14c1006e01581ed000e01340f58a47000e00ac0f6804d158e019c003802707e6006c01b803f005607b40268ac90f0e118c459815724520714387851d0f822a7200dc03700ce00fc01581ed000e01340138ac903d6006c528922515b2223405a4037805607b4003804d03d6291c01b802b03da001c026808d004d00de033803f005607b4003804d03d600dc0498a3b149a10d4466880f0189024e003804d005607b400d8917004e2b242ad9225225e225447a834a806f00ac0f6803680cf00ac0f68007009a21d201bc01b000e0134568402b8056001c0268334805700ac59c8007009a009c39f855b0a82006c91280370fd6053c0bd809303c613340334093800e009c02680370fd6053c912873f00362ac452d81a90c3a2a643cc8098806f001c0139225009a1cfc049803f0f3200da049c87101250266003804d004e1cfc55484ef244a2a941f9855b0a821c4405a856f152221844318169272e1fec45a85f1012e1b0c7df84910e49019e05a856f017221849148ae8806f02d469d402b80562ce401b8d428057024c03380d116c203fc00380270e7e48945128d5f0056032c04c8c7481a3024c0338b39274e055c44b809703c603fc0038027244a1cfc06880cb16fa001c6a0809918d5034600380d31775032e00387eb004d00ce0198a46818f05bc01285f50d5502e63f5826d07e606bc5cf81690742430400089388127001c0268aa6811f061c942408d844a2b3a033c01b1a8900de0038225004d006e003808d011e006c033895d0a2a00dc9cb81da80cf001c033803f009a024c4348a608127001c0268504811b019c38c8007011e006c05c8007009a001c047801b03b61cfc912848b011a156c0f281ed029629a411f8a66811b076c003801b272e025c39f855b09164894512808d0056053c0bd860d099615bc431882d13162f2a047c007009a019c0038093011e009c03387eb007d023e033808e8127024c121408f811e2a440f18b9e811f07940f68a5680cf001c026806703e2001c0268335011d02d62ad80070f5d023e59c8067800e01340478066814b0bec1838b8c80cf019c0f2820e80cf001c026808f0e7e156c0038027244a2df43cc814f09de1ebc2b7802b00ce218a047c41b0ace0cbc38c8007004e1fac1bf408d955a078c5e2403784da1064329878880670134003c08d000e24d404688e5000f023405a803700661da4003808f1eb6122c5d54007806e023c052822309523b1c36a851d04c20e9c31886e9000e00fc06a88b1058a03c407785bb13121b9a003c007146d) (ReplayFast.packedGroup 6 0x91c0fb8a1c8053199400f8015123e046c1d380bd019a0cbc03085ed03a2074c0d28213076e0f0c82c80290272484c23c84752432206c8fe4029802a199448f821320b242dc07f9087027e00a404484e30912421c1898279114a02a48fe84c10f2601ec3df803922cd033604180850332067c09a812f019902f600f8665002a02f427582130299046e00f8665002a000c08d84eb042603ec0a6c91f0491046e001801f0cca02f407d80ed028a017c0a684e2817b007c332811b0426105c07685ed279e051409e82ad017a138a08dc01f0cca005448f806120b2046c8fe847708d648642ed92048237007c3328015123e471482c80610236486423c867f2426487425784e28237007c3328015123e47142d9881b21ce054c09e8147210e138c0dc814d0242046c15080ed0211054e25b8381243a1a0c909401f8cca159c20d931f02aa3cdc0c0801f0006017c0a682cb268d007e98f81950ace106c7328155003e37dc435866501aa0c1482a81531ea622c407285c3003e159c38c81b105820c4c86583ed041a0a44155829d2039092e45880e50b8605ac0b3805e849305cc8e242478992077a0a7c785090105060a08015029d091610380ca831b16040c64099840a0262121c8271706183c5ea40638a8e018a115c323272e05a42b983ef07b902ee1f683d50b6a1e4405d822a81f303e40bd81dd03c108fe1cd81c8847b02ec8654233820208840e2422f8cda19cc33c8689242908ae1dc8f1684530f7c99040f781ee10f40d742258736071a111c0832525087637486cf180a0c9c38683b70b61086e061862f09c212f2003c0071bc5085e00393988427001c198420f800e0dd20b9c00702e5000e0038002802b001c00a420b800e266a104c00709f5080e00392ac83f7001c1c241f9800e103a0fbc00722ad07ce003936a83e3001c4e841ef800e22720f6c0071a2d07ae0038bfe83d3001c5cd41e5800e32820f1c0071b2d07860038b7283bf001c6c141d9800e36d20eac00718c907260038b2e838f001c68141c5800e33d20dfc0071a3d06f60038be28377001c68941b5800e35220d9c007193106be0038dba835b001c6de41a9800e312a0d3c0071b4106760038b6a832f001c6c94193800e35420c5c0071765061e0038bc282f7001c6ad4175800e34ca0b8c0071815057e0038cca82bb001c66e415b800e32d20a8c00719c5053e0038a768297001c60a4141800e313a09dc007171504ce0038c36825b001c6104127800e3122090c007167d046e0038b748227001c5914111800e2d92087c00709b504360038c868213001c5884107800e3272080c00718e103e60038bf281ef001c6bc40f1800e3572077c0071b3103ae0038dca81a3001c65140cf800e3142055c1fd07160b6204cc4f7227e13d2047c3b702bd01ce1e1826f00e5022e16f827d04fe0a04831405f803600de00380371071015e0038110806f001c00a8dab000e00dc0108cd1000e007c45880d71bee000c35a80070eca227418192ad02023a14709404b800e30543708c4a806f001c0108665002a247c06d8007000600dc0258cd1000e199400a82b70bda03b427581710302061409e831922ae18f48e182fd01563142025c0070cca0cc407d8303238900de0038665074a113c19880fb03924712010c00716ba02e40038017002a0084017c0071b5100860458332802f001c00a802f002e338c6e18b731b96371c6cb8dbb02b6162c003801519c6000c10b8c4f0026034402b82f5040e0e9485e8d1d033a1b841da4017800e00bc00a801700422dc46e08ce1123e06b46dc4021800e000c06580211b3236f410b86c718a2015c0ba82f5040e1c248924021800e000c3ad80b300f2056c3638787117222f43f28781068e486c04b802109c2051c0a1808509d618fc16b80928043001c0108d02802f001c00b80cf16e1005e00382db005e1d6c06580b300f2029c0ee8217073a026400b402f8192001c24480db00424ab46d680070eb6032c059802f1b6a1f0c68b402f800e1d6c201807902b64e3408082a5006e0ba415b8c648043001c0d8800307624f2c3e08413074a061c227833701ca14ac1dc83c906520084a218085034a3b7402581bd0546017c01786ff2512023a06dc0b90165034e0178bca81a3001c00a8ce30006085c02b8175189d033e0ee8bf08157001c62580ab18290326003813a8173077402640b3800e2d72052c00501d5008e00380228143001c13b409f800e423c6104099800e166a030c0071add017e0038d27185a05d4662400b80161cfa011d3db17e9002e003800b00c20e9c02f809900664e5c26192370a3a027c20b922b25d24c1c12380470dae1c1401181fd09ca1abc1638f84813f017c00593970986033c92383a700c20d040b4814081330e9c1938e6080bf001c02f800b074e01841a08169035e38a43f58099272e48dc799851d0a42148c04f801b07be07841808bb313362fd43ad8148813f09b420c859f1c36110c94c829b020d0266003800b02d2032403087eb00be0e9c1a08aab14ca2afc54f83df0a9605dc04c8add0eb603e43618797063a0e6c9714099800e002c0308aab06822a7c02f816901922afc1ef83ef035e379c3238adb063a1d941cd809e811b1d6c30f405f800e36ac245800a80771bac1a7400b800e002c6684037800e0f9460a8c4918a2)))) (q (q (ReplayFast.packedGroup 6 0x93c45d80610efe1a4412381de8007000c0038297031e04cc02b80770c2a029a03bc01b000e000c0c783a1052e01dc2a3813300ae009416f93f91172029c42180bb014604240ce826909de02643f040a383ba028c46181e8812f18540ef400780ae009400180b105be001c0e88213012e05d409681870c2a4d9c07688bb02021f44134828b008a082204bc007012e082c04b81d100ae009400180b101da089413180cd073607544c181c8819b0e6c0a540978162001c0e880770a8e015c01282df012e00bc18681ef0452033430a80c4819b015c0ef409783a20054006824303e208a2003c133000e015c01280030036074406682251186077404b9397047d03360e8837d03bd001e09981cb00ae01dc01282df019a0c340e88101000e04340ea85470736185411440cd803602c402b8015026601dc0128003004e0f6c01781cb002a077412b839b038e07249cb8097048e02ec08b4057802a009c058811d005e084c186802500060b7c26180cd0212040402b818f03aa07bc1cd8429100e059491481070c3e0342066c0250162084c09a81a70036000c066804d031e092c049827b005504d600d8003098604d40498139831e036a09ac11d005e000c1b180b109c20c3401283a7026a19d409c813b0b9a165a09dc6a1110612f209cc973240604ea09ac30d00060e9c270835706ba1b3c15d813508b204e44b9813b920e016209cc0250de504d60048085121104ce05880c4823b0334006804c819b006c04a881d000501de00a8027019a01dc017800d004a000c00a80b1036a06ec088839b0986095a066c077005e003408e80cc80ef000c03b811d031e033208ec297000501de012800301620b7c0e88213023a06d40dd81d90736052403b81ac823b02c40e88213004a000c16f80cd036a05940dd81d904be06b2088c1bd03ba0442012c00300ce0a140b28077004a033608881b503ba06f2012c287004a02b600d839b0125009600183a7015a407403380b10cea000c14283a7043a0a1c18684e1019a047475280250b021b5c118835d033e1402012c3a7043a00940b683c1076e061208ec3c319fa05b436b816f004a192c35340cd874e17d415d8741269502b6058828500ce000c1d3821d015a1384066869b09e60aec47f8152819b019c27080cd0d4e12f4862813500b1033603384e10162000c14283a7043a1a5c0b786ed0e9a147429484bb026a04941248f84815b019c0588003061a0324143828502ca04cc03b83a7002a029c30a828f046608d40ee80cd03d101de1d380b107de130c91b8169272e047412c851d211204e409a80ad078216fc0d2875100ee1bfc02c4133874e04b40f5814b027608841cd81dd15fe130c0b4811d02664e2c05d9176851f02ec80e9177239a2bf41184285850a006a146c1ad0eb606d2143c01b00ce000c186810b050b074c0644281a1c206e483f427f81da0132030c5ef00c109f623b806084f311c4030427788de018213ac46d00c109ce235806084e311a4030426b88f2018200cc5450031098e022800a807302c401c414f8526053a130c0b108e5096600485c082b710644be412182b607140da87c30241095e109802f03e2093c45f880f2669094617a82e903d5093e017897900ce07dc36c80b4845f0c0c017406780ce00ba095c22f0ce604ac33986710cfa46fa126c421084a46f2124c5e90bba0162123c4c900c1054e1e1875280cf019c3b2801a80cf19940338152830b19d4961417f80c205fc451824e81571b5c36780aa82d70bd406240ed801a00bc18680ed279613ac2f6813d03020614165805f074e05aa02cc05900c108b68ca80bb887a018205cc62f011d0226044813d0186138a044c0b1028e051405780f2805b032c10380c4801f0a3c38c84191c3624dc13680b105a600b411683ed12ba02240078075054e02ec05c801a8177257414787190832386c49b802d045a0d4432a86370165003e00780ba841308240ba423583920884084421387be0fa4096420d8036074e3ad802a83a303c40a9416b861a011415b84eb01da17540a2813d07920eec13984e121e9055604782d282a704fc0134151980a016a0a6c2af05d239cc6ea413f802a00ca097c30b24d904ae8db866b2371010610a86410082051a045c08b213904a60a8860f19a5046e08d81292246096c8ad412984aa09348db411ba33a477c128913281e303fc00580f081eb0a241ce810081e3006c0f380b281d703ac080840d01e103ae20183ff01a102de11a91050ea9016605b831500b20e7a066c21f044203d40c540bd812a006a05bc315016e11d42339046816f410423791ee8163000c2b9830f005e0034054c0db003502560ee80b2811309bc0578095090a200203dc30305f204b201cc1291201007e00f812d05e207aa014c1311161007e17382fd020100363328015003e046c0c7800d01f613ac2f681850336247c9078ff10b2d003605e811b008a007c3328015123e003407480e501da04ac4c4821300f5003600f8665002a247c05e811b008a063c0308029001a00240b5803900f6022415b8212811302cc3328015123e0b7c7e180890036024c12f81a6811306fc07580cf01e20ff41cd85fe80f7439c84381b9016500a6332801f002a247c05e80cd00c200a40c28181055a00e409f84e3016202dc1894039802a199409c83190252) (ReplayFast.packedGroup 6 0x4c48ac82d9015633f2000c0010052379c00b4001806a00a41368665000604c409b81590002014c07b4001800604dc1de8019005204c403684e111460004102826d02b202140d1806b00fa00d40598023098a1824314829f25aa0ad449c81d1079e0fac02781030e59013e05381d101664c4410f88b911761f1c4218831009e06e4056826500e63ddc14680bb0b4d01ce8e8827123ad01b69ee8076806b048c014c02901fa008c00a80f9003200a48a8858109c20214226806b25121e7c7758137000602cc1f583cf03461314354870d0c121b0c0cf872d117620c402781b9006a0a0486a825b21a5013e05384a1006b036c08940298032008c0148003006a424409e80bf00c900d601a84e10032008c036804f00bd00d600c8023262200d2036c003017e04f4079809104c100d6001801b01b6034c05f83f301c500a6001939f120e04f405f80a88047006498884e10006016c0768045240639cc118890700121604226805f074e024c00d839b00aa03fc0504019806a017c04c805b03a2008c0148003026e22041f68131003213840d18083010a01cc226923f05521a7c036801b084a108412691ad04e246a2036c06d025e021c0998174813300d427080a70006008c09b81a31102021422680d4810f0a3409780bb026608cc8bb406da15e45fc8e891a30562021a01ac0fd0047002c270801900da00d4080802300bd00d6080801503ca000c05f83f30ae6070414480f502ae002c0a780870366034401a875b074a0a940ea406d803601b400c8003009a026406680bf07e6098412c813d07920f0c13780e1074a0e2204cc015004e0f7c38882e90126077405982610ae6099c0e780ca80db0064270800300b6024c0ef801b041e0ba40a78079017645aa011c01509c2000c04c40198032000c098813700d9006600b865309b9005e00d84e101da00540018017021a082c01180b9003204460bf931104b902e61d3804f01324c4405c410d8246025200cc26d0d3e0064448401782461994001806f002d041e0fc81fb030d02661d3804f0482026401a40ff85d2021a07bc017003502de089809981321d6c05b40b9a3ae045c8e840b781ee078a04cc1ad017603ba047c0bb035e18540934087821a02ec0d94065819a006a02dc01b008a033200cc3b725f1002e00c800b010e076a00cc1d10e3e000c047803d09c2041c00c8065203a02e400d805b010e00640018065013200f4270901d003602e409b9397016e089205cc01b01fe074438f8003011e00f427081070032019480e80870172194c20c84e727620dec29386ff1ede14b4069410788ba43142ed860481ff00640018065007a138480e808f010e066476d801b00b602e41bd86ff01a502e603c80c5007e077c171822c80b71084212809a807b0064047800300b6019410e86ad0d62193c01e405b80b6006404cc2970171016e0328019011e000c10e806301fe0f04921805b0f0a026202dc05b0c9e149207fc00300320194031816d02a21e1404c9397246e049428e93bf0ea61d4436b842e8133023c0018087003609440538111017602b48ca4065874e0062031c15b0c0205e200cc01b010e013403c8003011e0744043801926c6019404c401984261c440318019035207b40ae810704d20b8c0e7401989de03fc00c80c481ff000c27081d7013309440164063839a031404c81ed02ba0e5c031409989de00660ef80cb01760062031c1ed02ba065c18f820700c5023e0478003010e026402f83a7014e053c06ac01b016f044405d808123a210848d4408f816e000c1f980bf0d6603f40e0851d028e04f40d080d50ea61d3404786e90dda07fa06ac0030d3244347a940b79f96147435980b8810f021c0788032810f22c40728533263e1af406a864b002a159c0d88719008a021c23f40a1a062471c13c91ca80ab465c81282792335011608a801b001601141f780b701da0944006802f0006028402a8056816f002c02283b707de0454001931f1162159c05b819b060a0db2022c115001603fc02281aa81ff045400d800b01da094400180451fce015c050c0ed01d6094400a80ff048a05c409381410142268a08ac115001504ce3ad814d01a104be0e2875b037d04ae355812b005d01ee03d802e8253019c10b91c4823b1c2c31c411784e640ea089c1b5017605d2084c25102020b8409640cd8166079c01981390166079c01b80328173006c6fb80da8133026406180b8816318f40fb91c2813746a48d68273205d026610d84ab02da13840a881f4810f106c0068003005e08e40b684e10b0a016a016c02d00ad01fe201802a80ef222c1db812e80db1a54136815480af026489080b12236015c03f827504d6447424b900680af02c488d809b095e448c258823720c212b404c912100ae447413c90070346067c9879119217a070c892835d00ee0cfc0894057a62202647b080b12236026c258819f008601b402b808681630264890827d019a401a04dc0992242026c80380b122360336138923f223902c604d845b200d026e04c912104f209f488e85992235026638591192252109400d4077a23242f4892835d067e05c404d8033002a13840944057802a418485e81b9095e13844129123046e00bc0f0860f15fd009638285b0800f3f9412a8fe880070054013801b00ae009400a80b105be000c186802f03ee)) (q (ReplayFast.packedGroup 6 0x89c07880330bba000400185f7115e00e403d8057032a447c0068189003a138c0a140098012002c22b85dd00024bac991807b00ea005c000806701e200cc001813f027a03040584017800201ec017800701e200cc001813f002a00440c3812d038a064c3078177220216ac31e4015800e03c409f80f8802302cc003801103ba082a008c00703e202cc000802f0bfe05f2006c0f1006600dc04f40098e1603c401980130016115c2ee8003001a09b40918419001e4bac991905b001241dc101800701e200cc0018037030e07140c98177023e400a006c0f10066002c22b85dd0002001c001926f00e20222005c00b001a001c078803301fa02a2006c00b22b203c40198003000201ec02b806726ba0004005807b0002019c07880330006068c8d1400b8002019c078803300061c2c1204001801603c40198001001a00fc02f400d81e200cc000800d007a004a006c0f100660e8c006810b0456005a005c015001a002c02083a301e200cc00080030022008401180291ea5008e1d18323004a1bfc1db849a804319d44b9802100b201740049288804311548a94011802a0034005804107460424078803300021994001813f00ae008412a8253004e25cc011902d002246ac8a88eeb0bc646ec0958afd0912043c41b92af00d2066487f4023801a009c07880330006000401190910289009e006810901e200cc0018057004208ec1298015001601041d18031202a008e0068015001601041d185f322a21c140cc80de80430054006800b00820e8c07880330006042402191a2802b003408480f1006600040018026801b003407880330006000400a860b00261ac41d284110002000c01a870500761e341c9851e801b03c4019800300020054305801303a20e9402280230c86006c01083df000e00ac026800d0eb60b72010c665000601bc2198020804703c4019800300021ab400ac0f100660004001801500c6004a00ac01b26c607440e980f100660e9400a84110002000c10080a4802b0334078803326c6074430483a5008e22cc91480150046089c0008297007e4dfc3c2802b082203c4019800316ce1d249a886430dba139c00280dd0a5a0b2c0b38050808b03c4019854b0a9e0112023c0f100664fe4345854b008b151c059801d0169010e10681d080470e9407880330006008c378865101b1008e208804501e200cc00180230bea1a4c04e4023882201140218022808b1bac9f0404381e200cc00181fd0b7600c2011c0f10066000c00086ae802f006c066801383a2006c0e980ad0086010401181d10036004c04980f1006600041ef800303ba02cc091804501ae011c2148211002d011e02382f50351011e3e687b71196023417a80ce808b03c401983df03ba02cc09180030322005c0b58428802f201c4049229116a005c31a808d00964d9c0cb4043800e0132020c007009a006c0e881d301e200cc01180010036010401f80948083010407880330046000400180430346241c02280310053454c65e85810b0600a2022c0f10066068c00191590d0d010e02080f10066008c0008003236a40bc1358277237a176c8d640418212008c0788033000202f401fc003017e03f40a340238046074400d8007007e013403380f10066000c017813f03ba02cc09180c50c1e470c31e818d1c3a0f2c08c9275076e0eec0b0893705b100fe117801a804703c40198003004500d62fa85f309e607f414c80c6802f033c9b380ee8027001c083400d812e0312003c045006a0114078803300be016c078803301da003401780450006001c0098e730212005c0d1808501da011400180131ce6000401f938f043216042c1866300ba1aaa01fc0030062067c08e401781e200cc006802f0002000c0a3814501ca262400b863f008e04747b0401783020102003c0f100660034017800101da000c01f8017000e051c0a280af01d203844c48041874e0692003c00701e200cc006802f000200fc00b83ed05aa016c0e880450166153c1f580030346020c020816303020c947b7835b09da1b0c38286b10c121cb445c884300f2024c27a814d02250106000863f0ded001e07880330396001a00bc085002e08f201fc0f10066011402f403581e200cc006802f0002000c09f81b702ca0cca00bc0030086005a014c6630255009e020802c802b01fc20083ff07fa005428a93630315008e0b980fb02510066033807b0161005e024814680030324000800b041900560f4805b03a9001e13f803e8003002c00a84e10002005c00380eb004e077c00d8251018a152c02d861504520e7405180b3052e032a00bc01b000213840e880930426002c0f9839b018a0bd42148809116a4d9c0ef4007801600542708017016e005c27083a5000e330c00c801a800f005c2708001074a000c062801b05ea00643ca8007005100660018080802f138400a80010006031400b801900360bd4011400788b6228c149811b00ae094c1418006804746a422d811080331a7c66191fb003246a200bc02309c2005400083a50006178406284110876044c17a839d006a1a7c8e1809b011e005c0af403589c2000400185e1018a044c17a91ad04e246f2011c4e100020e9400180c50052008c08982f5234500a63ca88a30526022a011c001074a000c062919505ea006a00cc2f502f60bd430a8174802f17cc34c80010006) (q (ReplayFast.packedGroup 3 0x1c00480110035001e00a800100ce03c4019803704060482002c0f1006600141d3805e800b02cc000800702e60134002800b03ba08ca002c00102e64d3448380f10066000c00280ad00a9002e0028001005e03c4019800300c245ba004c0f10066000c037800f0025001600480f10066002c00680172622039c03885dd0002019c00180050bee060c2d980390a5a01ec04d4017801a4244005400d8016003407880330bba088c001813d028a1ff40008067005e4c4427180c3003e026a006c00d000b002c00483a5044e104407880330bba000400185f7115e1bfc0828005007201ec016400d80120e9400580090306) (ReplayFast.packedGroup 1 0xa001c9128e1d0986000403d80f10066000c10a802c800f00040788033000604fc00c8005000203c401984e3007d00160328005002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35959 : (runProg 6 (evenMask 217) (s35959,get4 s35959 0) p35959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h76 h80 h84 h96 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35959 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z6761,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4632 u39 39) u103 103) u112 112),(R Z7786 u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5427,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2714 113),Z6012,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3799,Z7010,(R Z163 u12 12)⟩,⟨Z1111,(R Z4815 u96 96),Z1111,Z1111⟩,⟨(R u109 Z1905 109),(R Z5549 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2855,Z6186,Z2855,Z2855⟩⟩,⟨⟨Z354,Z4142,Z7338,Z354⟩,⟨(R u20 Z1218 20),(R Z5096 u107 107),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2210 u44 44),(R (R Z5672 u39 39) u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3087 124),Z6420,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4422,Z7592,(R u76 Z539 76)⟩,⟨Z1394,(R Z5211 u96 96),Z1394,Z1394⟩,⟨(R u113 Z2506 113),(R Z5788 u100 100),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z6560,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z6815,(R u65 Z31 65)⟩,⟨(R u20 Z941 20),(R Z4702 u112 112),(R Z7848 u128 128),(R u20 Z941 20)⟩,⟨(R u16 Z1623 16),(R (R Z5459 u96 96) u112 112),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2768,Z6054,Z2768,Z2768⟩⟩,⟨⟨Z266,Z3848,Z7095,Z266⟩,⟨Z1140,Z4848,Z1140,Z1140⟩,⟨Z1947,(R Z5579 u112 112),Z1947,Z1947⟩,⟨Z2879,(R Z6231 u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u16 Z370 16),Z4196,Z7506,(R u16 Z370 16)⟩,⟨(R u29 Z1261 29),(R Z5121 u107 107),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2315 109),Z5704,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3169,Z6452,Z3169,Z3169⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4496 u112 112),Z7641,(R u108 (R u76 Z607 76) 108)⟩,⟨(R u76 Z1442 76),(R Z5237 u100 100),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2522,(R (R (R (R Z5823 u39 39) u103 103) u107 107) u112 112),Z2522,Z2522⟩,⟨Z3424,Z6608,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z6842,(R u65 Z64 65)⟩,⟨(R u20 Z994 20),(R Z4757 u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1730,(R (R (R Z5482 u39 39) u103 103) u107 107),Z1730,Z1730⟩,⟨Z2786,Z6090,Z2786,Z2786⟩⟩,⟨⟨Z288,Z3880,Z7205,Z288⟩,⟨Z1173,Z4872,Z1173,Z1173⟩,⟨Z1975,(R (R Z5610 u100 100) u106 106),Z1975,Z1975⟩,⟨Z2942,Z6280,Z2942,Z2942⟩⟩,⟨⟨Z402,Z4240,Z7526,Z402⟩,⟨Z1327,(R Z5144 u96 96),Z1327,Z1327⟩,⟨(R u45 Z2332 45),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3229,Z6488,Z3229,Z3229⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4536 u96 96) u112 112),Z7680,(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5262 u96 96) u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2558 113),(R (R Z5853 u107 107) u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,Z6664,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,Z6947,(R u1 Z101 1)⟩,⟨(R u20 Z1010 20),(R (R Z4776 u39 39) u103 103),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5525 u106 106),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2838 u103 103),Z6134,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z323 u39 39),Z3994,Z7251,(R Z323 u39 39)⟩,⟨(R u20 Z1202 20),Z4903,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2072,(R Z5643 u112 112),Z2072,Z2072⟩,⟨Z3018,Z6381,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4340 u39 39) u103 103),(R Z7556 u128 128),(R u76 Z486 76)⟩,⟨Z1359,(R (R Z5170 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u45 Z2394 45),(R Z5749 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3274,Z6526,Z3274,Z3274⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4589 u39 39) u103 103),(R Z7722 u128 128),(R u16 Z785 16)⟩,⟨(R u29 Z1505 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2613 113),Z5974,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3563,(R Z6712 u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z6795,(R u65 Z19 65)⟩,⟨Z900,(R (R Z4643 u39 39) u103 103),Z7804,Z900⟩,⟨(R u29 Z1566 29),(R Z5436 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2734,Z6020,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z3816,Z7039,(R u1 Z195 1)⟩,⟨Z1118,(R Z4819 u106 106),Z1118,Z1118⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨Z2859,Z6196,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4158 u39 39) u103 103),Z7490,(R u16 Z358 16)⟩,⟨Z1230,(R Z5104 u96 96),Z1230,Z1230⟩,⟨(R u45 Z2298 45),(R (R (R Z5681 u39 39) u103 103) u107 107),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6430,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4435,Z7620,(R u76 Z546 76)⟩,⟨Z1407,(R Z5216 u107 107),Z1407,Z1407⟩,⟨(R u113 Z2510 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,Z6570,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z6820,(R u1 Z36 1)⟩,⟨Z980,(R Z4707 u112 112),Z980,Z980⟩,⟨Z1628,(R Z5464 u100 100),Z1628,Z1628⟩,⟨Z2773,Z6062,Z2773,Z2773⟩⟩,⟨⟨Z270,Z3856,(R Z7117 u128 128),Z270⟩,⟨Z1145,(R (R Z4852 u96 96) u106 106),Z1145,Z1145⟩,⟨Z1956,(R (R Z5590 u39 39) u103 103),Z1956,Z1956⟩,⟨(R Z2888 u128 128),Z6244,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z380,(R Z4212 u96 96),(R Z7511 u128 128),Z380⟩,⟨(R u93 Z1292 93),Z5129,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2319 109),(R (R Z5713 u96 96) u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3181,Z6460,Z3181,Z3181⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4518 u96 96),(R Z7651 u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),(R Z5242 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z5828 u39 39) u103 103) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,Z6616,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R Z6855 u128 128),(R u65 Z68 65)⟩,⟨(R u20 Z998 20),(R Z4761 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5489 u106 106) u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2810 u39 39),(R Z6098 u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z293,Z3884,Z7213,Z293⟩,⟨Z1181,(R (R (R Z4877 u39 39) u103 103) u107 107),Z1181,Z1181⟩,⟨Z2042,(R (R Z5617 u39 39) u103 103),Z2042,Z2042⟩,⟨(R Z2967 u60 60),Z6351,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4314,Z7533,(R u1 Z408 1)⟩,⟨Z1333,(R (R (R Z5149 u39 39) u100 100) u103 103),Z1333,Z1333⟩,⟨(R u45 Z2336 45),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3235,Z6496,Z3235,Z3235⟩⟩,⟨⟨Z722,(R Z4547 u96 96),Z7689,Z722⟩,⟨(R u93 Z1493 93),(R Z5267 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2578 49),(R Z5865 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3512,(R Z6672 u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,Z6953,(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4782,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R Z5533 u96 96),Z1821,Z1821⟩,⟨Z2842,Z6146,Z2842,Z2842⟩⟩,⟨⟨Z331,(R Z4010 u100 100),Z7290,Z331⟩,⟨(R u20 Z1206 20),Z5064,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2080 u103 103) u112 112),Z5649,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u124 Z3026 124),Z6394,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4352 u112 112),Z7567,(R u76 Z497 76)⟩,⟨Z1369,(R Z5177 u106 106),Z1369,Z1369⟩,⟨(R (R (R Z2433 u103 103) u107 107) u112 112),(R Z5757 u100 100),(R (R (R Z2433 u103 103) u107 107) u112 112),(R (R (R Z2433 u103 103) u107 107) u112 112)⟩,⟨Z3284,Z6534,Z3284,Z3284⟩⟩,⟨⟨(R u16 Z792 16),(R Z4595 u106 106),(R Z7729 u128 128),(R u16 Z792 16)⟩,⟨(R u29 Z1509 29),(R (R Z5298 u107 107) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2617 113),Z5984,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3569,Z6725,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z6803,(R u65 Z23 65)⟩,⟨Z928,(R (R Z4654 u106 106) u112 112),(R Z7811 u128 128),Z928⟩,⟨(R u93 Z1590 93),(R Z5443 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2750,(R Z6028 u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3824,Z7084,(R u65 Z232 65)⟩,⟨Z1122,(R Z4827 u96 96),Z1122,Z1122⟩,⟨Z1930,(R (R Z5562 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2866,Z6203,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z362 16),(R Z4164 u106 106),Z7495,(R u16 Z362 16)⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z5110 u112 112),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R u45 Z2302 45),(R (R Z5687 u106 106) u107 107),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6436,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z593 76),Z4462,(R Z7626 u128 128),(R u76 Z593 76)⟩,⟨Z1411,Z5221,Z1411,Z1411⟩,⟨(R u113 Z2514 113),(R Z5801 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3376,Z6582,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z6829,(R u1 Z40 1)⟩,⟨(R Z984 u84 84),Z4730,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5473 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2777,Z6070,Z2777,Z2777⟩⟩,⟨⟨Z277,Z3868,Z7158,Z277⟩,⟨Z1154,(R Z4858 u96 96),Z1154,Z1154⟩,⟨Z1963,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1963,Z1963⟩,⟨(R Z2892 u128 128),Z6252,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z386,(R (R Z4223 u39 39) u103 103),Z7516,Z386⟩,⟨Z1309,Z5136,Z1309,Z1309⟩,⟨(R u109 Z2323 109),(R (R Z5719 u96 96) u107 107),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3205 u128 128),Z6472,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4523 u39 39) u96 96) u103 103),Z7662,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1475 29),Z5249,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2550 113),(R (R Z5834 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,Z6624,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z6871,Z87⟩,⟨(R u20 Z1002 20),Z4767,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1763 u106 106),(R Z5502 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2820,Z6120,Z2820,Z2820⟩⟩,⟨⟨Z297,Z3891,Z7227,Z297⟩,⟨Z1193,(R (R Z4882 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2047,(R (R (R Z5627 u39 39) u103 103) u112 112),Z2047,Z2047⟩,⟨Z2979,Z6358,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),(R Z4326 u96 96),Z7541,(R u65 Z446 65)⟩,⟨Z1347,(R Z5158 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2363 109),(R (R (R Z5738 u96 96) u107 107) u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3260 u128 128),Z6504,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4553 u100 100),(R Z7696 u128 128),(R Z771 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5279 u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2588 49),Z5954,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3531,Z6680,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z6970 u128 128),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z4804,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R (R Z5537 u96 96) u112 112),Z1828,Z1828⟩,⟨Z2846,Z6154,Z2846,Z2846⟩⟩,⟨⟨Z343,(R (R Z4019 u39 39) u103 103),Z7310,Z343⟩,⟨Z1210,Z5069,Z1210,Z1210⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z5656 u96 96) u106 106),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u124 Z3034 124),Z6404,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z512,(R Z4378 u96 96),Z7575,Z512⟩,⟨Z1380,(R Z5183 u112 112),Z1380,Z1380⟩,⟨(R u49 Z2490 49),(R (R (R Z5764 u39 39) u100 100) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,Z6540,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R Z4604 u112 112),(R Z7740 u128 128),(R u16 (R Z799 u12 12) 16)⟩,⟨(R u93 Z1533 93),(R Z5303 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2649 u60 60),Z5992,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3575,Z6742,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,Z6808,(R u65 Z27 65)⟩,⟨(R Z932 u84 84),(R Z4671 u106 106),(R Z7839 u128 128),(R Z932 u84 84)⟩,⟨(R u93 Z1594 93),(R Z5455 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2757,Z6036,Z2757,Z2757⟩⟩,⟨⟨Z255,Z3830,Z7089,Z255⟩,⟨Z1135,(R Z4838 u96 96),Z1135,Z1135⟩,⟨Z1940,(R (R Z5567 u106 106) u112 112),Z1940,Z1940⟩,⟨Z2872,Z6214,Z2872,Z2872⟩⟩,⟨⟨Z366,Z4176,Z7501,Z366⟩,⟨(R (R Z1252 u84 84) u96 96),(R Z5116 u96 96),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨(R u45 Z2310 45),(R Z5697 u107 107),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6444,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4484 u39 39) u103 103),Z7635,(R u108 (R u76 Z600 76) 108)⟩,⟨(R u20 Z1415 20),(R (R Z5227 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u113 Z2518 113),(R Z5810 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,Z6592,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,Z6834,(R u1 Z45 1)⟩,⟨(R u20 Z990 20),Z4753,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5477,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2782,Z6082,Z2782,Z2782⟩⟩,⟨⟨Z284,Z3876,Z7174,Z284⟩,⟨Z1169,(R Z4867 u100 100),Z1169,Z1169⟩,⟨Z1971,(R Z5606 u96 96),Z1971,Z1971⟩,⟨(R u113 Z2927 113),Z6270,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z395,(R Z4232 u107 107),(R Z7521 u128 128),Z395⟩,⟨Z1316,(R (R (R Z5140 u39 39) u96 96) u103 103),Z1316,Z1316⟩,⟨(R u109 Z2328 109),(R Z5724 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z6480,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4528 u96 96) u106 106),Z7674,(R u16 Z682 16)⟩,⟨(R u93 Z1485 93),(R (R Z5258 u96 96) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2554 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3470,Z6656,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R Z6880 u128 128),(R u1 Z91 1)⟩,⟨(R u20 Z1006 20),Z4772,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1789,(R Z5516 u112 112),Z1789,Z1789⟩,⟨(R Z2834 u103 103),Z6128,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z302,Z3980,Z7242,Z302⟩,⟨Z1198,(R Z4888 u106 106),Z1198,Z1198⟩,⟨(R Z2053 u39 39),(R Z5634 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2990,Z6368,Z2990,Z2990⟩⟩,⟨⟨Z466,Z4334,(R Z7545 u128 128),Z466⟩,⟨Z1355,(R (R (R Z5165 u39 39) u103 103) u106 106),Z1355,Z1355⟩,⟨Z2382,(R (R Z5743 u96 96) u112 112),Z2382,Z2382⟩,⟨Z3267,Z6516,Z3267,Z3267⟩⟩,⟨⟨Z776,(R (R Z4570 u100 100) u112 112),Z7706,Z776⟩,⟨(R u29 Z1501 29),(R (R (R Z5285 u39 39) u103 103) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2603 113),Z5962,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3538,(R Z6688 u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z6982,(R u65 Z130 65)⟩,⟨Z1095,Z4809,Z1095,Z1095⟩,⟨Z1837,(R Z5542 u100 100),Z1837,Z1837⟩,⟨Z2850,Z6178,Z2850,Z2850⟩⟩,⟨⟨(R Z350 u103 103),Z4130,Z7317,(R Z350 u103 103)⟩,⟨(R u20 Z1214 20),Z5090,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2159 u44 44),(R Z5661 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3080 124),Z6412,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z532,(R Z4396 u106 106),Z7580,Z532⟩,⟨Z1384,Z5189,Z1384,Z1384⟩,⟨(R u49 Z2495 49),(R (R Z5781 u100 100) u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3326,Z6552,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4627 u39 39) u103 103) u107 107),Z7761,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1552 u96 96),Z5312,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨Z2681,Z6000,Z2681,Z2681⟩,⟨Z3589,Z6754,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z6768,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4634 u39 39) u103 103),Z7789,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5432 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2719 113),Z6014,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3810,Z7029,(R u76 Z172 76)⟩,⟨Z1114,(R Z4816 u100 100),Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z5550 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2856,Z6188,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z355 16),(R Z4146 u96 96),Z7341,(R u16 Z355 16)⟩,⟨(R u20 Z1219 20),(R Z5097 u112 112),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z2211 u44 44),(R Z5675 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6426,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4426 u96 96),Z7606,(R u76 Z541 76)⟩,⟨Z1395,Z5213,Z1395,Z1395⟩,⟨(R u113 Z2507 113),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,Z6564,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z6817 u128 128),(R u65 Z32 65)⟩,⟨(R u20 Z943 20),(R Z4703 u112 112),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1624,(R Z5460 u96 96),Z1624,Z1624⟩,⟨Z2769,Z6056,Z2769,Z2769⟩⟩,⟨⟨Z267,Z3850,Z7096,Z267⟩,⟨Z1142,(R (R Z4849 u96 96) u100 100),Z1142,Z1142⟩,⟨Z1948,(R Z5580 u112 112),Z1948,Z1948⟩,⟨Z2882,(R Z6232 u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u16 Z371 16),Z4203,Z7507,(R u16 Z371 16)⟩,⟨(R u93 Z1281 93),(R Z5122 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2316 109),(R (R (R (R Z5709 u39 39) u96 96) u100 100) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,Z6454,Z3176,Z3176⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4506,(R Z7642 u128 128),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u124 Z1443 124),Z5238,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2523 49),(R (R (R Z5824 u39 39) u103 103) u107 107),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3427,Z6610,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R Z6847 u128 128),(R u65 Z65 65)⟩,⟨(R u20 Z995 20),(R Z4758 u100 100),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1734,(R (R (R Z5483 u39 39) u103 103) u112 112),Z1734,Z1734⟩,⟨Z2787,Z6092,Z2787,Z2787⟩⟩,⟨⟨Z289,Z3881,Z7206,Z289⟩,⟨Z1175,Z4874,Z1175,Z1175⟩,⟨Z1976,(R (R Z5611 u100 100) u107 107),Z1976,Z1976⟩,⟨Z2946,(R Z6292 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z403 u80 80),Z4246,Z7528,(R Z403 u80 80)⟩,⟨Z1328,(R Z5146 u96 96),Z1328,Z1328⟩,⟨(R u45 Z2333 45),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3232,(R Z6490 u128 128),Z3232,Z3232⟩⟩,⟨⟨(R Z719 u80 80),(R Z4538 u96 96),(R Z7681 u128 128),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5263 u96 96) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2575,(R (R Z5855 u107 107) u112 112),Z2575,Z2575⟩,⟨Z3503,Z6666,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,Z6948,(R u1 Z103 1)⟩,⟨(R u20 Z1011 20),(R Z4777 u106 106),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5526 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2839 u103 103),Z6136,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z325 u39 39),Z3996,Z7257,(R Z325 u39 39)⟩,⟨Z1203,Z5058,Z1203,Z1203⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),(R Z5645 u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨Z3019,Z6382,Z3019,Z3019⟩⟩,⟨⟨(R u76 Z488 76),(R Z4343 u106 106),Z7557,(R u76 Z488 76)⟩,⟨Z1360,(R (R Z5171 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u45 Z2395 45),(R Z5752 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3278,Z6528,Z3278,Z3278⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4590 u39 39) u103 103),Z7723,(R u16 Z786 16)⟩,⟨(R u29 Z1506 29),(R (R Z5293 u106 106) u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2614 113),Z5978,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3564,Z6719,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z6798,(R u65 Z20 65)⟩,⟨Z908,(R (R Z4644 u39 39) u103 103),(R Z7807 u128 128),Z908⟩,⟨(R u29 Z1567 29),(R Z5438 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2743,Z6022,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z221 65),Z3818,Z7054,(R u65 Z221 65)⟩,⟨Z1119,(R Z4821 u112 112),Z1119,Z1119⟩,⟨Z1925,(R (R (R Z5559 u39 39) u103 103) u106 106),Z1925,Z1925⟩,⟨Z2860,Z6198,Z2860,Z2860⟩⟩,⟨⟨Z359,(R (R Z4159 u39 39) u103 103),Z7491,Z359⟩,⟨Z1231,Z5106,Z1231,Z1231⟩,⟨(R u45 Z2299 45),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6431,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z550,(R (R Z4438 u39 39) u103 103),(R Z7622 u128 128),Z550⟩,⟨Z1408,(R Z5217 u112 112),Z1408,Z1408⟩,⟨(R u113 Z2511 113),(R (R Z5796 u106 106) u107 107),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,Z6572,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,Z6821,(R u1 Z37 1)⟩,⟨Z981,Z4714,Z981,Z981⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5465 u39 39) u100 100) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2774,Z6064,Z2774,Z2774⟩⟩,⟨⟨Z273,Z3857,Z7122,Z273⟩,⟨Z1146,(R (R Z4854 u96 96) u112 112),Z1146,Z1146⟩,⟨Z1960,(R Z5593 u112 112),Z1960,Z1960⟩,⟨Z2889,Z6246,Z2889,Z2889⟩⟩,⟨⟨Z382,Z4219,Z7512,Z382⟩,⟨(R u93 Z1293 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),(R (R Z5716 u96 96) u100 100),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3182,Z6462,Z3182,Z3182⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4519 u96 96),Z7654,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),Z5243,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z5830 u39 39) u103 103) u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,Z6618,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z6857,(R u65 Z69 65)⟩,⟨(R u20 Z999 20),(R Z4763 u112 112),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5494 u107 107) u112 112),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2815,(R Z6100 u128 128),Z2815,Z2815⟩⟩,⟨⟨Z294,Z3885,Z7216,Z294⟩,⟨Z1182,(R (R (R Z4878 u39 39) u103 103) u112 112),Z1182,Z1182⟩,⟨Z2044,(R Z5620 u112 112),Z2044,Z2044⟩,⟨(R Z2970 u60 60),Z6354,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z429,Z4316,Z7534,Z429⟩,⟨Z1335,(R (R Z5152 u100 100) u112 112),Z1335,Z1335⟩,⟨(R u45 Z2337 45),(R (R Z5734 u96 96) u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z6498,Z3237,Z3237⟩⟩,⟨⟨Z724,(R Z4548 u96 96),Z7691,Z724⟩,⟨(R u93 Z1494 93),(R (R (R Z5269 u39 39) u100 100) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2579 49),(R Z5868 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3527,Z6674,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z6956,(R u65 Z117 65)⟩,⟨(R u29 Z1050 29),Z4783,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1822,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1822,Z1822⟩,⟨Z2843,Z6148,Z2843,Z2843⟩⟩,⟨⟨Z332,(R Z4012 u100 100),Z7307,Z332⟩,⟨(R u20 Z1207 20),(R (R Z5065 u39 39) u103 103),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R Z5653 u96 96) u100 100),(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,⟨(R u124 Z3029 124),(R Z6398 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4356,Z7568,(R u76 Z499 76)⟩,⟨Z1370,(R (R Z5178 u107 107) u112 112),Z1370,Z1370⟩,⟨(R u16 Z2451 16),(R Z5759 u100 100),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R Z3285 u60 60),Z6535,(R Z3285 u60 60),(R Z3285 u60 60)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4596 u106 106),(R Z7732 u128 128),(R u16 Z793 16)⟩,⟨(R u29 Z1510 29),(R Z5299 u107 107),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2626,Z5986,Z2626,Z2626⟩,⟨Z3570,Z6734,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z6805 u128 128),(R u65 Z24 65)⟩,⟨Z929,(R (R Z4655 u106 106) u112 112),(R Z7814 u128 128),Z929⟩,⟨(R u93 Z1591 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2752,Z6030,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z233 65),Z3826,Z7085,(R u65 Z233 65)⟩,⟨Z1132,(R (R Z4830 u39 39) u103 103),Z1132,Z1132⟩,⟨Z1934,(R (R Z5564 u39 39) u103 103),Z1934,Z1934⟩,⟨Z2867,Z6204,Z2867,Z2867⟩⟩,⟨⟨Z363,(R Z4166 u107 107),Z7496,Z363⟩,⟨(R (R Z1249 u84 84) u96 96),Z5111,(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨(R u45 Z2303 45),(R (R Z5688 u106 106) u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6438,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z594 76),Z4466,(R Z7629 u128 128),(R u76 Z594 76)⟩,⟨Z1412,Z5223,Z1412,Z1412⟩,⟨(R u113 Z2515 113),(R (R Z5802 u107 107) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3378,Z6584,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,Z6830,(R u1 Z41 1)⟩,⟨(R Z985 u84 84),Z4731,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2778,Z6072,Z2778,Z2778⟩⟩,⟨⟨Z281,Z3873,Z7165,Z281⟩,⟨Z1155,(R Z4859 u100 100),Z1155,Z1155⟩,⟨Z1966,(R (R Z5601 u96 96) u106 106),Z1966,Z1966⟩,⟨Z2893,Z6256,Z2893,Z2893⟩⟩,⟨⟨Z389,(R (R Z4224 u39 39) u103 103),Z7517,Z389⟩,⟨Z1310,Z5137,Z1310,Z1310⟩,⟨(R u109 Z2324 109),(R (R Z5720 u96 96) u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u128 128),Z6474,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4524 u39 39) u96 96) u103 103),Z7663,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),(R Z5253 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2551 113),(R (R Z5837 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,(R Z6626 u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R Z6873 u128 128),Z88⟩,⟨(R u20 Z1003 20),Z4769,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1765,Z5504,Z1765,Z1765⟩,⟨Z2822,Z6122,Z2822,Z2822⟩⟩,⟨⟨Z298,Z3892,Z7228,Z298⟩,⟨Z1195,(R (R Z4884 u106 106) u112 112),Z1195,Z1195⟩,⟨Z2048,(R (R Z5628 u39 39) u103 103),Z2048,Z2048⟩,⟨(R u124 Z2983 124),Z6362,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4327 u96 96),Z7542,(R u65 Z447 65)⟩,⟨Z1348,(R Z5160 u112 112),Z1348,Z1348⟩,⟨(R u109 Z2364 109),(R (R Z5739 u96 96) u107 107),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3261 u128 128),Z6510,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4556 u100 100),Z7699,(R Z772 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5280 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2589 49),Z5956,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3533,Z6682,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,Z6971,(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R (R Z4805 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z5538 u96 96),Z1830,Z1830⟩,⟨Z2847,Z6156,Z2847,Z2847⟩⟩,⟨⟨Z347,(R (R Z4020 u39 39) u103 103),Z7311,Z347⟩,⟨Z1211,Z5071,Z1211,Z1211⟩,⟨Z2156,(R (R Z5657 u96 96) u107 107),Z2156,Z2156⟩,⟨Z3038,Z6406,Z3038,Z3038⟩⟩,⟨⟨Z525,(R Z4382 u100 100),Z7576,Z525⟩,⟨Z1381,(R Z5185 u112 112),Z1381,Z1381⟩,⟨(R u49 Z2491 49),(R (R (R Z5766 u39 39) u100 100) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,Z6546,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z4608,Z7742,(R u16 (R Z803 u12 12) 16)⟩,⟨(R u93 Z1534 93),(R Z5305 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 Z2659 124),Z5994,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3577,Z6750,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,Z6810,(R u65 Z28 65)⟩,⟨(R Z933 u84 84),(R Z4680 u107 107),Z7844,(R Z933 u84 84)⟩,⟨(R u93 Z1595 93),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2762,Z6046,Z2762,Z2762⟩⟩,⟨⟨Z261,Z3842,Z7090,Z261⟩,⟨Z1137,Z4840,Z1137,Z1137⟩,⟨Z1941,(R Z5571 u106 106),Z1941,Z1941⟩,⟨Z2873,Z6216,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z367 16),Z4186,Z7502,(R u16 Z367 16)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5117 u100 100),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u45 Z2312 45),(R Z5698 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6446 u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4487 u106 106),Z7637,(R u108 (R u76 Z601 76) 108)⟩,⟨(R u20 Z1418 20),(R Z5230 u112 112),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u113 Z2519 113),Z5816,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3386,Z6596,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z61,Z3691,(R Z6838 u128 128),Z61⟩,⟨(R u20 Z991 20),Z4754,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨Z2783,Z6084,Z2783,Z2783⟩⟩,⟨⟨Z285,Z3877,Z7202,Z285⟩,⟨Z1170,(R (R Z4868 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1972,(R Z5607 u96 96),Z1972,Z1972⟩,⟨(R u113 Z2928 113),Z6272,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z398,(R Z4234 u112 112),Z7522,Z398⟩,⟨Z1321,(R (R Z5141 u96 96) u106 106),Z1321,Z1321⟩,⟨Z2329,(R (R (R (R Z5725 u39 39) u96 96) u103 103) u106 106),Z2329,Z2329⟩,⟨Z3211,Z6482,Z3211,Z3211⟩⟩,⟨⟨Z696,(R (R Z4530 u96 96) u107 107),Z7676,Z696⟩,⟨(R u93 Z1486 93),(R Z5259 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2555 113),(R (R Z5845 u106 106) u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3472,Z6658,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,Z6887,(R u1 Z92 1)⟩,⟨(R u20 Z1007 20),(R Z4773 u96 96),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1791 u39 39),(R Z5521 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2835,Z6130,Z2835,Z2835⟩⟩,⟨⟨Z308,Z3982,Z7246,Z308⟩,⟨Z1199,(R Z4894 u112 112),Z1199,Z1199⟩,⟨(R Z2054 u39 39),(R Z5637 u106 106),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2997 u106 106),Z6370,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z478,Z4336,Z7552,Z478⟩,⟨Z1356,(R (R (R Z5166 u39 39) u103 103) u107 107),Z1356,Z1356⟩,⟨(R u45 Z2383 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3268,Z6518,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z779 16),(R Z4576 u100 100),Z7707,(R u16 Z779 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5286 u39 39) u103 103) u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2604 113),Z5964,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3539,(R Z6700 u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z6987,Z139⟩,⟨Z1105,Z4811,Z1105,Z1105⟩,⟨Z1871,(R (R (R Z5543 u39 39) u100 100) u103 103),Z1871,Z1871⟩,⟨Z2851,Z6179,Z2851,Z2851⟩⟩,⟨⟨(R Z351 u103 103),Z4132,Z7320,(R Z351 u103 103)⟩,⟨Z1215,(R Z5091 u96 96),Z1215,Z1215⟩,⟨(R Z2160 u44 44),(R Z5662 u96 96),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6414,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4402 u112 112),Z7582,(R Z533 u12 12)⟩,⟨Z1385,Z5192,Z1385,Z1385⟩,⟨(R u49 Z2496 49),(R (R Z5782 u100 100) u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3333,Z6554,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4628 u39 39) u103 103) u107 107),(R Z7762 u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,(R Z5420 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2682 49),Z6006,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3591,Z6755,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z6793,(R u1 Z10 1)⟩,⟨Z883,(R (R Z4636 u39 39) u103 103),(R Z7793 u128 128),Z883⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2720 113),Z6016,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3811,(R Z7030 u128 128),(R u76 Z178 76)⟩,⟨Z1116,Z4817,Z1116,Z1116⟩,⟨(R u109 Z1917 109),(R (R Z5551 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2857,Z6190,Z2857,Z2857⟩⟩,⟨⟨Z356,(R Z4148 u96 96),Z7390,Z356⟩,⟨(R u20 Z1220 20),Z5100,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R Z2212 u44 44),Z5679,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6428,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4427 u96 96),Z7607,(R u76 Z543 76)⟩,⟨Z1402,(R (R Z5214 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u113 Z2508 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,(R Z6566 u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z6818,(R u65 Z34 65)⟩,⟨Z962,(R Z4704 u112 112),Z962,Z962⟩,⟨(R u16 Z1625 16),(R Z5462 u96 96),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2771,Z6058,Z2771,Z2771⟩⟩,⟨⟨Z268,Z3854,Z7107,Z268⟩,⟨Z1143,(R Z4850 u96 96),Z1143,Z1143⟩,⟨Z1949,Z5583,Z1949,Z1949⟩,⟨Z2885,Z6238,Z2885,Z2885⟩⟩,⟨⟨Z372,(R Z4210 u96 96),Z7509,Z372⟩,⟨(R u93 Z1286 93),Z5126,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z5711 u96 96) u100 100) u107 107),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3179,Z6456,Z3179,Z3179⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4507,Z7643,(R (R u76 Z612 76) u80 80)⟩,⟨(R u124 (R u76 Z1449 76) 124),(R (R Z5239 u39 39) u103 103),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u49 Z2524 49),(R (R (R Z5826 u39 39) u103 103) u107 107),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3430,Z6612,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,Z6848,(R u65 Z66 65)⟩,⟨(R u20 Z996 20),Z4759,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1735,(R (R Z5486 u39 39) u103 103),Z1735,Z1735⟩,⟨Z2796,Z6094,Z2796,Z2796⟩⟩,⟨⟨Z290,Z3882,Z7207,Z290⟩,⟨Z1179,Z4875,Z1179,Z1179⟩,⟨Z2030,(R (R Z5612 u100 100) u112 112),Z2030,Z2030⟩,⟨Z2952,Z6349,Z2952,Z2952⟩⟩,⟨⟨(R Z404 u80 80),Z4247,Z7529,(R Z404 u80 80)⟩,⟨Z1329,(R Z5147 u96 96),Z1329,Z1329⟩,⟨(R u45 Z2334 45),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3233,(R Z6492 u128 128),Z3233,Z3233⟩⟩,⟨⟨(R Z720 u80 80),(R Z4540 u96 96),(R Z7684 u128 128),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5264 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2576 49),(R Z5862 u107 107),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3506,Z6668,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z6949,(R u1 Z104 1)⟩,⟨(R u20 Z1013 20),(R Z4779 u112 112),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5527 u112 112),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2840,Z6138,Z2840,Z2840⟩⟩,⟨⟨Z328,(R Z4006 u96 96),Z7285,Z328⟩,⟨Z1204,Z5060,Z1204,Z1204⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),(R Z5646 u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,⟨(R Z3021 u60 60),Z6383,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z491,(R Z4350 u112 112),Z7559,Z491⟩,⟨Z1363,(R (R Z5173 u106 106) u112 112),Z1363,Z1363⟩,⟨(R u45 Z2398 45),(R (R (R Z5753 u39 39) u100 100) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3279,(R Z6530 u128 128),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4591 u39 39) u103 103),Z7725,(R u16 Z787 16)⟩,⟨(R u29 Z1507 29),(R Z5294 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2615 113),Z5980,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3566,Z6720,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z6800,(R u65 Z21 65)⟩,⟨Z926,(R (R Z4647 u39 39) u103 103),Z7808,Z926⟩,⟨(R u29 Z1568 29),Z5439,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2748,Z6024,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z226 65),Z3821,Z7082,(R u65 Z226 65)⟩,⟨Z1120,Z4822,Z1120,Z1120⟩,⟨Z1927,(R (R (R Z5560 u39 39) u103 103) u107 107),Z1927,Z1927⟩,⟨Z2862,Z6200,Z2862,Z2862⟩⟩,⟨⟨Z360,(R (R Z4160 u39 39) u103 103),Z7492,Z360⟩,⟨Z1237,(R (R Z5107 u39 39) u103 103),Z1237,Z1237⟩,⟨(R u45 Z2300 45),(R (R Z5683 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6432,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z555,(R Z4450 u112 112),Z7624,Z555⟩,⟨Z1409,Z5218,Z1409,Z1409⟩,⟨(R u113 Z2512 113),(R (R Z5797 u106 106) u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,Z6578,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z6823,(R u1 Z38 1)⟩,⟨Z982,Z4718,Z982,Z982⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5468 u100 100) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2775,Z6066,Z2775,Z2775⟩⟩,⟨⟨Z275,Z3861,Z7123,Z275⟩,⟨Z1147,(R Z4855 u96 96),Z1147,Z1147⟩,⟨Z1961,(R (R Z5598 u96 96) u100 100),Z1961,Z1961⟩,⟨(R Z2890 u128 128),Z6248,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z383,Z4220,Z7513,Z383⟩,⟨Z1304,(R Z5132 u107 107),Z1304,Z1304⟩,⟨(R u109 Z2321 109),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,Z6464,Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4520 u96 96),(R Z7659 u128 128),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),Z5245,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z5831 u39 39) u103 103) u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3455,Z6620,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z6862 u128 128),(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),Z4764,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1761 u100 100),(R Z5499 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2817,Z6114,Z2817,Z2817⟩⟩,⟨⟨Z295,Z3886,Z7221,Z295⟩,⟨Z1184,(R (R Z4879 u39 39) u103 103),Z1184,Z1184⟩,⟨Z2045,(R (R (R Z5625 u39 39) u103 103) u106 106),Z2045,Z2045⟩,⟨(R u124 Z2973 124),Z6355,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4319,Z7536,(R u65 Z434 65)⟩,⟨Z1343,(R Z5156 u100 100),Z1343,Z1343⟩,⟨(R u45 Z2338 45),(R (R Z5736 u96 96) u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3258 u128 128),Z6500,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4550 u96 96),Z7692,(R u16 Z729 16)⟩,⟨(R u93 Z1495 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2586 49),Z5871,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3528,Z6676,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,Z6960,(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),Z4799,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R (R Z5535 u96 96) u106 106),Z1824,Z1824⟩,⟨Z2844,Z6150,Z2844,Z2844⟩⟩,⟨⟨Z334,Z4016,Z7308,Z334⟩,⟨(R u20 Z1208 20),(R Z5067 u107 107),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2083,(R Z5654 u96 96),Z2083,Z2083⟩,⟨(R u124 Z3030 124),(R Z6399 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z502,Z4362,Z7570,Z502⟩,⟨Z1374,(R Z5179 u107 107),Z1374,Z1374⟩,⟨(R u16 Z2455 16),(R Z5760 u100 100),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3286 u60 60),Z6536,(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4602 u112 112),Z7733,(R u16 Z797 16)⟩,⟨(R u93 Z1531 93),(R Z5301 u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2628,Z5988,Z2628,Z2628⟩,⟨Z3572,Z6736,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z6806,(R u65 Z25 65)⟩,⟨(R Z930 u84 84),(R Z4667 u106 106),Z7833,(R Z930 u84 84)⟩,⟨(R u93 Z1592 93),(R Z5449 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2754,Z6032,Z2754,Z2754⟩⟩,⟨⟨Z244,Z3827,Z7086,Z244⟩,⟨Z1133,Z4834,Z1133,Z1133⟩,⟨Z1936,(R (R Z5565 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2869,Z6210,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z364 16),(R Z4170 u112 112),Z7498,(R u16 Z364 16)⟩,⟨(R Z1250 u84 84),Z5113,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u45 Z2305 45),(R Z5692 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6440,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4470 u96 96),Z7633,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1413,(R Z5224 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2516 113),(R Z5807 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3382,Z6586,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,Z6831,(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4732,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5475 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2780,Z6078,Z2780,Z2780⟩⟩,⟨⟨Z282,Z3874,(R Z7166 u128 128),Z282⟩,⟨Z1158,(R (R (R Z4860 u39 39) u100 100) u103 103),Z1158,Z1158⟩,⟨Z1967,(R (R Z5603 u96 96) u112 112),Z1967,Z1967⟩,⟨(R u49 Z2895 49),Z6260,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z391,(R Z4227 u106 106),Z7518,Z391⟩,⟨Z1311,(R (R Z5138 u96 96) u100 100),Z1311,Z1311⟩,⟨(R u109 Z2325 109),(R Z5721 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u128 128),Z6476,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4526 u96 96) u106 106),(R Z7666 u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z5256,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z5838 u106 106) u107 107) u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R Z6628 u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z6876,(R u1 Z89 1)⟩,⟨(R u20 Z1004 20),Z4770,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1787 u39 39),Z5505,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2828,Z6124,Z2828,Z2828⟩⟩,⟨⟨Z299,Z3958,Z7238,Z299⟩,⟨Z1196,(R Z4885 u106 106),Z1196,Z1196⟩,⟨Z2049,(R (R Z5630 u39 39) u103 103),Z2049,Z2049⟩,⟨(R u124 Z2985 124),Z6365,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z455,(R Z4328 u96 96),Z7543,Z455⟩,⟨Z1353,Z5161,Z1353,Z1353⟩,⟨(R u109 Z2365 109),(R (R Z5741 u96 96) u107 107),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3263,Z6512,Z3263,Z3263⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4558 u39 39) u100 100) u103 103),Z7700,(R Z773 u80 80)⟩,⟨(R u93 Z1499 93),Z5283,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2591 49),Z5958,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3534,Z6684,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,Z6974,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),(R Z4806 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R Z5540 u96 96),Z1831,Z1831⟩,⟨Z2848,(R Z6166 u128 128),Z2848,Z2848⟩⟩,⟨⟨(R Z348 u103 103),(R Z4030 u112 112),Z7312,(R Z348 u103 103)⟩,⟨(R u20 Z1212 20),Z5072,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2157 u44 44),(R (R Z5658 u96 96) u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3043,Z6408,Z3043,Z3043⟩⟩,⟨⟨Z528,(R (R Z4390 u39 39) u103 103),(R Z7577 u128 128),Z528⟩,⟨Z1382,(R Z5186 u112 112),Z1382,Z1382⟩,⟨(R u49 Z2492 49),(R (R (R Z5767 u39 39) u100 100) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3323,Z6548,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4624 u39 39) u103 103) u106 106),(R Z7747 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5306 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u124 Z2665 124),Z5996,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3579,Z6751,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,Z6812,(R u65 Z29 65)⟩,⟨Z934,(R Z4694 u112 112),(R Z7845 u128 128),Z934⟩,⟨(R u16 Z1612 16),(R (R Z5457 u96 96) u106 106),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2763,Z6050,Z2763,Z2763⟩⟩,⟨⟨Z262,Z3843,Z7092,Z262⟩,⟨Z1138,(R (R Z4841 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1943,(R (R Z5572 u107 107) u112 112),Z1943,Z1943⟩,⟨Z2876,Z6222,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z368 16),Z4194,Z7503,(R u16 Z368 16)⟩,⟨Z1254,Z5118,Z1254,Z1254⟩,⟨(R u109 Z2313 109),(R Z5700 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6448 u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4494 u112 112),Z7638,(R u76 Z605 76)⟩,⟨(R u20 Z1424 20),Z5231,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u113 Z2520 113),(R (R (R (R Z5818 u39 39) u103 103) u106 106) u112 112),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3403,(R Z6600 u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,Z6839,(R u65 Z62 65)⟩,⟨(R u20 Z992 20),Z4755,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1723,Z5480,Z1723,Z1723⟩,⟨Z2784,Z6086,Z2784,Z2784⟩⟩,⟨⟨Z286,Z3878,Z7203,Z286⟩,⟨Z1171,(R Z4869 u106 106),Z1171,Z1171⟩,⟨Z1973,(R Z5608 u100 100),Z1973,Z1973⟩,⟨(R u113 Z2933 113),Z6274,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4235 u112 112),Z7523,(R Z400 u80 80)⟩,⟨Z1322,(R (R Z5142 u96 96) u107 107),Z1322,Z1322⟩,⟨(R u45 Z2330 45),(R (R (R (R Z5726 u39 39) u96 96) u103 103) u107 107),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3216,Z6484,Z3216,Z3216⟩⟩,⟨⟨Z714,(R (R Z4534 u96 96) u112 112),(R Z7677 u128 128),Z714⟩,⟨(R u93 Z1487 93),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2556 113),(R (R Z5846 u106 106) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3475,Z6660,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R Z6900 u128 128),(R u1 Z99 1)⟩,⟨(R u20 Z1008 20),(R Z4774 u100 100),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z5523,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R Z2836 u103 103),Z6131,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z321,Z3984,Z7248,Z321⟩,⟨Z1200,(R Z4897 u112 112),Z1200,Z1200⟩,⟨(R Z2055 u39 39),(R (R Z5638 u107 107) u112 112),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2999,Z6372,Z2999,Z2999⟩⟩,⟨⟨Z479,(R (R Z4338 u39 39) u103 103),Z7554,Z479⟩,⟨Z1357,(R (R (R Z5167 u39 39) u103 103) u112 112),Z1357,Z1357⟩,⟨(R u45 Z2385 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3272,Z6520,Z3272,Z3272⟩⟩,⟨⟨(R u16 Z780 16),(R Z4584 u100 100),(R Z7711 u128 128),(R u16 Z780 16)⟩,⟨(R u29 Z1503 29),(R (R (R Z5287 u39 39) u103 103) u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2605 113),Z5966,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3540,Z6704,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R Z6991 u128 128),Z141⟩,⟨Z1107,Z4812,Z1107,Z1107⟩,⟨(R u45 Z1879 45),(R (R Z5544 u100 100) u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2852,Z6182,Z2852,Z2852⟩⟩,⟨⟨(R Z352 u103 103),Z4134,Z7332,(R Z352 u103 103)⟩,⟨Z1216,Z5093,Z1216,Z1216⟩,⟨(R Z2162 u44 44),(R (R (R Z5664 u39 39) u100 100) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3082 124),Z6416,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4403 u112 112),Z7583,(R Z534 u12 12)⟩,⟨Z1388,Z5208,Z1388,Z1388⟩,⟨(R u49 Z2498 49),(R Z5784 u100 100),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3334,Z6556,Z3334,Z3334⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4630 u39 39) u103 103) u112 112),(R Z7765 u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2708 113),Z6008,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3593,Z6756,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z6794,(R u1 Z18 1)⟩,⟨(R u20 Z894 20),(R (R Z4641 u39 39) u103 103),Z7803,(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2731,Z6018,Z2731,Z2731⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3813,(R Z7033 u128 128),(R (R Z190 u84 84) u100 100)⟩,⟨Z1117,(R (R Z4818 u39 39) u103 103),Z1117,Z1117⟩,⟨(R Z1920 u103 103),(R Z5554 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2858,Z6194,Z2858,Z2858⟩⟩,⟨⟨Z357,Z4156,Z7489,Z357⟩,⟨Z1221,Z5101,Z1221,Z1221⟩,⟨(R u45 Z2297 45),(R (R (R Z5680 u39 39) u103 103) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3093 124),Z6429,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4428 u96 96),Z7618,(R u76 Z544 76)⟩,⟨Z1406,(R Z5215 u106 106),Z1406,Z1406⟩,⟨(R u113 Z2509 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,(R Z6568 u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z6819,Z35⟩,⟨Z979,(R Z4706 u112 112),Z979,Z979⟩,⟨(R u16 Z1626 16),(R Z5463 u96 96),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2772,Z6060,Z2772,Z2772⟩⟩,⟨⟨Z269,Z3855,Z7110,Z269⟩,⟨Z1144,(R (R (R Z4851 u39 39) u96 96) u103 103),Z1144,Z1144⟩,⟨Z1950,Z5589,Z1950,Z1950⟩,⟨(R Z2887 u128 128),Z6242,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4211 u96 96),Z7510,(R u16 Z373 16)⟩,⟨(R u93 Z1287 93),(R Z5127 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5712 u96 96) u100 100) u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3180,Z6458,Z3180,Z3180⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4516 u96 96) u100 100),Z7646,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5240 u106 106),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u49 Z2525 49),(R (R (R Z5827 u39 39) u103 103) u107 107),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,Z6614,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,Z6850,(R u65 Z67 65)⟩,⟨(R u20 Z997 20),(R (R Z4760 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1736,(R (R Z5487 u39 39) u103 103),Z1736,Z1736⟩,⟨Z2809,Z6096,Z2809,Z2809⟩⟩,⟨⟨Z291,Z3883,Z7209,Z291⟩,⟨Z1180,(R (R (R Z4876 u39 39) u103 103) u106 106),Z1180,Z1180⟩,⟨Z2041,(R Z5616 u100 100),Z2041,Z2041⟩,⟨Z2965,Z6350,Z2965,Z2965⟩⟩,⟨⟨(R Z405 u80 80),Z4248,Z7531,(R Z405 u80 80)⟩,⟨Z1330,(R Z5148 u100 100),Z1330,Z1330⟩,⟨(R u45 Z2335 45),(R (R (R Z5732 u96 96) u106 106) u107 107),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3234,Z6494,Z3234,Z3234⟩⟩,⟨⟨(R Z721 u80 80),(R Z4546 u96 96),Z7688,(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5266 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2577 49),(R Z5864 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3510,(R Z6670 u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,Z6950,(R u65 Z115 65)⟩,⟨Z1042,Z4780,Z1042,Z1042⟩,⟨Z1819,Z5531,Z1819,Z1819⟩,⟨Z2841,Z6140,Z2841,Z2841⟩⟩,⟨⟨Z329,(R Z4008 u96 96),(R Z7289 u128 128),Z329⟩,⟨Z1205,(R Z5062 u96 96),Z1205,Z1205⟩,⟨(R (R Z2079 u100 100) u103 103),Z5648,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R Z3023 u60 60),Z6386,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4351 u112 112),(R Z7563 u128 128),(R u76 Z496 76)⟩,⟨Z1368,(R Z5174 u106 106),Z1368,Z1368⟩,⟨(R u109 Z2424 109),(R (R Z5756 u100 100) u112 112),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3280,(R Z6532 u128 128),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4592 u39 39) u103 103),(R Z7726 u128 128),(R u16 Z791 16)⟩,⟨(R u29 Z1508 29),(R Z5296 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2616 113),Z5982,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3568,Z6723,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z6801,(R u65 Z22 65)⟩,⟨Z927,(R (R Z4648 u39 39) u103 103),Z7810,Z927⟩,⟨(R u29 Z1569 29),Z5441,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2749,(R Z6026 u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7083,(R u65 Z227 65)⟩,⟨Z1121,Z4825,Z1121,Z1121⟩,⟨Z1928,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1928,Z1928⟩,⟨Z2864,Z6202,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z361 16),(R Z4162 u106 106),Z7493,(R u16 Z361 16)⟩,⟨Z1243,(R Z5108 u106 106),Z1243,Z1243⟩,⟨(R u45 Z2301 45),(R (R Z5685 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,Z6434,Z3105,Z3105⟩⟩,⟨⟨(R Z564 u107 107),(R Z4451 u112 112),Z7625,(R Z564 u107 107)⟩,⟨Z1410,Z5220,Z1410,Z1410⟩,⟨(R u113 Z2513 113),(R Z5800 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,Z6580,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3674,(R Z6828 u128 128),(R u1 Z39 1)⟩,⟨(R Z983 u84 84),Z4720,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5472 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2776,Z6068,Z2776,Z2776⟩⟩,⟨⟨Z276,Z3866,(R Z7127 u128 128),Z276⟩,⟨Z1148,(R Z4857 u96 96),Z1148,Z1148⟩,⟨Z1962,(R Z5599 u96 96),Z1962,Z1962⟩,⟨(R Z2891 u128 128),Z6250,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z385,(R (R Z4222 u39 39) u103 103),Z7514,Z385⟩,⟨Z1307,(R Z5133 u112 112),Z1307,Z1307⟩,⟨(R u109 Z2322 109),(R (R Z5718 u96 96) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3201,Z6470,Z3201,Z3201⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4522 u39 39) u96 96) u103 103),Z7661,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5247 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2549 113),(R (R Z5833 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,Z6622,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z6869,(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),Z4766,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5501 u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2818,Z6118,Z2818,Z2818⟩⟩,⟨⟨Z296,Z3888,Z7222,Z296⟩,⟨Z1190,(R (R Z4881 u39 39) u103 103),Z1190,Z1190⟩,⟨Z2046,(R (R (R Z5626 u39 39) u103 103) u107 107),Z2046,Z2046⟩,⟨(R u124 Z2976 124),Z6357,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4325 u96 96),Z7540,(R u65 Z440 65)⟩,⟨Z1344,(R (R Z5157 u39 39) u103 103),Z1344,Z1344⟩,⟨(R u45 Z2339 45),(R (R Z5737 u96 96) u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3259 u128 128),Z6502,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z750,(R Z4551 u96 96),Z7695,Z750⟩,⟨(R u93 Z1496 93),(R Z5278 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2587 49),Z5922,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3530,Z6678,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,Z6963,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R Z4802 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,(R (R Z5536 u96 96) u107 107),Z1825,Z1825⟩,⟨Z2845,Z6152,Z2845,Z2845⟩⟩,⟨⟨Z340,(R (R Z4018 u39 39) u103 103),Z7309,Z340⟩,⟨Z1209,(R Z5068 u112 112),Z1209,Z1209⟩,⟨(R u45 Z2084 45),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3032 124),Z6402,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4366,Z7572,(R Z510 u106 106)⟩,⟨Z1375,(R Z5182 u107 107),Z1375,Z1375⟩,⟨(R Z2456 u44 44),(R (R (R (R Z5763 u39 39) u100 100) u103 103) u112 112),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3318,Z6538,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R Z4603 u112 112),Z7735,(R u16 (R Z798 u12 12) 16)⟩,⟨(R u93 Z1532 93),(R Z5302 u107 107),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u20 Z2647 20),Z5990,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3574,Z6737,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,Z6807,(R u65 Z26 65)⟩,⟨(R Z931 u84 84),(R Z4668 u106 106),Z7835,(R Z931 u84 84)⟩,⟨(R u93 Z1593 93),Z5453,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2756,Z6034,Z2756,Z2756⟩⟩,⟨⟨Z247,Z3829,Z7087,Z247⟩,⟨Z1134,Z4837,Z1134,Z1134⟩,⟨Z1937,(R (R Z5566 u106 106) u107 107),Z1937,Z1937⟩,⟨Z2870,Z6212,Z2870,Z2870⟩⟩,⟨⟨Z365,(R Z4172 u112 112),(R Z7500 u128 128),Z365⟩,⟨(R Z1251 u96 96),Z5114,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R u45 Z2306 45),(R (R Z5693 u107 107) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6442,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4483 u39 39) u103 103),Z7634,(R u76 Z599 76)⟩,⟨Z1414,Z5226,Z1414,Z1414⟩,⟨(R u113 Z2517 113),(R Z5809 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,Z6588,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,Z6833,(R u1 Z44 1)⟩,⟨Z988,Z4751,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5476 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,Z6080,Z2781,Z2781⟩⟩,⟨⟨Z283,Z3875,(R Z7169 u128 128),Z283⟩,⟨Z1167,(R Z4864 u100 100),Z1167,Z1167⟩,⟨Z1969,(R Z5604 u96 96),Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z6264,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z392,(R Z4228 u106 106),Z7520,Z392⟩,⟨Z1315,(R Z5139 u96 96),Z1315,Z1315⟩,⟨(R u109 Z2326 109),(R Z5723 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3208 u128 128),Z6478,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z671,(R (R Z4527 u96 96) u106 106),Z7673,Z671⟩,⟨(R u93 Z1484 93),Z5257,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2553 113),(R (R Z5841 u106 106) u107 107),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,Z6654,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R Z6877 u128 128),(R u1 Z90 1)⟩,⟨(R u20 Z1005 20),Z4771,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1788 u39 39),(R (R Z5513 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2831,Z6126,Z2831,Z2831⟩⟩,⟨⟨Z300,Z3978,Z7239,Z300⟩,⟨Z1197,(R Z4887 u106 106),Z1197,Z1197⟩,⟨Z2050,(R (R Z5631 u39 39) u103 103),Z2050,Z2050⟩,⟨(R u124 Z2987 124),Z6366,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z459,Z4333,Z7544,Z459⟩,⟨Z1354,Z5164,Z1354,Z1354⟩,⟨(R (R Z2381 u106 106) u112 112),(R (R Z5742 u96 96) u107 107),(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,⟨Z3266,Z6514,Z3266,Z3266⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4560 u39 39) u100 100) u103 103),(R Z7704 u128 128),(R Z774 u80 80)⟩,⟨Z1500,Z5284,Z1500,Z1500⟩,⟨(R u113 Z2602 113),Z5960,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3536,(R Z6685 u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R Z6981 u128 128),(R u65 Z129 65)⟩,⟨Z1091,(R Z4808 u112 112),Z1091,Z1091⟩,⟨Z1834,(R Z5541 u96 96),Z1834,Z1834⟩,⟨Z2849,(R Z6168 u128 128),Z2849,Z2849⟩⟩,⟨⟨(R Z349 u103 103),Z4122,Z7314,(R Z349 u103 103)⟩,⟨(R u20 Z1213 20),Z5088,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2158 u44 44),(R Z5659 u96 96),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3051 u107 107),Z6410,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z531,(R (R Z4392 u39 39) u103 103),Z7578,Z531⟩,⟨Z1383,Z5188,Z1383,Z1383⟩,⟨(R u49 Z2493 49),(R (R Z5775 u100 100) u107 107),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3325,Z6550,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4625 u39 39) u103 103) u107 107),(R Z7758 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z5308,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2677 u84 84) u100 100),Z5998,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3582,Z6753,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3642,Z6813,(R u65 Z30 65)⟩,⟨Z936,(R Z4696 u112 112),Z7846,Z936⟩,⟨(R u16 Z1616 16),(R (R Z5458 u96 96) u107 107),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2764,Z6052,Z2764,Z2764⟩⟩,⟨⟨Z263,Z3847,(R Z7094 u128 128),Z263⟩,⟨Z1139,(R Z4844 u112 112),Z1139,Z1139⟩,⟨Z1946,(R Z5577 u112 112),Z1946,Z1946⟩,⟨Z2878,Z6228,Z2878,Z2878⟩⟩,⟨⟨Z369,Z4195,Z7504,Z369⟩,⟨(R u29 Z1255 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2314 109),(R Z5701 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z6450,Z3158,Z3158⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4495 u112 112),Z7640,(R u108 (R u76 Z606 76) 108)⟩,⟨(R (R Z1436 u12 12) u60 60),(R Z5236 u96 96),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u113 Z2521 113),(R (R (R Z5821 u39 39) u103 103) u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,Z6606,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,Z6840,(R u65 Z63 65)⟩,⟨(R u20 Z993 20),Z4756,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1729,(R (R (R Z5481 u39 39) u103 103) u106 106),Z1729,Z1729⟩,⟨Z2785,Z6088,Z2785,Z2785⟩⟩,⟨⟨Z287,Z3879,Z7204,Z287⟩,⟨Z1172,(R Z4871 u112 112),Z1172,Z1172⟩,⟨Z1974,(R (R (R Z5609 u39 39) u100 100) u103 103),Z1974,Z1974⟩,⟨(R u113 Z2934 113),Z6276,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4236 u112 112),Z7525,(R Z401 u80 80)⟩,⟨Z1323,(R (R Z5143 u96 96) u112 112),Z1323,Z1323⟩,⟨(R u45 Z2331 45),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3228,Z6486,Z3228,Z3228⟩⟩,⟨⟨Z715,(R (R Z4535 u96 96) u112 112),Z7678,Z715⟩,⟨(R u93 Z1488 93),(R (R Z5261 u96 96) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2557 113),(R Z5852 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,Z6662,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z6918,(R u1 Z100 1)⟩,⟨(R u20 Z1009 20),Z4775,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5524 u39 39) u103 103),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2837 u103 103),Z6132,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z322 u39 39),Z3990,Z7249,(R Z322 u39 39)⟩,⟨Z1201,Z4899,Z1201,Z1201⟩,⟨Z2056,(R Z5639 u107 107),Z2056,Z2056⟩,⟨Z3011,Z6378,Z3011,Z3011⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4339 u39 39) u103 103),Z7555,(R Z480 u12 12)⟩,⟨Z1358,(R (R Z5168 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u45 Z2386 45),(R Z5748 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3273,Z6524,Z3273,Z3273⟩⟩,⟨⟨(R u16 Z781 16),(R Z4588 u100 100),Z7718,(R u16 Z781 16)⟩,⟨(R u29 Z1504 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2612 113),Z5968,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3542,(R Z6708 u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3795,Z6995,(R u20 Z160 20)⟩,⟨Z1108,Z4814,Z1108,Z1108⟩,⟨(R u45 Z1880 45),(R Z5547 u100 100),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2853,Z6184,Z2853,Z2853⟩⟩,⟨⟨Z353,Z4138,Z7337,Z353⟩,⟨Z1217,(R (R Z5094 u39 39) u103 103),Z1217,Z1217⟩,⟨Z2209,(R Z5671 u100 100),Z2209,Z2209⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6418,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4414,(R Z7587 u128 128),(R Z536 u12 12)⟩,⟨Z1391,Z5210,Z1391,Z1391⟩,⟨(R u49 Z2505 49),(R Z5785 u100 100),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,Z6558,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4631 u39 39) u103 103) u112 112),Z7770,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5426 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2713 113),Z6010,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3594,Z6758,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35959 ok35959)
