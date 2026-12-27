import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s32357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 10330573028832560988180) (lf 1335422) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1007679) (lf 963857188119035934) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 11812519974) (lf 680011) (lf 680011))) (node (node (lf 13745036271623) (lf 3195235) (lf 13745036271623) (lf 13745036271623)) (node (lf 15369347237) (lf 7822239221555506102288) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 116559910174766) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 936849889374634040) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 878300893584719896) (lf 1171471) (lf 1171471)) (node (lf 11068532865973856010252) (lf 7379517368183718068248) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5167996939) (lf 954875279644983372) (lf 5167996939) (lf 5167996939)) (lf 7315726417)) (node (node (lf 86321931657349) (lf 963877534184423468) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 7527172387765978988572) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 108861046964236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007277))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 237595) (lf 7379382255796850196496) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 810742497369554988) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 15839133804) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499205) (lf 3309941) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282290311) (lf 954842294296150032) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 7822320306140008218676) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 7969930296323065118788) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206245908618) (lf 774704902311346204) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1433647) (lf 10201333784) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 10403037198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007283)) (node (node (lf 1237015) (lf 819754092724666420) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 963856088607408156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 101164599672846) (lf 48934106587159) (lf 48934106587159)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 990895282651873428) (lf 6346391609265000529936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 918828890439909420) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 127556503011396) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 11879620745) (lf 6715326495137909162008) (lf 11879620745) (lf 11879620745)) (node (lf 57730333810761) (lf 109963377180726) (lf 57730333810761) (lf 57730333810761)) (lf 15638241481)) (node (node (lf 114910844559497) (lf 89620667678748) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015105872015) (lf 6420241642551826022428) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 14496522328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826975260759)) (node (node (lf 87421443301511) (lf 13087719478) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015642742935) (lf 95668115193886) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 118757188632596) (lf 135804653068487) (lf 135804653068487)) (lf 3457297))) (node (node (node (lf 2617368583) (lf 3211609) (lf 2617368583) (lf 2617368583)) (node (lf 352291) (lf 774698307187736592) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 810743598894448686) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 135253889826896) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 10939924496) (lf 112710479093899) (lf 112710479093899)) (node (lf 90068884478223274941366282) (lf 774702707247513624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 100064014630966) (lf 114912455598217) (lf 114912455598217)) (lf 15906676941)) (node (node (lf 29139004465171) (lf 13087522846) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 7895990175650529263644) (lf 12282405043) (lf 12282405043)) (node (lf 14027391120) (lf 108860778528776) (lf 14027391120) (lf 14027391120)) (lf 2023657)) (node (node (lf 7896026202252887867526) (lf 13690830915) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 819742002056183838) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 792724803948953622) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3408159)))) (node (node (node (node (lf 548883) (lf 3359023) (lf 548883) (lf 548883)) (node (lf 101715094462613) (lf 116554675683395) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 7527055302971760164908) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 114360350015526) (lf 1810635) (lf 1810635))) (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 109960827043856) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 7896161322331974303790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 936857585956028486) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 10939990040) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390243469) (lf 7896026202248525037592) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 117661971955796) (lf 15772246155) (lf 15772246155)) (lf 111830139851395719213236274)) (node (node (lf 117108257235077) (lf 819750800632234030) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 112160655638556) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237829) (lf 130851279847436) (lf 121510599237829) (lf 121510599237829)) (lf 134156258083004))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269907) (lf 684626316653428752) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 100067101294636) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 107764488110136) (lf 14832803997) (lf 14832803997))) (node (node (lf 10268844169) (lf 3277175) (lf 10268844169) (lf 10268844169)) (node (lf 127005875364007) (lf 6641530511643681980440) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 7896125296833490157620) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 8707836094666878156880) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 819740897712562204) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142112669538808283150) (lf 963853891597418520) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871693) (lf 11141341222) (lf 130305886871693) (lf 130305886871693)) (lf 16443662517)) (node (node (lf 47832447000599) (lf 12080930868) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 6641602572536254922782) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 118756785979406) (lf 65426781003799) (lf 65426781003799)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 1288046537603203086) (lf 7526983229984559317008) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12819226783) (lf 11543756844) (lf 12819226783) (lf 12819226783)) (node (lf 942147) (lf 114362497499206) (lf 942147) (lf 942147))) (node (node (lf 24740957888523) (lf 734173610343907344) (lf 24740957888523) (lf 24740957888523)) (node (lf 15637881009) (lf 7822131139562495524888) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614661) (lf 7896125297933001785398) (lf 114912455614661) (lf 114912455614661)) (lf 15906726091)) (node (node (lf 936845489248256136) (lf 878296495940796446) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781442908838841073806) (lf 7527046286976412385308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223437) (lf 16510050422) (lf 6510223437) (lf 6510223437)) (lf 69826975031351)) (node (node (lf 118207768879239) (lf 100062001127478) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 783713205037154334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 135249863294996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391))) (node (node (node (lf 4765048839) (lf 3440987) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 7379481334988652527632) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 7896026214343152943150) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 135254426697816) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293082253) (lf 963877532305375248) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452171) (lf 7822203197156533583896) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 117661166649416) (lf 128107668971721) (lf 128107668971721)) (lf 1957999)) (node (node (lf 46732801155093) (lf 89620801896478) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953267) (lf 7527082315773431414812) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 135249057988616) (lf 16309199059) (lf 16309199059)) (lf 2007273)) (node (node (lf 13745439023113) (lf 112156629106755) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 112160789856286) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1044931880640380950) (lf 14564384969) (lf 14564384969)) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 119307280490633) (lf 116561319805012) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 783720899605282860) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 130853024677926) (lf 1728715) (lf 1728715))) (node (node (lf 9740205143287027277828) (lf 3285391) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1368103) (lf 112159850332176) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 963865986225324078) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1071971072335528016) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 954852741401444376) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812884133) (lf 7822320290746845429784) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 14362329174) (lf 59928820162629) (lf 59928820162629)) (lf 2007157)) (node (node (lf 117110136348821) (lf 13087653934) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 918820094346887196) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 7969876222341210996748) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544902529086))) (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 6641530507245635469328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516151) (lf 819749698637578284) (lf 516151) (lf 516151)) (node (lf 14967038111) (lf 127555697705016) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637733541) (lf 85772107743256) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 117659824472116) (lf 57730333745223) (lf 57730333745223)) (lf 16040911015)) (node (node (lf 1225023080250851340) (lf 918820090991370268) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131403519221931) (lf 6715326497336932417564) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323533) (lf 12348489755) (lf 130306155323533) (lf 130306155323533)) (lf 2007221)) (node (node (lf 47830836371463) (lf 954870335466537012) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424767508503) (lf 7822194193255813709854) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419557713788950) (lf 134149948997646) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 122606218043535) (lf 711647914417700880) (lf 122606218043535) (lf 122606218043535)) (node (lf 175926021685304) (lf 963864884700430380) (lf 175926021685304) (lf 175926021685304)) (node (lf 1925349) (lf 130855172161606) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 783715955024183312) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044936280432230564) (lf 6641602569237720039448) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 119311039013063) (lf 117659958689846) (lf 119311039013063) (lf 119311039013063)) (lf 1941613)) (node (node (lf 10134659219) (lf 810734798842003486) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 774704904257503260) (lf 11879702701) (lf 11879702701)) (node (lf 53331750363153) (lf 792710509358055432) (lf 53331750363153) (lf 53331750363153)) (lf 16577880247)) (node (node (lf 118209782145171) (lf 107214598553654) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 7896017198347805163550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 101165136543766) (lf 53332287348821) (lf 53332287348821)) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 55528894341157) (lf 783705508455759888) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021381) (lf 7822320302841473335342) (lf 55531042021381) (lf 55531042021381)) (node (lf 7047258149) (lf 134156391448686) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 79173293465616) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 6715425574329711493144) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 954873080621727816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040935654)) (node (node (lf 46732801122309) (lf 810742494416699427) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339638579237) (lf 810733701276532764) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 8560226073697495678984) (lf 16309182611) (lf 16309182611)) (lf 16443449529)) (node (node (lf 48929945346057) (lf 14227767363) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515673) (lf 918821193858514974) (lf 1515673) (lf 1515673)) (node (lf 119311307448473) (lf 91270471270436) (lf 119311307448473) (lf 119311307448473)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (node (lf 972878684850667668) (lf 6346364587667236257808) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499757) (lf 7527082324569524437036) (lf 499757) (lf 499757)) (node (lf 6510321749) (lf 13288996934) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268778631) (lf 3539315) (lf 10268778631) (lf 10268778631)) (node (lf 10847144912192639614982) (lf 116557896908816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 963880284776317062) (lf 7822239241346715402292) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1071975470382039128) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 107212585041944) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 7896125281440327368728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 116556689047636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1675403390463148084)) (node (node (lf 7822230220957885309074) (lf 95668451147822) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 10470015004) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 82472901722126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 103914386137229) (lf 85771570872336) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 112161729380396) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 135252279214136) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 5033287691) (lf 3408255) (lf 5033287691) (lf 5033287691)) (node (lf 12416508041) (lf 702645113209454616) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 954862085505450036) (lf 44535120437257) (lf 44535120437257)) (lf 1908841)) (node (node (lf 97316511015049) (lf 13087506460) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458762415) (lf 7822131141761518780444) (lf 131404458762415) (lf 131404458762415)) (node (lf 8117504253868195217548) (lf 13154345028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443547829)) (node (node (lf 84023517546408279781031942) (lf 918834384642531382) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93694038668630720082395158) (lf 6641611579735509680158) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441649815) (lf 91269397528596) (lf 119311441649815) (lf 119311441649815)) (lf 3211535))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1543577607) (lf 1543577607)) (node (lf 999903581552459918) (lf 7379472327789397770256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 98967723868206) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 127557308317776) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 878301992559493136) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936280432214152) (lf 94568200896536) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 119310502125705) (lf 954863183003811894) (lf 119310502125705) (lf 119310502125705)) (lf 7315497005)) (node (node (lf 14161207443) (lf 918823944785068062) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 7379481341585722294300) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027423944) (lf 90169080578056) (lf 14027423944) (lf 14027423944)) (lf 1112522164304265398)) (node (node (lf 118209782145159) (lf 963880277192015939) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655833) (lf 100066161770526) (lf 3825655833) (lf 3825655833)) (node (lf 48934106505241) (lf 127553416003606) (lf 48934106505241) (lf 48934106505241)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 7822230214356251344912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747322053) (lf 7822338317239982850094) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 8560262117887677497380) (lf 7852564517) (lf 7852564517))) (node (node (lf 7526974222789667537028) (lf 774708756306296856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316684945203691532) (lf 7822230218754297856024) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262142083443769480) (lf 13690994764) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040902830)) (node (node (lf 117108257235091) (lf 878301994438541356) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 7822239228152575868956) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 90169349013516) (lf 48933972254741) (lf 48933972254741)) (lf 15638143161)) (node (node (lf 48932092846101) (lf 786467) (lf 48932092846101) (lf 48932092846101)) (node (lf 499739) (lf 10604232734) (lf 499739) (lf 499739)) (node (lf 761939) (lf 114360215797796) (lf 761939) (lf 761939)) (lf 3227943))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 548869) (lf 548869)) (node (lf 10330573028832560988168) (lf 1032259) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94905178124558540946620442) (lf 963857190132301854) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12765696388744587329562) (lf 101166210285606) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 40133315338247) (lf 3309923) (lf 40133315338247) (lf 40133315338247)) (node (lf 12148056197) (lf 819734303461523472) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167502018) (lf 117659421818926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 972878686393663544) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204107) (lf 819738698689306648) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318390292621) (lf 7527091320773662916632) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175328511995280900106) (lf 963882476886474828) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 202317522370640)) (node (node (lf 99516339658901) (lf 94568939765804) (lf 99516339658901) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 109961632350236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 114358605185036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1941725))) (node (node (node (lf 1597579) (lf 3473723) (lf 1597579) (lf 1597579)) (node (lf 253979) (lf 7526956208386795044880) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 810742499382820908) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 15973351534) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778629) (lf 3342709) (lf 10268778629) (lf 10268778629)) (node (lf 15503646887) (lf 5829873772398985314328) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 900818889976905780) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 8560226106682844512324) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206245908614) (lf 783712100156727324) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026049810471) (lf 10201579544) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 9530466318) (lf 114912724082885) (lf 114912724082885)) (lf 16443662549)) (node (node (lf 17044108140563) (lf 878301994975412276) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 963856090620674076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 107761669537806) (lf 65426915254343) (lf 65426915254343)) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 990895282651873420) (lf 6420178585559972954128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 116559775957036) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 130855037943876) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 878285499884830736) (lf 13624270987) (lf 13624270987)) (node (lf 15637815461) (lf 7379409281792660979736) (lf 15637815461) (lf 15637815461)) (node (lf 48933703852041) (lf 900819987475267638) (lf 48933703852041) (lf 48933703852041)) (lf 1908965)) (node (node (lf 792713258540826760) (lf 85770363232284) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403384938639) (lf 6641602571436743295004) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 15838699628) (lf 1712209) (lf 1712209)) (lf 69826975260727)) (node (node (lf 100615985504407) (lf 954863182198366262) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 7822203200455068467230) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 127553281785876) (lf 135804116066455) (lf 135804116066455)) (lf 3522833))) (node (node (node (lf 4764852231) (lf 3293529) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 774698309201002512) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 7527091332868290822190) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 127557845188696) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720901) (lf 9664225296) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745468587) (lf 7379481339386699038744) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 112163608428616) (lf 128107668906181) (lf 128107668906181)) (lf 15906676909)) (node (node (lf 46731190509587) (lf 954849988058832926) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 783712103512260636) (lf 12148170899) (lf 12148170899)) (node (lf 114912656949392) (lf 114358336749576) (lf 114912656949392) (lf 114912656949392)) (lf 2023641)) (node (node (lf 7896026205551489900678) (lf 13691805772) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 109961766567966) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764553) (lf 828759098526203926) (lf 119311441764553) (lf 119311441764553)) (lf 3440927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119307280507029) (lf 116556688949283) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564851) (lf 95669054717996) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 118758396592166) (lf 1810587) (lf 1810587))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 7822320286348798918672) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 954858784957300782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 972891880533196880) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448974183116652550) (lf 10201096216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304007577765) (lf 819738701508034584) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053954476615417994) (lf 14227865684) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662515)) (node (node (lf 117110136316053) (lf 918829986595848227) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7822338307344378200092) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 134149814779916) (lf 134704738771141) (lf 134704738771141)) (lf 1720444884832141422))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 1269899) (lf 5829873768000938803216) (lf 1269899) (lf 1269899)) (node (lf 1548461) (lf 7822239236948668891180) (lf 1548461) (lf 1548461)) (node (lf 1810637) (lf 108863999754296) (lf 1810637) (lf 1810637))) (node (node (lf 110511187435657) (lf 3342711) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 6715317487938654404632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 918833286473154612) (lf 48933703852103) (lf 48933703852103)) (lf 15638257831)) (node (node (lf 44531361898509) (lf 819744752848519196) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328850567594852366) (lf 83571340214296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510062301381) (lf 1441819) (lf 121510062301381) (lf 121510062301381)) (lf 134706483601589)) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638441930791) (lf 6715389548831227346974) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426780905495) (lf 127552879132686) (lf 65426780905495) (lf 65426780905495)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 1288063580369010710) (lf 86871082516496) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105015575691422) (lf 7896161321232462676012) (lf 105015575691422) (lf 105015575691422)) (node (lf 942115) (lf 118760544075846) (lf 942115) (lf 942115))) (node (node (lf 24740152582149) (lf 711647910458277904) (lf 24740152582149) (lf 24740152582149)) (node (lf 15637815433) (lf 7895918115857467949080) (lf 15637815433) (lf 15637815433)) (node (lf 119310502125765) (lf 918834385984782390) (lf 119310502125765) (lf 119310502125765)) (lf 15906726059)) (node (node (lf 936845489248239752) (lf 783715955963707422) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8781505959783715651726) (lf 94568469331996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 16509788278) (lf 53331750395921) (lf 53331750395921)) (lf 65427854778423)) (node (node (lf 118209782161559) (lf 107214598307894) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 6715425577628246376478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 8560027921910960783380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 7527055287578597376016) (lf 1466531) (lf 1466531)) (node (lf 55531042086981) (lf 819750796135940142) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 130857453863016) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479126669) (lf 89619862126608) (lf 112710479126669) (lf 112710479126669)) (node (lf 15772016811) (lf 7895990173451506008088) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 13422559304) (lf 119311039013001) (lf 119311039013001)) (lf 8523735147)) (node (node (lf 29139004465157) (lf 107212987940894) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308920467) (lf 98966515908636) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 936845488643768328) (lf 14295916691) (lf 14295916691)) (lf 2007257)) (node (node (lf 31337759301653) (lf 112161125810252) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 7822338308443889827870) (lf 12416622745) (lf 12416622745)) (node (lf 119311441666201) (lf 1098975076168925206) (lf 119311441666201) (lf 119311441666201)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 119309428007061) (lf 10939777120) (lf 119309428007061) (lf 119309428007061)) (node (lf 855787295240175770) (lf 783720901618548780) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728667) (lf 135251071254566) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432583) (lf 3375473) (lf 84122371432583) (lf 84122371432583)) (node (lf 10846928735012479320070) (lf 7822338300747308433424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118210990497927) (lf 95665968119854) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1098992670099800144) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387271) (lf 954870333587488792) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739076749) (lf 900803496814116888) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1032288) (lf 44535388872717) (lf 44535388872717)) (lf 64328208916533)) (node (node (lf 117110136283269) (lf 954858789453594670) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 116558702215196) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 7969930265536739541004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 10478164998020038606868) (lf 6715317483540607893520) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516143) (lf 7527172396562072010796) (lf 516143) (lf 516143)) (node (lf 14967029918) (lf 129754720993336) (lf 14967029918) (lf 14967029918))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 7822122132363240767512) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 12080382004) (lf 48933166964745) (lf 48933166964745)) (lf 16577781959)) (node (node (lf 1225023080250834952) (lf 918841536836894748) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 105015240155303) (lf 7379409283991684235292) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 12349300792) (lf 130306960629957) (lf 130306960629957)) (lf 16443547829)) (node (node (lf 47832447049751) (lf 98966986276916) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 7895981169550786134046) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713690646) (lf 135249460641806) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 855771350710796430) (lf 6420241635954756255760) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 21475344444) (lf 963864886713696300) (lf 21475344444) (lf 21475344444)) (node (lf 1990885) (lf 134153707094086) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888517) (lf 878297594512916496) (lf 24740957888517) (lf 24740957888517)) (node (lf 1044931881714614408) (lf 6715389545532692463640) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035271) (lf 12214599734) (lf 128107132035271) (lf 128107132035271)) (lf 59930564993069)) (node (node (lf 12013707411) (lf 878301993499017246) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526737) (lf 774704906270769180) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436416017) (lf 78074452492296) (lf 5436416017) (lf 5436416017)) (lf 16577781975)) (node (node (lf 100615985488007) (lf 13422362659) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 810734800788160542) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 108861718052886) (lf 48934106603545) (lf 48934106603545)) (lf 3375389))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 55528357404677) (lf 6715425569931664982032) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681079912863791333380) (lf 7896107279136445759534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 135255903092846) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 107212048416784) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403964965) (lf 7379508360984463310872) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 963880279876485192) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 131407344877742)) (node (node (lf 83418980840614172431630340) (lf 810742501865848876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 810733703289798684) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 78074720927756) (lf 1744981) (lf 1744981)) (lf 1908953)) (node (node (lf 48932092846103) (lf 14228676692) (lf 48932092846103) (lf 48932092846103)) (node (lf 516157) (lf 116558836432926) (lf 516157) (lf 516157)) (node (lf 14564368537) (lf 11812503588) (lf 14564368537) (lf 14564368537)) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 7969822186296669536392) (lf 6420151563962208682000) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499741) (lf 98967589650476) (lf 499741) (lf 499741)) (node (lf 6510321741) (lf 13960085584) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370119) (lf 3178869) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282355879) (lf 117657408552976) (lf 12282355879) (lf 12282355879)) (node (lf 1035937878814244998) (lf 819754094670823476) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 1098997068146311256) (lf 7986864231) (lf 7986864231))) (node (node (lf 6420178585566483398790) (lf 107212585287704) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486540) (lf 918817895323631640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 117656200675414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13724904574675183108148)) (node (node (lf 7822230218758660702340) (lf 95668451393582) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 7896161312436369653788) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 90169483231246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 121506572181645) (lf 7822122127965194256400) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 7822338316140471222316) (lf 4228309023) (lf 4228309023)) (node (lf 193520556802136) (lf 108864805060676) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 15637880999) (lf 6346391613663047041048) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745221) (lf 963869282746941492) (lf 57730333745221) (lf 57730333745221)) (lf 1621353597059760200)) (node (node (lf 114910844559503) (lf 954852741669879836) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403519221903) (lf 7895918118056491204636) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 13288128539) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443416757)) (node (node (lf 87421443301523) (lf 918841538581725238) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 6715398556030482104350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 11812372500) (lf 135804250415255) (lf 135804250415255)) (lf 3244303))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 7527046280379342618640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 7822230230848925761582) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 129756331606096) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 900827137522073616) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 954863185017077814) (lf 128106595147913) (lf 128106595147913)) (lf 15906726093)) (node (node (lf 14161436819) (lf 918821190502998046) (lf 14161436819) (lf 14161436819)) (node (lf 1466419) (lf 7527055294175667142684) (lf 1466419) (lf 1466419)) (node (lf 114912656949392) (lf 11812274184) (lf 114912656949392) (lf 114912656949392)) (lf 2023669)) (node (node (lf 6715326495144419672198) (lf 963880284506996808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 7822239229252087496734) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332425) (lf 130851950936086) (lf 53332287332425) (lf 53332287332425)) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 810727106220032016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 7896125293534955274286) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 828759099599945766) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046280383705464964) (lf 878296495538143256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532865973856059428) (lf 7896017195049270280216) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443753096) (lf 13691240524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976937)) (node (node (lf 99516339626131) (lf 11544059948) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 7896026204447548293148) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 91268860657676) (lf 64327403610133) (lf 64327403610133)) (lf 1108019664322756792)) (node (node (lf 48932092846089) (lf 1335392) (lf 48932092846089) (lf 48932092846089)) (node (lf 1007677) (lf 7896161313535881281566) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 118758262374436) (lf 761931) (lf 761931)) (lf 3260711))))) (node (node (node (node (node (lf 286727) (lf 3457325) (lf 286727) (lf 286727)) (node (lf 10330573028832560971784) (lf 1597566) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564861) (lf 86869875097630) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 107763280150566) (lf 1827037) (lf 1827037))) (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369412773) (lf 819734305474789392) (lf 15369412773) (lf 15369412773)) (node (lf 7822338331541218279556) (lf 11677728814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 1107986675215024184) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204103) (lf 819744752580083736) (lf 17043571204103) (lf 17043571204103)) (node (lf 130303739125925) (lf 100065759117336) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 963882478899740748) (lf 15772262603) (lf 15772262603)) (lf 202317388120144)) (node (node (lf 117108525703317) (lf 107213927465004) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 7822320292945868685340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 118756651761676) (lf 119311307530437) (lf 119311307530437)) (lf 1941693))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 1286299) (lf 83572547584016) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 7379517379178834346028) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 16376004724) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370117) (lf 3162487) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503515783) (lf 6346382606463792283672) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964805) (lf 112162266251316) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 8707836088069808390212) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 783715955829489692) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34637770711055) (lf 954846692342661144) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 10403102742) (lf 114912724082829) (lf 114912724082829)) (lf 16443662517)) (node (node (lf 30238650343447) (lf 918833285130903604) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 85770363469852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 108861181181966) (lf 48934106488855) (lf 48934106488855)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 6715326490739862650896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 117659287601196) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 134153572876356) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 734172510832263184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637717129) (lf 7526983234382605828120) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874249) (lf 112162400469046) (lf 57729796874249) (lf 57729796874249)) (lf 1908937)) (node (node (lf 936828446616682632) (lf 107212853723164) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010555477762724118670) (lf 6715389547731715719196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 16375832692) (lf 53331750395977) (lf 53331750395977)) (lf 65428660084791)) (node (node (lf 118208171548823) (lf 954870335600754742) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 7895990176750040891422) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 130851816718356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3359067) (lf 2617434119) (lf 2617434119)) (node (lf 1351843) (lf 6641611572038928285712) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 100067235512366) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 130856380121176) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743109) (lf 13087408144) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234443) (lf 7527055291976643887128) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 7896125307828606435400) (lf 119310502109321) (lf 119310502109321)) (lf 15906480301)) (node (node (lf 29139004497941) (lf 963877533244899358) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 783712105525526556) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 118756383326216) (lf 5839167571) (lf 5839167571)) (lf 2023609)) (node (node (lf 7896026205551422750854) (lf 954875276826345539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 900806793335734302) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 936845489583292438) (lf 14564384981) (lf 14564384981)) (lf 3473695)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 119307280507017) (lf 116559172321364) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 7822203208151649861676) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 127554489745446) (lf 1827027) (lf 1827027))) (node (node (lf 9740205143286557491204) (lf 3309929) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 900799096754339856) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736542807803314182) (lf 954858786970566702) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 1044949474571255888) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 13087473688) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511117) (lf 819738703521300504) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 14228111444) (lf 1679437) (lf 1679437)) (lf 16309182643)) (node (node (lf 99516339626117) (lf 918829992434565166) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 7896125283639350624284) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 135249326424076) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884832141374))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 1286173) (lf 6346382602065745772560) (lf 1286173) (lf 1286173)) (node (lf 1548445) (lf 7896026213243641315372) (lf 1548445) (lf 1548445)) (node (lf 14832738461) (lf 114361557975096) (lf 14832738461) (lf 14832738461))) (node (node (lf 13490069641) (lf 3449251) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 7379400274593406222360) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874311) (lf 918833288486420532) (lf 57729796874311) (lf 57729796874311)) (lf 16577847527)) (node (node (lf 44531361898505) (lf 878301993364799516) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524510375) (lf 6346391615862070296604) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 1441947) (lf 130306155323589) (lf 130306155323589)) (lf 2007269)) (node (node (lf 47830836371475) (lf 954862087988478004) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772698647) (lf 7527046288075924013086) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788998) (lf 129751902421006) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 1288063580369010702) (lf 7822131135164449013776) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 175926021685304) (lf 954857685445673004) (lf 175926021685304) (lf 175926021685304)) (node (lf 106994141370981130044981282) (lf 127556637229126) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 878296495001272336) (lf 24740957921293) (lf 24740957921293)) (node (lf 15637880969) (lf 711652310450946072) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147973) (lf 918834387998048310) (lf 128106595147973) (lf 128106595147973)) (lf 16040943787)) (node (node (lf 1204243) (lf 878297595452440606) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 7822194192156302082076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448785) (lf 972885277557686299) (lf 5436448785) (lf 5436448785)) (lf 13798700558169410289718)) (node (node (lf 100615985488019) (lf 100066497904694) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 7527082316872943042590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 91269531746326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326231))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 95667175669776) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 819750798149206062) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 135255500439656) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552868493) (lf 79173293203472) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 783709904489005080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 13422805064) (lf 128107132035209) (lf 128107132035209)) (lf 8523735143)) (node (node (lf 46731190509573) (lf 783720904101576748) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929043885775664726162) (lf 7822230220953321111580) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 7674728314962298044424) (lf 16309215443) (lf 16309215443)) (lf 2007225)) (node (node (lf 48929945346069) (lf 14227767331) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515701) (lf 7896125284738862252062) (lf 1515701) (lf 1515701)) (node (lf 14564384921) (lf 1107982275423682582) (lf 14564384921) (lf 14564384921)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 828746454143238280) (lf 5756068777307456864272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 6715425585324827770924) (lf 1548349) (lf 1548349)) (node (lf 999920077649821850) (lf 12349472824) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 9731907719) (lf 3457393) (lf 9731907719) (lf 9731907719)) (node (lf 10847144912193109418018) (lf 918813495263854608) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023044231) (lf 7527091336166825705524) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 1044953872617767000) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938927759) (lf 963853888912646168) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 112160387203096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 963886874932985940) (lf 59928820162573) (lf 59928820162573)) (lf 1675403390463279188)) (node (node (lf 6641530511650192507012) (lf 954858784151855150) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 8707836057283482812428) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 10478164998020038606860) (lf 7379400270195359711248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516127) (lf 109962706092076) (lf 516127) (lf 516127)) (node (lf 53332555800657) (lf 130854232637496) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 11879637129) (lf 7895909108658213191704) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 12080627764) (lf 57729259986953) (lf 57729259986953)) (lf 15503777959)) (node (node (lf 79724190736521) (lf 10940022812) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 7526983236581629083676) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 12349038648) (lf 130305886822541) (lf 130305886822541)) (lf 16443416757)) (node (node (lf 84022336846697872777953286) (lf 98964502765620) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633258007) (lf 774706003769131038) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 936845489046421518) (lf 119311441748167) (lf 119311441748167)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 999886538786652302) (lf 6641602564839673528336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 21475344440) (lf 94566456492076) (lf 21475344440) (lf 21475344440)) (node (lf 1876163) (lf 135253218738246) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 878300893047848976) (lf 42333143932933) (lf 42333143932933)) (node (lf 1044936279761125512) (lf 7379472332187444281368) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614601) (lf 12214845494) (lf 114912455614601) (lf 114912455614601)) (lf 7315693645)) (node (node (lf 14161191059) (lf 900809546275553310) (lf 14161191059) (lf 14161191059)) (node (lf 11879702673) (lf 6641611578635998052380) (lf 11879702673) (lf 11879702673)) (node (lf 6510223377) (lf 792711608869699592) (lf 6510223377) (lf 6510223377)) (lf 16577781943)) (node (node (lf 118208171532423) (lf 13423370312) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 810734802801426462) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 114359276273686) (lf 53332287348809) (lf 53332287348809)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 10773132750418740527108) (lf 7527082309176361648144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115941660810297348) (lf 900815591442022446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 135256305746036) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552966797) (lf 734172511369134104) (lf 112711552966797) (lf 112711552966797)) (node (lf 59927477723173) (lf 7527082313574408159256) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560226109437932765320) (lf 116561923440716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407344877742)) (node (node (lf 86321931657363) (lf 810742495423397932) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 7527091322972686172188) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610195) (lf 792711609138135052) (lf 64327403610195) (lf 64327403610195)) (lf 1908921)) (node (node (lf 31337759285257) (lf 14362001475) (lf 31337759285257) (lf 31337759285257)) (node (lf 499763) (lf 117658348077086) (lf 499763) (lf 499763)) (node (lf 14564270233) (lf 101166076067876) (lf 14564270233) (lf 14564270233)) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3326265) (lf 1597575) (lf 1597575)) (node (lf 972878684850667656) (lf 6641512492847125954576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074925) (lf 7822230229749414133804) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 14496956504) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490004103) (lf 3195253) (lf 13490004103) (lf 13490004103)) (node (lf 11745419399) (lf 9664462864) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 819754096684089396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1108004267401068632) (lf 7449927751) (lf 7449927751))) (node (node (lf 711647915559436422) (lf 734173611149213724) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 116558433779736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 10403020812) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13724904574675183108148)) (node (node (lf 7822230220957683957892) (lf 819754091852234787) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 954848889352650780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 91268994875406) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260675))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 846763051944411276) (lf 702640713149677584) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 7896125292435443646508) (lf 8523341879) (lf 8523341879)) (node (lf 193520556802128) (lf 114362363281476) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 15637733513) (lf 6420178589958019465240) (lf 15637733513) (lf 15637733513)) (node (lf 48933166948361) (lf 963869284760207412) (lf 48933166948361) (lf 48933166948361)) (lf 15638257865)) (node (node (lf 97316510998665) (lf 954848888547205148) (lf 97316510998665) (lf 97316510998665)) (node (lf 96218744414351) (lf 711654509474201628) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 13288562758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134705544077493)) (node (node (lf 100615582834835) (lf 12215148598) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 7379481342685233922078) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 101165002326036) (lf 135804116164807) (lf 135804116164807)) (lf 3293455))) (node (node (node (lf 4764803079) (lf 3490135) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 94567664025616) (lf 303139) (lf 303139)) (node (lf 614467) (lf 7896017207143898185774) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 130855843250256) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 918823943845543952) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154485291) (lf 7895981166252251250712) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013061) (lf 963870382258569270) (lf 119311039013061) (lf 119311039013061)) (lf 15906726061)) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 95667980976156) (lf 3691421747) (lf 3691421747)) (node (lf 114912656949392) (lf 101164197019656) (lf 114912656949392) (lf 114912656949392)) (lf 16577896681)) (node (node (lf 7895918115861830975622) (lf 13690830883) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405154423445291032) (lf 7896026205547059920926) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287332377) (lf 134150485868566) (lf 53332287332377) (lf 53332287332377)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 12148121765) (lf 7527091316375616405520) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 918829987938271278) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304034852) (lf 972874287676063782) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7527046286980976582794) (lf 783715955561054232) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068532857727317475340) (lf 810731502253277208) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 7896161338824648720460) (lf 1663051) (lf 1663051)) (lf 7449976913)) (node (node (lf 117108525670547) (lf 13087637548) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864341) (lf 819740900531290140) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 11812306956) (lf 64327135043605) (lf 64327135043605)) (lf 1040507)) (node (node (lf 10330428896601853558792) (lf 786499) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516139) (lf 954849988864278558) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 130852890460196) (lf 1007709) (lf 1007709)) (lf 3309863))))) (node (node (node (node (node (lf 548871) (lf 3506477) (lf 548871) (lf 548871)) (node (lf 84122774184073) (lf 963886881576763476) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 6715398563727063498796) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 108862791794726) (lf 1810643) (lf 1810643))) (node (node (lf 9739988966106397196292) (lf 3539301) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 7527172381168909221904) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 11677974574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 972885283463430212) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 918817891968114712) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125901) (lf 7822239225953552613400) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 112158642536524) (lf 13758980235) (lf 13758980235)) (lf 7986913395)) (node (node (lf 99516071190661) (lf 810743601377476654) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 900805695837372444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 127552744914956) (lf 117112149942421) (lf 117112149942421)) (lf 16443613373))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 1302683) (lf 7822104113566684741648) (lf 1302683) (lf 1302683)) (node (lf 1548469) (lf 7527091331768779194412) (lf 1548469) (lf 1548469)) (node (lf 1810645) (lf 16510222454) (lf 1810645) (lf 1810645))) (node (node (lf 13490004101) (lf 3252619) (lf 13490004101) (lf 13490004101)) (node (lf 100617059360903) (lf 6420169582758764707864) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 7822338320538517733428) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 8560226107782356140102) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 810737553593761820) (lf 1187857) (lf 1187857)) (node (lf 61026049777679) (lf 963853889584152600) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 11006861348) (lf 130305886871749) (lf 130305886871749)) (lf 16443662549)) (node (node (lf 47830836387863) (lf 12080021539) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 6420241643651337650206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 114358739402766) (lf 65426915254295) (lf 65426915254295)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 1302559) (lf 7379409277394614468624) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 11543511084) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 135253084520516) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 878287698908119056) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 86871619387416) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745161) (lf 7822338321638029361206) (lf 57730333745161) (lf 57730333745161)) (lf 16040960235)) (node (node (lf 7674638247921714299016) (lf 774708756708950046) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959783715651750) (lf 7379472334386467536924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448841) (lf 16509747227) (lf 5436448841) (lf 5436448841)) (lf 69826975162455)) (node (node (lf 100615582834823) (lf 100062001020963) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 783713203023888414) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 134150351650836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277077))) (node (node (node (lf 4764917767) (lf 3391835) (lf 4764917767) (lf 4764917767)) (node (lf 1368227) (lf 6715398548333900709904) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 134154915053656) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787525) (lf 954870333050617872) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772000427) (lf 95667712540696) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 918844283602698312) (lf 128106595131529) (lf 128106595131529)) (lf 1067481769849749676)) (node (node (lf 46731190542357) (lf 89620801650718) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 7379508363183486566428) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 134149546344456) (lf 14430150867) (lf 14430150867)) (lf 16577798361)) (node (node (lf 1253401) (lf 954875284275494988) (lf 1253401) (lf 1253401)) (node (lf 1515703) (lf 900806795349000222) (lf 1515703) (lf 1515703)) (node (lf 119311441764505) (lf 972874286602321942) (lf 119311441764505) (lf 119311441764505)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 119309428007063) (lf 116556688949315) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 7895990184446622285868) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 129753513033766) (lf 1827019) (lf 1827019))) (node (node (lf 9740205143287027277830) (lf 3342697) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 900799098767605776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 963865984212058158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1062963873080770640) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 954846689523687448) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304007577741) (lf 109961363914776) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 14362083414) (lf 42336231399437) (lf 42336231399437)) (lf 1108019665060905138)) (node (node (lf 117108525670533) (lf 11678277678) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 918820092333621276) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 936845488912203788) (lf 121510330671253) (lf 121510330671253)) (lf 1720444884832075838))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 6420169578360718196752) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 819749696624312364) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 118759604551736) (lf 1810589) (lf 1810589))) (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 11208532105) (lf 7526974227183351070744) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 116560312827956) (lf 44535120453641) (lf 44535120453641)) (lf 16040911047)) (node (node (lf 44531361882121) (lf 900827138327379996) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524510351) (lf 6420178592157042720796) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 1441915) (lf 114912724033677) (lf 114912724033677)) (lf 2007253)) (node (node (lf 30238650327047) (lf 954862082686738484) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508519) (lf 94568603549726) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617969311018801217558) (lf 130851414065166) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 105014031999119) (lf 711647912404434960) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926021685304) (lf 954857687458938924) (lf 175926021685304) (lf 175926021685304)) (node (lf 1892581) (lf 129755660517446) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 783705503086960656) (lf 42333143965709) (lf 42333143965709)) (node (lf 828759099600830600) (lf 711652312464211992) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514274869385) (lf 116560447045686) (lf 110514274869385) (lf 110514274869385)) (lf 1071986469458493610)) (node (node (lf 1543675923) (lf 810737553727979550) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 7895981168451274506268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 76974940848136) (lf 6510223433) (lf 6510223433)) (lf 16577880279)) (node (node (lf 118208171532435) (lf 100064014393398) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 98966650126366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 11812388886) (lf 1777753) (lf 1777753)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 29140078338053) (lf 7822203192758487072784) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530505150469) (lf 109962840309806) (lf 55530505150469) (lf 55530505150469)) (node (lf 7047258181) (lf 135255768875116) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 89619862372368) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 783709906502271000) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 7896161336625625464904) (lf 128107668906121) (lf 128107668906121)) (lf 8523735087)) (node (node (lf 46732801187861) (lf 878297596391964716) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7896017197248293535772) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7674737322161552801800) (lf 14430134419) (lf 14430134419)) (lf 16443580633)) (node (node (lf 31337759301641) (lf 14228414548) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 918821191845249054) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 8560172038198548529174) (lf 14564368585) (lf 14564368585)) (lf 3260709)))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 972861642219094152) (lf 5829855753602429288464) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499765) (lf 7379508371979579588652) (lf 499765) (lf 499765)) (node (lf 1810525) (lf 13154779204) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (node (lf 10847144907794593103878) (lf 918813497277120528) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575462789314) (lf 100067638165556) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1062968271127281752) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 963877532842246168) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 7822338305145354944536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 963886876946251860) (lf 59928551661581) (lf 59928551661581)) (lf 1675403390463279156)) (node (node (lf 7822122132367603810436) (lf 963865983540641827) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 10469769244) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 81373390077966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 85837127663780156267462668) (lf 7526974222785304559632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1040447) (lf 900814491930394668) (lf 1040447) (lf 1040447)) (node (lf 1585320401323098192) (lf 134152767569976) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 15637815463) (lf 702645111196188696) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874309) (lf 954862083492184116) (lf 57729796874309) (lf 57729796874309)) (lf 9076870068535266164902)) (node (node (lf 97316511015053) (lf 10469531676) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221927) (lf 86871887822876) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 13153894427) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443547861)) (node (node (lf 84023517546404981246148614) (lf 107214464335924) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 774706005782396958) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 90169885884436) (lf 122610110881991) (lf 122610110881991)) (lf 3162383))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 999903581552459926) (lf 6715389541134645952528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 21475328056) (lf 7527082325669036064814) (lf 21475328056) (lf 21475328056)) (node (lf 1876131) (lf 118761215164496) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 819744752043212816) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936280432230536) (lf 7527046284777389129752) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128107668906183) (lf 7896161326730020814902) (lf 128107668906183) (lf 128107668906183)) (lf 7315693613)) (node (node (lf 12013723795) (lf 900806791725080606) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 6715398554930970476572) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 81372987424776) (lf 114912724066449) (lf 114912724066449)) (lf 16577650871)) (node (node (lf 118209782210711) (lf 954873085252239432) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 7527091324072197799966) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 118757322850326) (lf 53332287348761) (lf 53332287348761)) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 98965710602256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943859833552900) (lf 112161863598126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 972874287541846052) (lf 7852564549) (lf 7852564549))) (node (node (lf 6346382602072256233604) (lf 878287699444989976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 98966247473176) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 117661435084876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040935598)) (node (node (lf 99516071190675) (lf 819749701120606252) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286629) (lf 100066027552796) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610181) (lf 81373255860236) (lf 64327403610181) (lf 64327403610181)) (lf 1777849)) (node (node (lf 48929945329673) (lf 14362894422) (lf 48929945329673) (lf 48929945329673)) (node (lf 499755) (lf 10603986974) (lf 499755) (lf 499755)) (node (lf 977398781112287384) (lf 108862657576996) (lf 977398781112287384) (lf 977398781112287384)) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 972878684850651272) (lf 6715299469142098378768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074909) (lf 7896017206044386557996) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 15570698344) (lf 6241820749) (lf 6241820749))) (node (node (lf 84122371432581) (lf 3277173) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503581351) (lf 9664708624) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575395639430) (lf 109963242962996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 7674737355146901635140) (lf 7449927719) (lf 7449927719))) (node (node (lf 783705509597364358) (lf 774708756574732316) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8707709976289488437388) (lf 117657945423896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 9396248588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1675403389523623988)) (node (node (lf 7822230220957885309060) (lf 819754099167117364) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 954848891365916700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 11812323342) (lf 1761367) (lf 1761367)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 990878240020267148) (lf 702640715162943504) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 918828888426643500) (lf 4228243487) (lf 4228243487)) (node (lf 193520556769360) (lf 118760409858116) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 12416589989) (lf 6641539518842936737816) (lf 12416589989) (lf 12416589989)) (node (lf 57729259970569) (lf 98964503003188) (lf 57729259970569) (lf 57729259970569)) (lf 1908967)) (node (node (lf 114910844559501) (lf 954870333855924252) (lf 114910844559501) (lf 114910844559501)) (node (lf 131403384971407) (lf 711654511487467548) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 14496235547) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023543)) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 7527055295275178770462) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 114359142055956) (lf 118211661586583) (lf 118211661586583)) (lf 3375377))) (node (node (node (lf 1543626759) (lf 3539287) (lf 1543626759) (lf 1543626759)) (node (lf 319523) (lf 7822194185559232315408) (lf 319523) (lf 319523)) (node (lf 680003) (lf 810743596881182766) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 134154378182736) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 918841536031588368) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020251147) (lf 774702705234247704) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035269) (lf 963870384271835190) (lf 128107132035269) (lf 128107132035269)) (lf 130307900154029)) (node (node (lf 1220629) (lf 10603749406) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 7822203199355556839452) (lf 3557187603) (lf 3557187603)) (node (lf 14027423888) (lf 107761266884616) (lf 14027423888) (lf 14027423888)) (lf 16577896665)) (node (node (lf 7896026205551489900690) (lf 13691543628) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 819742000042917918) (lf 12416639157) (lf 12416639157)) (node (lf 53332287234073) (lf 135249997512726) (lf 53332287234073) (lf 53332287234073)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 100065222246416) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 918829989951537198) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1107982276497424422) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980976582788) (lf 810737553325326360) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11068532865973856059404) (lf 810731504266543128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7181279307) (lf 954875277631717452) (lf 7181279307) (lf 7181279307)) (lf 7449944145)) (node (node (lf 117110136283283) (lf 954857684640227372) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325524299813) (lf 819740902544556060) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632900) (lf 101164465455116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007731)) (node (node (lf 10330573011789929414664) (lf 1597536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516123) (lf 954849990877544478) (lf 516123) (lf 516123)) (node (lf 761883) (lf 135250937036836) (lf 761883) (lf 761883)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p32357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22bc3d74853915a214a7a5c46109ca3d2602384889e5710cc2274f0990e618ea76bc41b08a111ce22c84729c1b22bc4204e0784ba09da6e9c06d0161373622c866f096e11ca6d7c2e3082536ae1bc8671007609e26d2c66f09761aea40bc3dd0fea22bc40b4da382a2065a07fc25708921bda07ec0fd001e03fa6ccc4471dad34962fd863a9603189423c85388fe7088c21d81a504951c9e39b87270cd11f3e31e85fb88a6148643c887b1065095e11382568a3b14742fd85208f33189c3978788833f16c43d387e283330664008819e8d5701442424525803e0064318811c893f002c3cc8796893302fc29280fa810301ec04043c58c7a1e3c091cebb10e1020e45687ce8103118c2e186b3093d001602c805b00ba015c0938083010236946e98e191c0e0cd4091869100090c2e3388276800b0adc726800500020ab43558df68247015415b8e4d04ce001400082ab055a0f146fb8e550ce21a5424c4081824e016402d805700aa118c0408d251b3237346e783350d6a048c24f8f150c62111c12b408188c604bc093805b00ae0154040830b1c36369c7048b010d6a3d2c78a430b8102020c093805b00ae01543f98b011b463844357830b1e4213247024da380aa1ad415b8f151e9a0f146d58daf1b661a5479086f509921b1c6d18f091b592c065808d9d06763842580c337066a36ba3f9cd9f1c02388c1a18f4c810304bc041812700b6015c00280010102386c6d38e09066a0adc72c82ad0d2637e4355c67109331aec44587990fda09dc17783588103049c02d805700aa3d2404086ab09320adc7a68daa8d573ce47064499866a0adc6d540819e92118c35580810106049c02d805700aa3cac3f98d9d0616048c70284c90932075c0e28b008fe7049c02a86b50fe63d3678a86b508c63d2e09181d7093d3cae7a48083024e016c02b8f4b06163cac26485609e970cd435a80550fe73c842648da30fe60ab46cd4f4980b6015470086b51e4213247a58e169e8f0da42094f2d8e6a1dea793c3610791393e028819a90333cec40c4e0f915e2222694c15103c1206e448881a8d57016402d805700aa0ea43558d291b3237346e783351e291aae1d4812f0106016c02e805700aa00140008e491b4a3864703833504ce0aac32786590d221ac435582ad1ca239346fb86710fe61aec793888b0f321fb413b82ef05ee3d1c7274d29825e020c093805b00ae01542318f4d1c1234a46ce8e011c1e048c08f8251001e030c1858e0509923c8424c864f0b7e121c2958614861701542318127061638443578f49093d383e7a6805b00aa04bc70480571b3a3ce47068e010106049c19d8e1106163cac2648f430df6383a185c0551e72383423181271e92127c32786590d66384c796850d0a2e1fcc7078df106161b9a7a4c0551e7238342e18f491c253d361d4812f00ae015478a8f4d1c360cd46d34f4d80aa0ea478a86b500b6015c7a68f2b09923c827a6c3a900aa3c5404180571e960cdc19a82b7055a36bc6d587f31b353d2e35a84630106049c02a8f39093e387c2e18e271e933cb4286855e9e8f14b43734f45899a3cda7a1c52d0ab93d067a086ba8f431e844504f419e76222a79fc68f00a6121a79ec86f10793cee45887ec9e73134c79bc6a91e413cd60a984129e27013c1cd819a8fe71a4c337800500023c4c35d80d1111e09dc3d2c7a50fe5031611580c486670ccc19684129e13145c7844f2988c61262790c46309351fa62318f288f5b1fa431e87ad10f91f7e79087de9e671ba41a54f318d121b9a797c6c70de13cb634a8f089e57368c70b83351c093ca635a849a9e4f38ec78a8e049e4b0b8c1a8834a9e4710a41204f21916e21c278fc18f02fa00a278ec179031200a2120c62904813c6e31285949e33118c24f4f1788c61ad424f4f1584ce1ad41554f138d263c22788c5f51d591f1e44887c69e1f22c441d4857916e215a786c7d510e52176459880290b721ec42e47a78f4e216a782c2251e093c2e315853e9d671b1427d480f8c5a3aca3ebc80f115a1f5a782c62f1e093c2600380010cde11cc783c6bb107622c44454f05885a090a449c8930e053c0e35686f09e030b8c1a348b58cb6198437848958c9e19443784893916a22dc44947a98f52225277fc3d11dfb103c1a74efb81e2090a77cc26904d6104a77bc2e306353bd621586e50f113b762188edc9de71ea43e081309de320b43eac8b30fa93bbe13e842306293bb60ac82569dd70e1c774c82d101b22cc4064ee788ca119c30a4ee586c23b8e171842308253b86212818308a93b7e121823f084a066a76ec35d07753b6e1f2821c9db3062c10f4ed7844e070c12b4ed58d161222769c7eb1da322bc3fa46f99d6a0fca37bc6f70cb21be2090c121002e048a767c8c110ff113c41ac7ad10691e563ca887f0c9922f645e878e9d9b02640e3821c917b22f4405c8971015202645b88089d9705440144259844e0962764c5670b2d3b1e14182d49d8b088c21a8453049a3b0e4158ec1916e1f7a75fc8bf0fcf21ec3f34ebd8f7e3aee45b88b49d73108c18b4eb788a63ad645a88b710553ace11280f50852090a3edc4330f57106c1108453019a20cc11a84578f561f6a120c225030a090222ac22504810fce22b83f308a93ac6110861d083608ca757c223086a092a756c0af043d3aae1ec843108a9) (ReplayFast.packedGroup 6 0x221e02d8f96910b12d47ca4883844a3b7a43dc6991fd90f0e34e83c290f301a47e4486f88c23fe2436c4b11fad21ae22d8f9a861709741854233844208ca126c223049921a63168efa84f7097413d427584ba09d213cc25d04f108d61108234846f088411b422f844208ba118c221046111de22c8476906f0f5476e424b8446092a124c22304910a4e12f8292891f116c247429784be0a5a14ac25f05291e463be87908f1b1df43c6478b8efa1e2a3c7c77d0f1d1f7641b87dc8f8720dc3e1482390f6208a414c87b10f11f4643d87d08f4720a43d1481d905220723dac8290f691e7e437879e90c721bc431484590de21123dec86f0f79213644b884c8f83225c3e04821916620823cec8b30f39212e459884a904b22dc4124811916e2042433c8911151140e45885028f2722bc3c9470991321c2233ec8870cf91936442864c90cb220c326460390da180a424c8690c0520964328602904721ac301482190ce180a281c8490a05100e41284029003208c201479d9042100a170c80105c1002e3ce800a8f371e6c00547938f26002a3cfc79f00151e8e3d1800a9f8f08947e34fb380d23eca7c8c4631f210aae13382aa9f0709947c142778cea09da7b0c0691ec11aae23086aa82bb08a40ae42ed84d20bb2285c4650a1508f6112823c847f089411f4245844a0912147c265051d1216230848489171184245449d88c612721b6c26b06d90956113825484b7089c12d4253844e094a243c461090d120e23084828b871acc2e14f1580fa3c5279fc4611e7d3bd63158ef49ff314bc2434ff7881e10341e4434386861bda7d5c1bb00513e7e33782998d32097c7a88298863f05447d543198632102418f48a582be08623cbc4bb1f3d192e4458889116222bc3cb88a50016192c3a64ff5832a007c07b4f9d80e23c863578f209c1f1a547a88f9c8feb1a5c3fa8e0f1f09220634388809dcb11147724ff382ae07827f8c36f0335210643986388fff20a43ff47f584be116c3fa88410532123c1d4859f03c13fbe0f0801f023d3fb63518f519ea21aea7bcc66f0d2e3de27c3c62d1f0d3fae2bf8fe990e6214645988509f3f11643378f9e9fcf099c16a488f80b61aec4478fde9fcb3bc42264fdd88b63f7278bc07d1e2d163e0aa86148b0f163c2c3447588b211d27f1c25f05313efe12f86991f7d3ebe34b848c8787097c1e183271f5d3e9e34b8fa69fc304a40454fdf805e07dc0464fdd8b4a123a7edc0bf0c293f6603b8f189faf19b47c24fd580e60782447c88f0f69170641d808c8b7b17042de44d780f6135a2e1c46300f6170c24e4f9380ca3e4a7e9c6250b2d126e354846300e2126a7e8c3af102e1a8a3dbc8af0f6d3ec6341858d1f61207e45b881f08053f262d28fc88f9b20a43e6467f8cfe02427e4c45b0d4a3f241d68fb29f9f084402180b09f9b1b14058459d8eae0f322ccc5990c0e16727e5c7570b95122623084889f931ff42474fc78c5208fa3e4c8af0f913efe1d682989103118402688809f3301747df808c8d47097c35144d78d52118c26b8f989f8b0c8408f47fd8ffa2112440c535090d16f62de861487871a7424643bf877e0f0c209483d9162220432647a1806615dc7a487150f4220f27e1c8af11493d8e05d8137023d1a8e3518f6281231b1c373408f811e00040484fc188b200cc23a4fbf8f6a20a44238f609f7b1b1c37a4fbb841234a27dcc6a70de93ec62308fb09f6f1f543f04f5385d6104a41dcf5310753ed611c819c9f6301447d84fb384be1a9414c4fb189c612227d7c8450ffa0a5a7d6c88d0d75229e1d6837d102e229a186c00d003a1a2c2c5848886070c3418184129f570e540cd47fd90de1ff27d4c30f0a6a03ea335c66b0d753e9e3da8829108e12327d2ce0d11113d2622c86770aee11d23c2c7850825173623184cf1e91172e2e5860d0b991fa603e87e89f47179c7d0c5670b913e7e2bc84749e971a2c2c58f4a9dab118476a4f9d876e229a7cdc6a10b56123a7cacf8500ba22343d9c08d079f21bc3d943cd879a102c1e74135808204d47474dab84ba36aa453c25f1f291fe63fc87bb914e1eea7ccc5b909393e5e12f82971eae02327cac69900ca0a6224bc463092d3e4e12f814f03d60eb414c81b70ff61f2e44887ca9f2301dc24d43a78506064c1d1c3a7080e0e8a7c7c1c50c6217227c6c1850c52165a0f1c1e31b7a07dc71741e383ea07ec6e041df83c600640ef4f8b886a34927c4c15103293e1e00f80e11dbd201644b88049f0b1a5c35d4f838d1e0a3a2c3c5870c293e0605d80f68557111c22482aa9eff11141e34f7d82a207727bdc5550a9a33e245ec32b0efa22f27b8c0d1171d223e414888e90073dc44014f798d763dde44488af1082123213bc25d006e0bdc13b4f7582a2066a7b9c19107413a3e05d80fa9d1b3a3c74886fb1d193dc645988b89ddb089c77686149edb05f47b64f6f8c620782413c403106e209a456c3bb1176205645688149edb18a422a4243844a090a07cc0bb01f13dae2b4870e9ed31c54445889d916222727b3c0bb02393d9613482e500513d3e02e8f4e9ec70ebc14c4f618d4a123622d848c9ebf116c034848e8e3b1c747aec7ef113f224444f4f5b86c2104a7acc2670d6219a27abced10f5d3d5604587ed8fda3d4e45887b09ea33b444444f4f88b612340458f4d9082)) (q (ReplayFast.packedGroup 6 0xcec090514b8bde13e28a4cec308a1451e416844ca28b2014418514382ce320281bc4af206d123e0f885a5091d4476343804709c244728a0c3e903961d5c1e5513f8086086289ec4cf1fbd3ee63638fb8946b2a1c51a80d714b144ee390870e8d3b1a747a7513987c60e8287ac04f21e923a647485d111cd44de0b28b9aa26b04940a15133879e22347f6512b8d0e44aa898c4dd0a5a162c241512f8d5a3cba896c0511f1144ae2968090a25308a4112804f032d449e1cd819c9eb31b1c7ac512584ca099c16851238d0e4472890c6950d75447e1438314a23b14b4243511b80ba44660fd808ca22f0dec1d7899e8f4319dc3d051158e5e165a888d11104ed444e2688f20a2231fc41e79056a21f10d4228510d8ed21e22885c29d053e3c62884c0d70469441e14d83e505ad44160c583eb04351a1634386850b25440e318875703ae1722880c431077220562288815105d030e31480c30c2943fe30e9072a03b064c80e50fd9e0a012485c50fb839e075401450f98efa088430e8820a1ef159c2f18594a1eb0e6c866473985d20d2a394c7290e7219a2879c4470c62075c12b50f18c3a3a8a877c4470386094a876c631038a0952875c631038a095a874c44703a6094a873c61d1d464396786863aa1c7187475190e19e1a18f286fc7df0c7d1f0e3e1887ca1bb1a2c76e848921b703c41224ea78c22183c2e443f7849a0c063ef863a85fb0c041fb82fc9d47108406682349ae33a8c6b884a91d4d43661aa8148a1af15942e98582a17318bc85c50d587e20d541a650d3843a1d8c1e650d183060e8a867c419214d21562048405053a2152866c68d051d432e3178ee0869b0a741674349869a10341a450c9830a3f1a857c425215d431e0638144a18b031c29c50c385360f32860c44506aa0a6c7fb8346a17f072410e50bd906a180a45dc8bb0f1942ee0758f04a17310b422a50b781d608fa85ac56f02b942ce37790b188861e3a857c183047942b62a488929e67040479950ab87ea0ee2854c68d0d121e22853c2dd05fd42962168240a1471d942e550a182be160284fc2a71efd427621b878c90b715640a545b190b616c2452c1a1114942660729098a1371bbc3c7509981b600a284bc35704fa0b3a84ac3610741424e3438488a1231cfc0d083cca11f0a841e3508d8316165a845cebb0f1d42262b5815c90ab044c1a247dd8fba2152843c27d210a1e0418b508584fa0e7a841c5670b8d42060748f04a0ff03a411e507d83160e8283dc075005141e63778892a0ef03b418d489391261e3a7ffc6ad1ffd41d6221878d1d7e0932839c165046541c62b38592a0df064422a506d8e921e32835c1150695216e42d88bea0d3142c30a506781d2090a832c59300a22262831c1a10e7e0f2a830c29b06893d3603d8f28891f016c25986a5011a3d34247505fa0720dec40c4ecb80e63b2a82ec6a5052d416e0a9836ca0b305540ca480b8ce200c43d887af1e763b441858279115e107416e880aa0af0234002808e90171a6402d88af1fc60d7421c832b8656202c4004fdf80ee3c822e0c03303f617047a44797805e3f7c41d8796a0ab2234829c6990d753ed634c8da4836b01247da819d1df2211a084c7af0f923b443d8825f10a60eb40a78647052604240da504586f209d2347c68f208941463f68278902719ec409470b8e160db27dac0491f69216642c85aca09f0134242504d805e07d4442504b8d1e014c24542ed85da104a366c6cd05d94126019808c9fc300b402b8fe0872705441c9819aa08f16e42658896a08b014c24445b58b6e16d430a5013a02609e2821c3351ec53eb61e78faca0831a0c26f886e9dbb014476e486f809a21ba6e9c6831ba540fe03e8f44a0730dec81c503d80f63cda81dc67b08e5134e35484d2a07319e413c48b18cf622c281bc69d005a04bc7a750358a0a1b3a819c3610795206640c83dca027404c0b950318d3e0a5a7abc69f00b604b4193808b1eae0a5a269c4d31f2140be09d811e9ba71334243420d841a374a816c03d06f209e2429c065075a3f8a424c8531091408601f84a7204209e280bd017111540ae1b08445079540a630285c8a04f03b429d502583163b22811c1bf02b9408679d888b1f0915e601f867b0af20de480fc83f0f4a09e22bcc57908e9407639a8598a0371a6480ccdab0ce23d0280bcf3b04f14056286855ca0271f1c3f75011830610947f8c62d08a9204e01f847504f215cc7f843bb8f3a204c1dd454180b63f7a29dc53b0c1215027e2c6a500d23b447e282969eef1a5c7bb41b5829e07ac0da4fdd80ce3f72807c30720031b2c800500d8c762084439500b82a2393a804c3610739401e1b48f6aa00b0bac33450038b22122a800c0bd05d937362888dcc9fff22d43ac4ffd8faa3ac27fdc40904853fe6343848a9f7f01947df4e0f8cde383a1e8c15307a13fb633786ba9faf3c3c4458da49f9305fc0ae4f9b8cda1aea454c03911513e5e0d4848e9f2b10141e8479b8f36042a77fc44704a51eee1b1815c8f371eec3cd4efb8c4a165430885389dbf0fa41e64edd8b223b5245bc507018922ce2228efe9163144c23947938f2620e2457c699052d1ff67b087fd1f6522a62898dcc8fff1ffc7b048998d0e121a423c0d900511ffe42387ff052d225e35a849c91231aa424e41098212127a3d0c4bd0f41) (ReplayFast.packedGroup 6 0x183c06f80c4a4ef15b43a7872523f548b6221922d216149d62f685ca9adf129c6b74e9788863a5a939c4691d4135d630682569ad738046cf83271c4535566aa8d75025e36d26a8cd551aa204ac6b55257a4ae01b40ed5271808202c2937c44320da06cc916526d887e49821c5c38b082549ae1b2839ea4d3108c143818d0739499e36282d49d7f01b40f04e9980820c5274bc2e3068a3c0408086e91d7e093274ace991d2a1bec74b526589421aea931c0430745498637791d71d7f3afc858508f83a6423a92fc6d10e0949760778314a4b71d5c0eb83caa38718a48e1525988620f64228525786c605441ce525587e6114c20d8ab707b22df2626d0cb07de2e5c91a92531a2610dc229882d0e6231346235253883610645a852358e623bd46899253086e114c41687d52469494e20d8b96a4a31bbc927c6f71c4547567f2822ea33f1cd40c583a2989b033420c84270faa21748ea8c4d233d493636882fea49715343df5249a28a433a923d20f22c949160668d7ca4870a0c1ce524185060e8a91fc26d073d31360af818b046608bc31080cd18994756315862723a9322e2138c11019a46041178c8b02be1cec8cfc78907461b448cf523d8e76471a91dc29102020ca291cc44d230a106c5a851d5883647548b29181187d48de20d9164a46b2e5c8b28cf8a46701ac0398216a463072424985caa2fb102c207917ca45f4634916cebf0495418e8c69063049548ae30386110a7d48a62fa821aa44f062c1b1921ea44b09b41d1522384d647ba799d0b11e660932910c2e708250a2621182890e660e7a7d5c1c11f5547ae07a91ea9de73bcc3f2521f8376422290ecec30495486e2f385671f193b8e11483631dc5480e08c9202a4330a1c0c383a2a42f063486d521585a201bc16c5213820e10fc12647d9900a1f628e7c2590176473a908c17b031a00a2907cef108a5483676184529ee710947b9520b9d860932904c507239d44a61d0839f2252104a903ced10529104620784090822401204ec29d013a0b52902c40f08120e7a901c117005148060bb8028a3ff13e429684f6a3fb046414e834e99bb2c2c66e81a717bd47e61b091f8a3f70d9438751f985360f228fbc6c50ef5407e81d803f203d1f4610087d1106547d661783d915bd47ce13e83a2a3e3108c0c88629048a0c4c1d151ef86c600a28f6c4231dc63be41b28668a35f189423c91af0b2547ae3168244a3d30a7408c8348a3cf05ec01451e585d20d3a802cef9200a104a8f1c43508622f7a8edc43323b54786121845500923a3a8efcef107e547766be8e1b0256367a8edc43118d547661b28412a3af041c12651d5973a459467f51a1a3420e928e2c4232389474e642810717ed47468a487f2a39f095c12c8073023d4736026848aa39714c42af51c98c5a090c2988e1aa38f11e42f88598a38b0c5c1c4c3890825470e0c88244a32318a48c851c185ce40d28d4c5ef235146fe7698fe2a37b10d412651bb885203d418d51b9888e104a8dbc1a1043146d617386cea36711241a7506f884a41ba8d8c1b3049546be3088536a35b062c2cc51ab8bde06448d4c4790b31469e334919d05520f228d2c2850cd1468e1b09044a343103c18e519f84da0bf28cec7510eaa19a28cdc42508a9457613e82d88213019408443c58efa0f12061c2250185446602d9118a23712cc88d5111806e44423cbc4bb0f2d408633d90209f3f12ec7cf4f79894e3de27c3c00f1f0d44e639a9138a1bb1a2c86e509b8882426a155c07d0555421633c915c891b01742465073883e41ca82bc02d20ad411621190848a83131c2a04fa980764112458c03711611dfe0268fa88e131dfc38442e184c20b82281c45d0a05229e0f588a6a2db1084884506d887a41b28b1c5f322d9410e03a9042a29b04ec8a6503b807e40ea82ec06920b921561aa8854a0cf10a4833506f8c5241ba823c07b208d21ae033886a90d3089443445338d1214ca1c6c38d22c5139e34584e6912f01f444b4f8380a63e0a8ccc61b0a9218f2884c6232211465e31184511de244228cacf3f11020c528c9c24321fa03ea8c8c455048602ec78f518f831e091289cc361032244e28c6c4430f19462e213918983161cec1d0518785363dfa8c2c4190899460e4459120a1bb120c31690dca3031884751517f9d823aec12583b10f1945963119164a2fb0d8c83d517b81d242ba8bcc61d0c75067e0cf824aa2ef10941205175834e092a8b9c5d70c7d45c631d916f82461e32830c44520c141e621b9078a2db1814306908d8e6a42328b5c5210c7945a60e18447078d41ee1a3834b017641ea3dfc1310f7e3b0412651678c5a090a8b2c0cf046914ce0258313051d149e29385330c290aae35a8f190c620aac12b4885806219c4442516382a61c2a457c05b115d400e7878f3b1025139e02890028937139c24d5161807e19ec23a515f80da054410381e0a2bb0e0413c51318d0e44c28adc47909f545661d68298a2af01cc09247ff80d21ffa1e1c0690785448e01f867b1c0d40b626f91228f6740b40fa87b30fe11ffe35287fea05b19ec8164a31a2ae28740b38a30a2af05bc0b48a148f931fac3e481b6a2ab19bc23951538992448a7dec6b1066e3ef28a8c1cb0431449e2c89126a02719e41c090128fdb1fb46d5514f9da6381a246c4a909193d567aa8e06a29b))) (q (q (ReplayFast.packedGroup 6 0xd9c209472386d21c8c7b5432d865a3fda41bcec12555205678d861116011f5e40a8836808b011410d4793883e18840b782328e3f10c422846ad88863cca353c43b236119768368cba88af1f541194385889a3ba41c2425d8fae0e1a011c02307c6109c12e8457004611141b082251ea63be414d83c90e620e7c14289ff2339097601183e308ae008c2228361084e1a9c093825d189a461c14d83c90e620e841cf8265050a0a0c6d18627255a1ab468e8b510db61972356c4451ea619768ce87630c97119c230859284bb355495841a386c2109c39883e307420e7c8c382831b45008e0118f05018e432c31784270d4e0dbc39887890da20fb494883f31c6e20b442e825d0a1a14c429a8e2d1c524a9c33b84a10346311a12ec1270c95008e01186a7189a4a4412e83ed1afd097662380cd172d008e09386a708ae008c2138731189a0fb422482271b1e400420980f71f020d8c00b82591ede094a011c73123ca0fb435380231e0a109c22b8d7f1c2a272c8be8443247220ac7608ebb049a42c408081290dd2357416082b5240a0e7c205834e8347407c17e40b3825a356a011ccd323c6109c011862f0e621e2405985350a62143435383ed20de313432e8e3707e638b4714882b1d823aec0d18bfd180a154c2bb906d17ca38bc2f48c008347385462684270aa6093422c8103020a04b46ae82c124ae37d46e8825d007e40ec0d5879281671a9c0118731084e18bc3c486d107da43f483780c7189a049c07d80b303461974325c55f1ef638b20d1d1e3185e27245858cd917be338466592a30a9a492c415882d1062224c0828ec11d76217442587a90dda45d4125918d05fa147438281a308d600fc234864b0d7519768f191f507b24a8c56686ad1655008e09386a701fa18ac01180c7189a109c22b873107da1e248008d8f0dc21b6c298853501ee3e0400b801f004208ac0ed871f24aa476433486bf053e19749488e2d1c5237447018e311c72154c70752558da2102c2178339073e09b4161925505fa47d47168e350dfe38c292ac85d105a495238fc3ed024e389470a8e1b1c2e367c6e78677025a017c6ad80b109421b1470f91591c020a7c157926b0cd11c6637488928c871c7c3218718a57f106417d52bd855a0d3a95dcf6700ee01ac27a52b98742013c1cf52b780860b3a95ac017001a03ea959c39f050a1b9a011c023002a03da958cd8f01ee08ac20952af8886092a956c4270e76189c3c4517f888645fa955c44304994aa6312853f0c22166a953c55319d5479662692908d5b45fc415465d8cba1ab48f28028a54b0ba407088b685b70b6c1a7528d8352069460052498dd204041a452438bc6159c78dc4791e35427e0e9909e831b0634146c28d074548fe03c8348a46b3b3c3c7434784d2099c1a347338e921e42392c3610e661c948d352178ace178c8f3c62508f2164a8d2c1d3039a00a2894c6251d910ed621e918d076a092a800c04900960e8a6c7c40f05d203dc6aac049248531ae006811e88af0fb422b4b5198d62d440678c3e8d9b03043664d519aa23554094812d1b1d3dc692492a298d703347b84aed8c5a109490b49198faa3a8a22bc6a71232115c3178425024e1cc43c4835915da432c8378f051a5e385469580c7200231ac91a91f505ba106495191a5105931ae1b0844722512bb622b84250c5e1cc43c486d1024e1a9c1ac8919044a30446498c4d086e10649518aed105a21748e9928d18d5474e1b0923e9233049c22b8f05018e1a9c212891923a6479c16e83590e621064951882d1a5e34ac8d252a38832114a8f3c91923a61a9c62a9261176924663538c1119262f1c221841908a624644154869a0de1094112862d202221a47c391e6a497034492551e7a3ce466a86bc71102be435a92dc44724b54a8639a8f728fb71cd431487daa0c7110c7608ebb20c51a361ce868d07414a7e22383c8a47f111c40251ed80f60782847c447211d46e61b091b8a34b217491f879c8807100c8eb4c8b8402057c85c4805873e104c13682db05f520060c88f7307460d948d247db83223b22201c7e70805115e5cb84270e620884645929f0842033416e91ed06b61f6c3c486d105fe201c40284571d4617f421988008fb7185c3ed529f8d4e322c20d843308a631544158d7d9d76426a645c6a7024e304420d80cd06b235f407e862b1916324c416929d886e114a645c6a7182210843ea885d19154a6e3ec82fea483061c920529980e6076a8f6c421073e0e84136815f23d90be616e82f8a47f0d6c91f82f89d93179476451eda3da08ba94bc63104b54a56288903a8a6f189429b528f8c62075c12d523588721104670521588ae22fa8f6c7d905f1474e21f8441180945f65d280cd18a9272e5da80cd1679246676091d304991a9e1f68423252a09f491a82251dca18bc39887890dba1b8c86890450d4e272c94789188d4f0d8c205826b05c60d4493e842304fa0c54112921522fa1a9c8f6529587da48d4398827d21a241141b0929107e64a4e4158ebb190a426c689521581be0c3c90a8028a5232c841ec8cd2a51f4a24946c3d91c294a2e3e08132a50b188494252898c5e3c141878788a50f188420d928582ce08ca941c06b00de0d12940c55f1c3549fe0e3909ea4fb108c143925ca4f7197433186f09d33108c1438e98a45f1cfc0d0922ea4f3) (ReplayFast.packedGroup 6 0xcc6e64393809e0e4a7e0c66f097e3f02694c0731a514ebe02d8129275d449e09b8e8e80a7014c89353c3805a04bc04553c18a2e11ca824c4bf20914efe7d293b8a77b16e47a653bb8ea61712031c0631f5d4ee633784a71f091c6e2bb86770e35168e2d186a10e99272e20789caa76f18ec290871ea76b1bbc1e253b3886a1f3a9d8c6450e35205e40b8fb2a75f02d4193810aa75b00c404553ab80b202327afc6a51ebd3d767ae8278a753483c75853a78ba245e2998d33121394e968708eb0a74718f4091918ca74318443048592a73f18942c9539d8a9e1554543539b9eba190a0d2c1a508760c029ccc00f001a029498a51b186ba46c241bc83707e54e5e1e9877aa0fb0d841f0907ca6eb1cc49ba53958e061ea443b5393824618fa9c8c61d147140d636d9034a71f1b8439b8788a513107c119524188564a228fec44923f948f60c5923ca3571cd48d5511b8062446a7c3c2251f0d2b361f28acca43f0fac920513982f2487a87fc4252271421601d90848ae3107c87f436b86d615c23fac0690fe941ee1a3907aa10f108c84343a5884a484491183a4a71b17445f5538188364e029c5c7570b89422e845863aa6a716e49a94cef8bae177c2ee8ceea71310dc219843118d94e1e2108234a70b1f549ac53838eb21dea4ebd38313b617444eb519f87de467a9c1c5d50bb6281a9c0cfe50469408e0bb9022a64f041c993537f886a45d276bc4351dad4df6439863ca6a701ec24e4d739ae618f26a9c5351aa54c769a9931ca3434684242537b88361f3a9bcc6110c12165a9bbc42104654dd62138788a6634cc445f516fa2de18f2845d08b10e14dce2058405073d4dc621b87cea6df18fc9b6c52107e54dae00f801101f54da60aa8196a6af09949ab53678c5e1e229b2c5f109f14d8e2fa84f8a6c310dc1e2535fa00203e25c0c54b0aa22e028e1c42523853f262b58fc88e570d9439551b9844e46e28cbc421232d4c7698e8a20a6bb0c4c86841db83b6171a9add21108a94d6620d8234a6af09a418b53558c36186463c53538bbe176c513535180ba3de29a7d0011d1d408e2b79022a69b186c30c8a92a6973cfc24186ab0d160e8a9a4c62f23c14d1e5cf85dd15714d1630e861b0c322e2a8d0c0532341279e30d861913cd4d0e21387290f114d0650b85dd14994cfe212922307420e7c13292109fcf09947f34ead87d6062c756533984ca4ce299ec0cf16594cee07380289f930d8c7e4502386c6408a395c72b1ed548060249200a673099c16753379bea0bdc71951cd8d0e120a6a9c6872399353e6a98d4f1b0604a46b14d4f825604b46a74d738fbe092a6a9cda71ae604bc6a940b39b3e02cc70d43018602092a1c7c0d1019a2cd21c4c38f07114cd6338915980ca45628d0c423009a01448d0533387a608728f7cef923de104a998c8290c794cbe039806b0435459e0759166a65b10d4995c63d0fbe0932994d14904994c9e21f83f6a64b1a7c7c953238c0e0572990c43507ed4c7e414863ea63b177454546ad9d763b041718353088a1ab298dc62920cd4c668b68ef12545200e85388032135436605490d8a62f10dc21a8c048fb3035c36c87d8a62b17cc78e821ea6273c5493a52dd8e224b72988c35d25c54c3e0e382a707994a360c2824499bb4a3466e47b380661eca986c62904854c261f3829b1fee418294cd3092531497613f925ca61703bc0c0823c8faf10c43eb4c6b801e31aa984c01f0032046a983c167196d4c16010811ca60732dc57e85d319754c061f8821ca5cf42e40ba92e721dd4bfe110822316794bf63138592a5db18b40c092ec959b06f456652fb9d9e41b297cc215043a17cc0ce52f7839201ac10e51eb885247aa8c7c629085203bc8c74733887a1cca8ebc44123ad2e760b28b9ca5eb18c47d052f3818e3c1212ec35d04b94bc620b8386a5df013c18a52ed81e208fa975c41708323082974c36725bd4b9e87e9202a5cb0c3c1ac52098c1e4822971c2dd083a1e72970c4eb1f9d4b7e1f39186a5bb057c1c352db801e007c0cd52d9a17243f40cd522f888a0a6c2219187245e0f2296bc85d0f3a0dd417d52d587b6477c839528da51a2c82969c3d522914b463748f00a59f0a0418a4ead8be23ab2963c42b08251f5e1ea87d68a7f189429f92c70a79097620f825d0f254b367bd855f1b4d4b2e010801b02354b2600f8019023d4b1e23c8560a58b1b943cc52c382be0e0a960c44323a14ac61b483c89d2f0d4414d84451d2d3c061a8829b088a3c0291ac437246915c62b8870ea2030d748804fcd9f9a0b3a880c3d522014a4632f86650de14a3e7608ebb0d59495e374878aa2b71b142f7915aa48f106c92352558e5e3bd21c2c35d07aa0e12925c7d50f252e760b48b9ca4730f6c7f29072a3eb09fc05182d8a3cb4794689425d82de0972079c27f01e60c628f2c6ef190946c60d488aca2fb0d9c1e54837906e20aa884c431086e338280fcec11d764aac85881011c1d3fd61f383c89edf12cc35288869e670dec6fc4ee98a4e164a707c6e9069d363e1f88e149ab7111c94747d9a14e1f648844d559d861a9a66cc29b1165313636282d697fb4184207918686530b7421983290f3a0a441ad916896a30f546704b0b80923fd2566c367230d1b362b5856906d90cfe19f86cc915b10f43a488ad20d9272e1de83449393)) (q (ReplayFast.packedGroup 6 0x231c4618225086e198c31f887110fa3aec41a909b1d560fcc95188d311b20f6c4668ee511a9198e46f88db119a198c20c88e70c323492486c437121a25f4951892d906620a447d490d886e076c00e89c5125e21cc43b887d10961ea441a8453082e24b431788df121a3aac171927b08c60d4478089a30e624dd413e8eef1dea1b4406389bb0e0a147470c90211be524b693d88f71d563c04496492f8c7618fc30c855111be24fc331892e91bf150c9fe88de938b155431f88711d7626443c749b18dde422a233c027002a3a0c6b0873b0329076e2338e7d03b5244e48d85dd1421076e20d8467003a076c479891b14224a14480c7d510e623ee2aa863e83b708b4013801508ce065c30e801d0c7621cc43e87d5106a244ca0c83d303b6230c48090e70e620e8c13e88fa83b70f4c20d928507b226c40ed89c488cf187423084670c4e35cc39785cf0b3618ec0af8ffd9ffa21ca773c11508923a7617183530695279e20b89e693af3b0475d8eaf13ae42724f3c3db08a124ce1f190628cab112483546338eae4fd2232c54f0246426a00ec465003a009c78292d90c5e420407586548afb18c4350401d803a0af4232862909473c1407593fe88cb24e44ff801d057a173c23084670c3a119431d876b10e61f54758815f23e5119600e82bd13fe173c3b984a30c7e21cc3ea822d283500764ff857d13aa198c4f38633003a17a43028e9d10e23b0475d893308c93a764f3863b1cfb27cc2ee890c9267118c84e873f0b96068475789608c6718cc3fd8e7d283915f649986050c6215f44ea44658cc6284448d88730faa1194a0f92871289119643987d51d3a1194a0689448afb3b9c331857d08ca50743fdc63b0b9e1fea2bec6631dce507c2be941d0c79507e01390670caa4b62773c66313cf279c23293ea9267089c73e8ee70c56189c499941d90e61f54a0dc90d12724a1c4f94933926615f431e46638bde35ca32ac6630caa1b9c9ba44658aae1192a0cc41b122d25ae6b18e2d03ea36fa4a6c96b21362532a0bc44321bf45d42eb90dea82b1874a09c441276950467098e73064e36caa07c0e906295036942842112f9244e2b88793122536a62f784f6878739947258da90786382a48cc91910e5100e111877d0886100aa05c54f13fd26463778990a81304546ad54078b9e35ca9eec43d078938167028a108d430454350446588ca11849ee5405886a4a8aa01c43308a54e569ca863ea803110c845423182be031c11853ff8cc6195421690810dce1dac3c447d988421f629fec46508c218b407a8538a7bb18b49ee464b8c52192a9fdc43527f3106c22948df8a92237a9fbd37f1d86443a9fac3e721854fce251846308c238f472484a71cb124ce30b8933044a3b9a9f8c55511c94fbe30e93ed88364eca9f5c61d0c3224fa46dc5550a9e236a9cec549273935b625a8d6ca7d317cc6b9484d909a21da3efc5d70fbe4dfa9f3c52108a14f967869284a7c718142cd53e189ea17da3efc7df0c7124ce30e861b12654f7e22381c3206546b639a85f323590b3623184670bda18c416647dd8f261f742c153dd81d614e29edc73f2065281e07591c28e3717d450341db86c24e2a00ec463004e007423385e90e36076a9ecc62d01d6091285bc62d216d4e2e39892fd884e0e828f9c6270b353c2e14d90c31de31d9c16a4e9d88ca118437280ed1e153a1e055821e9d07118423386270b2939f6112862f1dcd39de77882329ca70fb48f94e4d9e1a18fa46fc55511bd390608082489c7f11048454d5f9cce38bc1bd8dfa93af068439f85ca91d30af450389d48ff71fec23184610c7618f42a184f311d2275a3fdc9d70c751a8e2a5863c8b47068475744a58e7e4272091c1230c6d0b360e285c6857b0af425284b1059a11842d18e40894b118416684631c750b3615e84a50976118c2d18e4c857b357c71f82cd057a0b141658e5308c21da43b08e871d0639dc73e8e9b1d3a00fc03487fb0d4546fe22490ea9da7181422a4e3f9cc6118472984a71c7d394e2318e4a9c8b1fbc44f87169c0b26dc4a2816f251135ce3978d6188c2119c97e4d5f88c235cc6b084a50966357a6b0c4631ac235cc2308463097a38ea6b9c46308c238fc72584a91ac9219e21d8d728e37118c233938a8d43112412c45a388c6168c35087690ec21dcc3ba8e531caa392c7158707097a35841628df706f61c6a3fdced320711a862d184a509521d843b487730eea35947338e691c5e1a8416282bd1bf6382c01f8069075e46fc81c45a388c6118471d87690ec21dcc3ba8e451c8e38fc71487070d4212cc6af82bd1c0a01a41d785a31fc5128e2318461094638ec2568e408947128c25b8e4c8b471fec43385a29adf12fc6b753d784c2098c3ce4a0788c6118436280af09ed245e21b845091d34f5c50385dd0aaa23a448b53d78ba2175c489855511d302ac474457d8a92278a23bc57d08ed4f5636386cb06953d7632786590dcd1c6e33c803f1eba1c6a9e9c129010d4f4602b812d098a022a83ec05920f93e5e7688e0d1f2e3f8a7aac05d00623d5283ec03103de0232339c73b20f900e63398038a79f152467153c18be61662255c4c1095639327ebc321115d3d267eb8f48807300e49e053cd891a20e29e5c05d005e07d4046448d9c1a12329e4c6ef19d94f1e03e9112a78b01640f790489b9b) (q (ReplayFast.packedGroup 6 0xdcc134826b0826109c216892707b623e21b9c2251269046e063812704ce004c00d8265088e11149658359059e44948ee84ed0161032e06683d304ce09ac8b492f3123a032c08d8f7f079a2504492873f020e41d208dc26704d6049c1328427073a0e7c103933905aa046c3ae83c884933be408dc44506b1032e97980cd07a6099c1359169024e099449380cb02360684103824907921cfc1b98941123a088c13382690efa110c12587e10fce22fc3c886e925c624946fb834e86e70dcc1b88db68493046c0d0841d123a088c093842f088a092c4a092cb124a1f843be810705ba1e741b98d968237107448e83d3024e099c13582651efe4b2c4928941020e0b746cd83710805032e97983d30026009497c80cb25e60334493811b04ce0f4c20e826b22d2004c01281a11ab20bdc178837106f209246b38d570e5e0672124c91d024e04a412487e1123a088c6fb8d231a4236c46d6879d085e1e1c77c4df780364c126acc1270036099401091a68237099413383d305aa09ac8b481e7024e006c010837b06fa37c46ac8db7025204bc6cd8df90236134c19091871bee082c7b78dfaa34f3564094811d1b3523e647a80cd11f109761ea825ca34b028c13f82cea04b1cec812519d8a9e2a228c8c0d1019e2d4a8a7c555144945262a48b1492c30d2c4b08344868f0d2c1a3897ca25b452412550fba35a3cfc8cf50db86c20f841d050d18c46033c9c050998dca46ea300c51b0c02160283dc435241a484a81ac2eb206941ae39d91f12559405e2ea900b8aa218fa802c61b0a964eca7f4c1a70bae0c027d5c449022a094a7d2c5d70c753d962b781cf0b913d6600f801913a93ca62eb91789e4f031c7774f1f819a4a6c8784f1d885a18bc0c790da9ddb17442b286391d973fa42c1446385c6118a754c2e31d3a0d4c231c3451dee118c18a4ea587de0862750c6d10f3139de20d8e7728313a0e2cb912d0b2539fe0d08e7d9d823aba702c43722e11f76310816f0fb90c46018805b229e3f8a182c3050622104a6f0c3b1075a39fa6cacded075e37826c9c0a5013600a26c8c757039649d200ac0bb009200524a9c2590cb7101412146598cb20f8c1b0865b0c9e254a6b9d1df1d4535860b283db23be08ba637c0771e5128467308db3025a35a2502c6190c7527fe23d80f10a7127de2b285ae93e701346a9848b0d161e22285c6c9017e142a00ac0151d95278e00a939893b700549ad49d5802a4cfa1d2c0150749274600a9342938b005491149c1802a4c524ddc01523dd26de00a9200934700549084991802a46924c2c0151f55260600a92e68e4b00543924869802a21a2400c015100125f600a920292f300548024411802a10424b7c0152321259600a907a92c300547ac4953802a469a4a6c0152339252600a90fa928b005478e4729802a1ca249fc0151e3d06d600a81b49273005484c492f802a3d92393c0150e4d19a600a86688053005401444b989724a5248dc69900b619c4018891b1fc624bc04683d7202e414a497c6711f59246e34c86711ea1244e1879126921b016c40588d491ef19b49d88f9a91e704b47a748e782a2082c2dc91ed00f63df4223904711ce23a61f18f2691cf1634105900a91cb163472748df80624eaa46dc151040e010c80148d987aa1c7a458c3d9258120ee458883b2785235602d93ac91a74b8c41648cd9a221bbc64148c7a79231ba461cfa510d9211e021806d040e02c20aac1551dda101422a47fb886a106c30e920f04691c6e1ed93f68cc715543e745179a5a3b9228ac40f08120e72289c01501ba4cea288c01501c6211a251cdd11aba07a46de4463802a1a247ac44618a9e4f3a166c2cd08c2364c2888d9088c3145428b8ea0859b3aa46ca85131d4900761f0902a802b005438d801d13a90af639890d0803b007400a82bd0bda173c4ff82cd281618fc438846108c6281421b89ff057a173c31f88711d761e3c4c886ad1381118e5028ebb213a1d244fb446193fe0af42e7940b0c7e21f441a8a05086e4a8c4be401d802a0af42f685cf094227fc502801d24f6236c31f887110fa3aec41a846112ca41b4325894d12a63c044a4446193fe281415e85cf0942236c31f88711d76427443e88351d8200542f985ed08c6118475788e50946198c2b189e313e627dc23485ab1d3d198e23382bc8947192c76091d70945192e21b92a289473b0475781a11d76427439f898112de49bc9fa897888cf1dac77a42cd92c2007600e93e90029007600e893913fe0054166801d27d61fec43987d510fa20d4233843727f1119e9f58015128a381475883ef084e1cc40af83a107460d844e8843104fa4a8c4c2401d802a23a400a82cd003a005485c820b0c5e1dcc4ff84630ec6128c2b093f127e637547308e490b56276a0edc2e30ca9009e08a90ee803b17d400ac9ff03b6198c2e7801511ee1774233893e802b005433185cf004e192c00e8913084a18bc3c486d10aaa230c31e861913e5230e2aa887110ee21f475d87a9106a427438283f30e7e1ae49cb401d803a230c2ee88e6804f005433187351cf900560138015118e066c85c48c7a80e198a402c55526dd198e0ed801d0cc623cc48d8945044a18bc21685550c7e21cc43e885d106a3aac1f989d107a60f6c4db873126ea0d843689045130a1064951842f1009198e486801d03b6) (ReplayFast.packedGroup 6 0x15543d6444b889627ec475843313f6112c09388eb124a247430e826904ca491c4bb87ab12b2031c493c94708560c72492c127259609a4135810720f634846cf8415082600941ac48eb924a23744a544ed8c3a106c9b8444b91d6089c4fd826904d62494276841308962502276c9250866049c20a842b084e114c1ac8005123e249c4168d2b1a5e4c4427648eb93f61554475861d26f51fee3fd895c930f106c9d449698c36259e20b86629277186431e48fd883218649b848ef883e4592475c4370866266a468c41b1ac123262aa93b48f2310b431784330aaa23242fe85ff0c32186c3c8909b20f2230436888350f324dd4229841713591e4614a8447086627343c88a0d13d626cc397841706ba3bd422988d3130523262aa8433276a28023c8c2650e620fb49b944dba102111c224842f080a26644c488d109b61554331863d082e21f44c3883521963aac47e44db8c32186c4c992c513190c76372831c88971554217840520f24ed4368861d0c321e6449d402586ae10bc2258445004a136c4b388eb1332498450944db89b6252c4648969123a155430e93b489b71e4426d88d111bb15549f7402587ce099c0098025248242e4398872f0eb61da40cd83cd040e3f9a3c8c3e704ce34cc47787910dde22fc9168829034246641e688dd1a8b1d6c77a4d33a0f6106c26d8f050aaa031c4d4444b86a2112a68ec417200926a690981071de525de20d8453105620b476087d5046a18744b38999242623aa495c9250dde250247fc6ef2459235e2e88300902f426c4c747dd8faa21cc794475f8baa45e238ec5650fb916ee1ef91f885a720ac7608ebb12e504761338013003609ac1328021023a0fc43c3912526720b4c3b489d526e60e8c10383c709da1d8447f44ed8026008407b892b11ae49144bb42d3823a0fc489282650ed20b4c0af871d0ec213b2169c11d07e244943b0811d07e21e1c892933904ce36ec10383cd11fe205c46b411d823a16ec169471d8eee1dcc89242d385a638922ddc7690eda4492169c2d3004a004c0ca8dbb0b7615cc1328df307024e6c84244ed9be638947138e1d1b7619e4383857b07021c74842411d85a60fb4213811c85a7004c00d802105a60fb439889d485a73474276857313521d7c1338013003609947128df30eca1dd433c8e2705a6387c38380b10e2a1284691c89d2305347627686291352199432b842d0f12459c37349a9804a1cbc96c499f88363f949434973a556492485849558c3a11449c0882b1066031c7608829049a18f40808543028d23e61338269089223e2488c417083225ca462c0cd045d20de2ee8a048b7716ec46289108b7716ec41b89ac929f10cc69249058c5e08fa124c249133e0f6c48248ff91fe0edc6ca8de2876f0edc6f08e7a91ff3a146f08dec91f304541a248f58dca10ac9ab48c591fe05bc47a483782ca24ea40cc2670036009413581dd253e078240bc26704ca001470a8e011be61da43b08e25222e389a3c8c26704d6463484d873f11a211147fa478781524ce23afc2670026006c1328fcd22491d7638883868ccf0f9c8fb45c3888a407a2ddc16702d2249a276c02525b1136e4a088c524c22492255c1cb0b39100e3978ec887331e748a34293883e48e2124c3d507b223fa08ec013004a09ac132839f073a1cd40cb400584d609941f382490e220014213839e800b26a414982490e220f9c002812700260094132802106de0474057840301ee03ec31683990956136c20284ed033611e483844db84ce09ac3ab83c88957099c009802504d6178c0cd84ed080a0f242dd83c68733049c009802104ca00141f38249080603dc012801b05260474057839903ba111c14a4399824e0f9c124826504ce09ac1e38f7f088e0e62201cd7906f635fa08ec29307ce049c1338013003609ac01080b122d204741f3826b04ce092414981270026006c0589169080608340e584db04ca1c446af81a104d2099c222834f0dd20d1414982cb07ce09ac1e4873f0036197c24e8127002602c48b4807f000a12ac9178983086a4874a0244ab92aa25a425584370f223af409944db84ca049c1cc440387ce099c1358293024e004c00d80b122d209241328f7f07334b2c1cc895d020e263a1cccda106f6366a149c3e7024e099413382cf05aa09ac1ac84450ec20f22124c3e7024e099c1328399088a100c1f3824904ce0a4c3ad83cc8527136c0938013003602c40f383a9000a0f9c1cc8447088a101432f826b04ca081c0e5839d093a0a4c2768d7f1aee36046bc8379102d13b6009802101ee3fc407d4293824e4b2c13382651c0637c46ce82931b71136e0938399088a0f9c36283592249100e1ac82ce85270de4149439984920f9c002812704ce004c134826b00420ea41e483c7052a03dc68e84131afe09946bc80130ebe1d746c28fe71b0e0dcc6bb8399040e3e221b9c3791b5607e440c429584d609a4112842d082509267128127002600840028d8b01ee351421682488527253c0838986800b001406680c71e0a24d2002c3e70009032e0838836800b0014065812706b23852002c265019637d401b82671c0634cc32f86570cce09ac1d48321088a461c4bc83c9000a1fdc79d82771c0e38cc33c87871c6d00167d98295052638ac34c80050b8638c426d8d5c823702bc93340cb92f6032c1e9811b019a))))) (q (q (q (ReplayFast.packedGroup 6 0x39a42608d69098e3724338869f111e384a34fce27021219ae1598e388a831a641b9c2b31c25042634f8e55010e39b473484c11ad2131c7138dc9021237fc48d901906e6384c34983a91ce60cdc78a4109810e39b473484c11ad2131c7138dc9055a384c34c8541079e22347cd866b02111a7e6e48e69098235a40438e6d098e017434f8e391f4e4f2a34fc0871cda372473484c11ad2389c34f8779857e37fa34fc1f711091306734812d1bfe130471380871cda372415a82c71c26406c71c46418fd2384a260c0871cda12c42608e551cc2447447c8e6f056f1bec739412d8582389a084ce750f0239ba044c58b0d1d021e713898d1b921a7c04487791cc236cc096802f00ae0b2416182b71c7237fc709899b06f2021c3d881091e76377c13c84d70c823954479c4af11e51de682087791b1a38e401a82cb1ad2266c16182b71bfe0de413a4089811226361658d68811339a434f8db31b9201fc02b802f03ee0b2416182b71c72087c6ff837904ea398450884c3011226343d88e551e76133413c8a210cea26640a242759c2636cc02b90411b1a4f4c3d887af1e763b4413a827904ee0bbc3208e6f052e44aca08498d80ae02243d78e0d1ec20adc709469f9b921a7c039806b00ee01d46ef8d691caa384c017848f13191a7e34f898d8ee639a234fcf450d3e3952448c2c31c4d1a7e34f8dff058a35a41588e131b9207dc01784b31f311a7e6e4869f1c26221e15b8e268d3f389c1658d69110e395426688911fbe134c2cf8e731cc21a7c1648e39135a3e4c261898d1bbd221e713803b0d3a398409d84df0ac11a7671382cb1ad2221c2578127026e235434e8d8d0f6239cc79d833b1f7209dc73744e39c4e0b2c6b480310d06003403980771bbe39542478e6909c63ec418684891b9239d42b981e9029e404a443ce2710f239b41658d69059238e444384a1095e130c72a8e6911223f7c7d885b90b3e39cc6e493251bbd221e43c8e6d1c4e0b2c6b482c91c72266c018805b011a1ec43d78f3b1c1a40e473a88871b923b7426689b39ec23952443c8791cda389c1648e39059635a4018805b133602343d88f3b06f23ea413c82ef0c82221c1908358935b389c1658d690062016c4cd808d0f5e38342cf8f5f1e8a39524cdc1fb03ea39a47d88dc890f3389c43c8d8d017604dc3bf890d8e0239ba43cc1011a8e352c43c8d69098a04bc37f890c90f31a643388e2700d604e44cd8e55095a26b42728e69015e0b1c71c88792032377c6e481510fe926b60238e2701620b1c71c89ad1cd23d2c1068fcf1cea377c4538dc8935b1a6443c90191359266e0238e27027201ac34c8671227a133c73980b10dfa0b1c7378e392126266c73484c1203245644d6cdc9040e377a4cdc4cf0bce31ba4ccc8811cdd264e81c876f1ce926362dc8e688af319bc16382c1056a38e46ff8e1322b215e47da8ddf11b7372446d888a931320ec3d98d8d130700546e449778ea20da41e5496d885a4d9a32dc25504a6181432d4585890e122429585230b0a18523fcc5b50bed170625e85c08023004400681e0864f0c9c9d787f920b91f763ee857092b311141718345054e10ac4ac8939045227224acc42b088a0b8c6968f471d51252e20d8d24928f0f5473b41ed883620ac4168ec10faa3abc0f68232870b105c1c2472587c61c924a0c5d113ed24ae31689fe8e37179c8124477882e1c6a01ec03d08ed249e25b8d6e924b102c4e5491f87ae46c218ec42b063912ae1f484aa8807189c201491d8c623d92488c0111eb119ce2138672872708241c94063895a018a294c62b271d104620684108a1714a428546df8dbe470247cc4d51f3923d620e92d69017016c405438588620e12392c4450e4923862198f708faf47348d04791884a276a3c3c4170fad1bce20b91008ccb17cc846465f87de462226dc5351e090eae2f983aa88971cbc90d43b3830a47aa1d5c72f085a06143cc91c706471664440890485a74f9c31d426b88561b9483b401b9a5a09a4135801b258d0926214940e824b0b4c88740218042432c48840218832106c48f401b885e101400286650cbe006c47c84470de60084110824908361144416898f1c4634bc1338e01088e10bc1918d6b0f3a093c6e783b30dde2732010c6650cbe001447c86f3049200844958e228043001433286570c5e42048b386e70756385200dc01b11ea047200dc0050036111412489df004224d4840811c804310bc202826704d2099420d844b232e1144063882b062a3b0475d84da8037199432f86f104ce006c01081251ad6263a124c3d304d209ac08e8787210e092237ccec31d5d136e4a389731305112e311938087571db43c44295886a4b4c3534005800a2382095c6f9216500961ea835d25e100164fd80051e0a031c2168295025610640128005052a11243c884db12d900960028295024e25ec2aa880f004a4a02095c42f08a620ac41888331d821f04414812b12ba15549d98eaf026618fc30c81f113de0904484412b90563aec22488171401001649a8269089604ac224826b044e104c2158005024e004c01080f7082a27ec133861d123a35ec11a87d5105a0fcc22983ab13792476066897a863b09a4132831c8ff71cc477a412b926a27ec3fd89fb04d2099406380cf019a04ac49389588257106c21a93ef08a604ac90548eba426) (ReplayFast.packedGroup 6 0x3b7473a80311f6239a4261808d0f623cec81c82c91c71014e0298e13005a221c7364053807600b47368fb11cd212cc02980310d0601446a4848f0d4a377c0438e612082137c81685231b1a122473785870cea09dc17b91110fd60c447aa81e71da20ea4093812920ba36cc19082512531021e018803b005a39b47d880871cd1014e018803b005a39b47d88e690d0601446e984871caa137c73080531c26021e24786a51bbe23cc6d980730d39014e01d802d1cda3ec473480511ba639542738e7500a60aec71c40538cf200c488d837b20a100b601680871c2500b601b84a100761a6401680530f621ebc79d8e0d011e11e40f484dd099214bc2968e691caa36347378fdd04ee377c1c98dfe83d300b40f48e61011e014c3d78ed1115e0c843d88f3b00fe00c418588791c4e0bbc3808e6f0a6a05141ac408f80a60f3c4468037094200ec2738e750cda414a029c05b006e128403f803b00a637fc01888d5011a079c04784dd099239a472a81f11bbe08342738e751eee21b2106c15100a211e4297852b1106368a047ce6110f22842029c2bf005b1a6401b84a1007638e448d8e271bfe0994029802d1b1a0c247c190f51cea19b47cd91591112377c7068015011e14bc09f904b20de03f2047c4a100fe28447b0808f1caa07ec2658e6880a71a6401b84a100761ebc1e78ed1111a3efc7cd8ddf1cea054427390f5101e014a016c02d00b612849e191191cc2137473440879c4e083472a8037053239cc1598e39042639a426e80871cc10a661068e55053239a4109866a853300dc26e86ff1cc1084e0fd8885055a37fa106c0370992398424b80370992398471380879f7a243201bc03b00a23b7473a866d010e00dc1068d69042637fc01890391e76222c14c90931cde1bec73982b71f0a395403e8f20856f131c25a84c51cd239549e38e608533084c6ff808700763b7473a820d1ad200c481c8f3b11161fbc44f837b0ae6163447b84c71cd1084e01d8edd010e0f4c35c868f0b1a1dea106c03702130ad4713403780763b7473a80870cda384c106858d0d1e37fc01b91591236377c6b48207021100de01d820d0b1a1a3c6ff8e13010e3b7473a80371ad212d40188e552072239c3f58ddf1da23efa01bce13007608342c68087042204246ef8fbf0fee3cec01b410980a2122432b815100da0424014403780760834108858d0d1e37fc7138051212639bc35580871dba39d413b80371b1a02c429784c0841b021c1e986b900763b743bd4037858204f46ff8d8d006e40e2043ce39010e07a615f8dfe810f38e40438e130566389a084c0510d563e1c6d140879c72042401d8edd1cea19b46a38d4b0d32389c1638d690062016c0438e6920a60a644458889111a3cec76883cf061609e414b808d06ea0dfc21c82dd03e20eea043ce27058e35a402d8699021200ec0288d490426163435590931cde0224043852f0a4614ac0a88d8d0ff2377c13b91111caa3e5c3f541098076352471382c71ad2131c25a84c51cd2395473082130b1a1aac291852b0ff102263808e60810f01442c688e50d56065c1c8852f0a56090a01dc2b71caa07a41068ddf011200ec71c8e27010e39b46e481091cea413445385891ad104260f482b71caa00ec71c8109010e39b46e48f4b0b1635a434784b527961fb46ff41e9856e39540f4803b1c7204240438e6d1b9212842728d6927960f3c4468f9b0ed639d2106c20d011304240438e6d0ce219b46ff80891ce9083615b8e55007638e408480871cda37242db8dff1b561fc41e7820d1cea3d2c6b484b52795083601d8e39010e39b46e485b71bfe36ac79d888b056e39540f481091c4e41347cd8d69095a011c10681411cc116de15b8e55007638e471380871cda372482682c11ad10ade01d8e390212389c0438e6d1b92132c15b8dff055a1a3c709858b1cea229c2c2d3bd1bbd0ade08484cb007638e471380871cda372415b8d69008e3d2c73a85851bbe229c2c4c2b51c251616106935302821abc73084978dfe39ca15bc1e9007638e40438e6d092e384c15b891a892f042426587e883d300ec71c81091c4e021c7368dc90d2e1a643498e551c2639cc26582ad208e225c15a83371bfe377c2cf8d691e2a36ac02c81e9029e0ea43e4403b9c4e021c73685411c4e0dcc6e482bf1bfe125c24c8d6900b600ec007800d009a36342c28e75210a1fac3f88ed1079e0a5c46a8fe10642049c08f8db28b0b1dc4084403b857e37fc0438e6d092e12646b4805b1b9200ec0848d471a9616146c685891cea1a2c2c584890996137472a8e61206e23cc40593c28b13021c73686710b1237222c2c2bf1bfe021c7368497093235a43388dc90b0a39d42c4cf41210916160438e6d1b9200ec084868b0b16122c244852f0996398472a887911e636ca24cc2c71c4d125e15f8dff1c4e0adc1638d68856f12840438e6d05220424713805b096a131472a8e61056e003c006804d2226363424b87eb1da20a5c190902f2821125e0848dc9210a09dc73a91311cdd0ade0848e271a92454c73782b705de0bdc6c6886f0a5e04fc327904f256a12642c485b509390ade8a98e6f010e39b46e4803b0212352418587eb1da20a5c19082b70d5e1bd424b86510b6e161215fc2bf1c4d13060388e61095a3952084ce27021238e43bc80871cda389c0848e390a82)) (q (ReplayFast.packedGroup 6 0x10dc0109291000a099c134808f0dde24244c78353018625ec4ae8419254622c441585c31379023e5008437000a27ec3c788bf118220a441a91992546277c047897a804300845008935083610dc002845310563aec1aa88168043280421b8005210200844fd8453106620a48cc90bb13bd042639792168187099c1348115236502fe20b8294811f03b418e408988822322034cebb1d8201a412540878ba23492034d0912319018622492c680b718a449f8ec880b318ac3c440538232045c014899125d100e61e083bd082500ce3369158805b017c05a879a8027004c736802d1c8e00cc25f8d6900c200e471c8033094200b472380131cda12dc73084a71caa02fc25f8d6900e212ec7348e270fd205047098fcf1b9236ac3f58ed110a6161201cc0131cda00b47238033097e12646b44033805a391c0098e6d0cde014c6b48033010e39840348e3900721ec41e78f0f1e7622744468dcd115239bc6c687811cea40e47cd8dff0c8a1c5c1b785328073004c01680530072021c27d84f51cc2391c6b480331cda4f446d980770112016c70986b500b102260098039005a014c04384f509f635a40348e391c8e39b49e28ddf0b7200cc73093d11b6602349e181e703ea363440c898280d3004c0168053010e39847138e471ad200cc736808f00d2222c4468f0f079e45542a6808a80d3004c0168e2700d2391c7f68e6c810f014c6b480891caa017404340899c4e00b472380531ad200cc01c80131cda134473480890d221a6434985411c2639cc71c833700fa3ef40fd8f151e320ab473790f31bfe45346d98057209204243d84089805a391c0098e6d0cde3d4401c84d11cd2004c736802d1c8e014c6b480331e9239d471380891b6604ec03b812d027a363482b81e703f607c40fb8e391bbe372404783950566054470988af1fc60c841d4811f02423eec00782510b7e066c0618f88827b389c0298d69002639b48218f631fae384a096c02d1c8e004c8998e6c811300e42688e69002639b40168e4700a635a40198f491cea19bc0448fc10ae63eb40298d69002639b40168e4700ae1e5c6e48fe1209236340f381fb03e2012471c831f1bbd02260098e6d005a391c3378f0680c73b4c12b405980b23c642dc8dde80a7389c0098e6d00a639bc096808880a700e40098e6d005a391c09e82c11bfe04fc73982b51c26014c0098e6d0d3200b4723803f00721e0473a8f491cd2136472a80631b660cec37b412d8072004c736802d025a391a09fc0131cda00b472380390dfe04f6730812d89d615e47344039825a07a472a802d1c8e00e46b48033002639b444683cf027e04f4730413f841a36340098e6d005a391c01c8d690066222c78791550a1a389c09f855c841b004c736802d1c8e00e46b4803311163c3c8aa850d111a0f3c0f48e5511523f847308db31f221ad4709805b0116049c2ae41e9805a391c01c8d6900264d44736413da7a236cc7ef8496825b00b472380131cda19bc7c286bb1caa02fe0098e6d0d321902047c05b06e501a600985411cd900e60098e6d00d2395434b80391c2600b472382af057237fc71c808f2772406446d408f9bbe019c043c0131cda00b47bc8e4680d3190401cc03900c304b46ff4039802639b401c888b00d100e601c8e5500e2389c0168e47007e004c7368d491e1e3cec8aa830b0a1a0bbc04388891da207a47378f5d093a018473088a91b1a010409e80fb01fa02fc85c823b0af216d47344061852223e47c88db300c2023a0f4c0131cda00b4723803f02133cec1858f0f0db24552043c0131cda01a60168e470cde414a029c02d1c8e004c736866f108a415201dc6610dcd00e60168e47002639b49df80131cda01a47d740138076004c71c82c91c4d004e00988911bfd004e4438e1300b600b472380330cf6014c3d98dc900261ec43d78f0f1e763834891827920720bbc1b88377010e398401c84d3136500e673a868105de00b4723903b0a1a45847068ed1110e384c713867b04be11646a38d4b1b66023c0488e6f00720bcc3698d8d027e4ad479c8e550d4a41747af8795064a15944138708811f384c73994112061021e0168e47207614344438e131c4e016c019883b0972363473780490cfe244c7398f571b65004e4438e1300b600b472380530f6637241e9803300fe446483e808d011639a46ef81e7024e054426b8e55010e3984508898900262064801859f10863d7a043c02d1c8e13a44c987f11e7a405481d4053910e384c0168e47006612a425e8e551cd2135c6ef876f03de0eb482f8e74806f17d410f402d806e39b4016803b9ad20b2c7134037807637fc0168d69006e138473080531caa021c4448e0d00c636cc43c81091c25021e01d8dff0ce200dc25080531f0a395201dc037005a35a401d80871cea164427390f50736203c0578198810f00dc25080531caa1a5c0168d6909ca39a40438ddf11863f72043c02d1ad2021c1578e12810f00b46b480370076054410380871cea19b403684a100a61fd472a40878b223c4a029c02d1ad2126c26780371cd900b60298dff005a22447364053807600b47368fb11cd2014c72a84cd207e384c81e8ddf03e2021c2718f36810f00ec0168e6d00a6395481f8e27099a3b7473a8031010e398413a82c906f638e2043c03b005a39b40298e55207e384c713805b099a) (ReplayFast.packedGroup 6 0x279a2c4c9f50ba227c2288c2412192101c20280e301b214422bcd0b701d618b497681750b111576412822312bd14660c19023215e0b240e48093042d022e04590ed030205d432043f98bba27c20dcc6310ace18a4112825512a63f6c0fb411d885241fa045c1c521d643b408e840b080a044422a932305910026318864104aa19644a9400387f227d43348a0313fa24dc1fc842d0cd6000c00491670aaa238a004c0090fb618fc43e8835135610dc4f3890a801318fc0af887310a227c422c845f0c321602003c0511dba424c4b64003886e057c3be845908be117400180070c3618dc4388873104a212c28c86d112da139c3b58d4c800f241c2db863f13ca21f43ed883513ce2692001c15f13c2186c2a5854512161df42bc86490012001c00186470c7638142ae887507b2020c3a688ab0f6a1f3404581b903fd19ae85c89368cd327f449b90b902be06144f885b788b2117c2db46618ed625b232dcd5312d9196606c81f68a3715bc0e7817b0f7513162b3872f0f321794774448582be4f621fcc93713fa0fe44f0848511c6116422e854b0c36146c7824485898a42942424657815208522d6c1bd038e0b22288d1390c82099c1294485898a0fe424290b921fa05d430f85ad12c6191450789c30efa1d2428845ada172057c22c845f08b6160442788570b5a257c85c817521fa19145018749137d187e2658a090c3e27a2271c6410cb512161fc865709961214840822308b225fc85c858502be34e427144cb8c32186c4f2448587f2195c24288710c751216111845f08ba2094242845908b634e469e8d411a3e412c2658d27239a0bdc6a1448588b2116c0718d391a7a350426584848caf088c22c845f08ba28244f490b90b0a187c0af8581109e34e441243f9a1760fe22c4c243080a1904129895303821624133464182221902322d0ef0b1a190608680288b87061412092ed2192101c070913904ce00a420285f32466094a2dfc4490476094a271c45908be117430c84e28b6f18642c088511e110fe61fc89fc8b6b0fa41fdc29b00d10fe626290a507f2117c22e83ff080210c421a8433201a18644e1896304ca26521fcc5b511e2117c22e85550c7e21c443e883508a60fec1fc88250c32283a2dac45f08ba1df421b88e3075627c430c85b4898b131448545b58cc60fe480645918b1a111c314825304b2073430782c9075a162a2c6c11121d115e622f845d04464032288c45f08b616b428887a707fe22ea262c4c5126d157622f845d0c76164443883fb07f22092262c9fd0aba15e44f881a7035216dc1ed85b50c3613144ad90bb100a232a262c1a1098a163412944c5834e06a42db85b50c36111c4dc90bb098916de83781a112a2268477f858d885a42e410980770b191316216879911c616dc372880503de0f6c2aa863f10ee21f43e088350266131406391c312e916de837880507b626922dac41707b6164622f845d05a60ffc200900c8b1b116422d8e3b0b1a392a2aec9fd08b6117c2d787a710ea18ec30d857910be20d42ae8a0f13ca10dc4f389af0e623bd4951897e8abb27f422d845f0b5e1e9c43a863b0c3615e42c8885f106a10b42628a03086e279c1f983d30f32157483586e51349131695183f31d5610dc1ed84c48b23116c22f85af0f4e21d442f8835127a250c21b863b0c361cbc4988ef5254624822c5c1411f8d162630783ac8b0b10b431789f3120a0144273848b0d0e25b22bcc57913f912761f1849c8af3280c2c285730b3e116422d8d3f1a7615e469b45858c321df422f845d2019146e063851b109621022bcc4cb0bed144622f845b0a2115764ba906f12fd15060fa80290902165229bc73b1de914ae2d3918c8a471cfc9fa45139f1e171c3a98f908a23122442c44e390921602270c04700e202c226ec4370525135e05581c51f1e1d9410e44d383521e1a268c47d21ed13361b0925a89931b444b6430b86a60c2a263c835280913164da90ff139d130e05582168983057c10f44bf87a6087a25ec0ab043512e63189082865b0a6c1f3844526120cb41a744a78476096a1ccc4370efa0b7420c839886471cbc4b691a9064512761b092fc89370e4424ccf0d11dd125e41a8eaa8913117422f8820890f105c0b291d48783189439793a10b2614dc2b483bd8db604b21ddce2f0762375a1d6c2c91ff603121d2c17505910e6e1a89060872b1a9446f848d0f5d0e4e0e190ef042a043408881f482ab08940aa86148723186c351437f885a4d221bbc41926e10dd601481950336037c98643738852090a1b8c40b1df90cde08a8348864b1d24702431fa4be25b218ec55521c5016e02d831d155a05bc588431d82ca05a45c2405b96ce2bcc0b38ca0800b001402d4053800a014a185c00512b100560028014861300146c942f3800a1962164c0050a210afe0028512857700144f142b9800a1e4215bc00507490ace00289d0855b00144e04299800a26da13ac005134509a6002899084cf00144c24265800a260212fc0050e4909460028868847b0014400423b800a25f2109c00512dd0836002894c83ef00144a441f5800a25120f4c0050e510506002893e827f001449c413d800a1c9a096c0050cd100a60028028823b08f411f84050c0a095a061c41726e1006e22088bc800b001400d811c811f10948b340218fe63b0c75540059402))) (q (q (ReplayFast.packedGroup 6 0x4e7c952860d0ad2050412d812d00f201ec35b4709885a1e643688f1d089241bc65e83db07e6201441885cf0bbe1ea41918cf30e0a05f423c86b904764e7c952860d0282096c03d806d09ed1486684861926e214843988d170bba20141ed83d9197a1c2466f453b95363114216853b254620c441987a9105223ec2ee88cd1a123a8438146af98a61abc607861920f23a8462546d3902e1b4c1818cf68da7155461e8c530c360e44369937110e221f422484171d7620d460f909d1d561cfc2dd8c2c902f2b741818b18835f15ac0d7475da54a09a2181d199083221cc43e885d106a0c0c355c3fd25450c0e06886d905fd00b668783030d5600b454d8555107a1d7430e86190f7649545cd475d8f361f3c31e841b082e21c443e8b3b17462dbc7608ebb106a008484e92af07e62dec39f81a107a640aa1adc3e320550c0e35582e3005a2a6c1138449258e0d6c1818b27004632ec5d0841707b635840b283f3019e20b4681880d0eba3bd2181ca9b005a155441e842b06061b943158ef50f324dd43b68199102d20f655a84ed1651205e29088490c3a2dba181ca9b005a1aac2aa83030f76148455a8b1909362bea3ddc61d0c362e32181c555044e3b943cf8303102d1aae355802d15362c9c647802319762e8421983db248e267c68192551a291aae54d8555005a2a6c35586e50c563bd439793750eda06643dd8417109220f4575484987b620146de85dd226d1eee62e8cbd282a2dba355c02d15361aac63d8b8d282a3412355c53b0c36491c3dd402d9a1e00b417086ab153521163cd884519522fb420b83db13ce44b4402883103e24a2a422c61b2332198c438887710fa105c76087c1106a2f44757813303de0fca40cc73124824a02355cb1f0aaa089418184970a4318f443e883507e60f6c65843039dca0c0c24bc61b19ed0c0e31e8cd1092e21f2065c6e30dba04b2016cd0f153615543558a9b06063c144079241018e1cc40168b27191e300465d8d1b07b6032a016c555005a31ec5e28d1d18b900b640c89a9082e00b2181ca9b0606323c0118cbb1042346a181c22708561484223880b1e0a4904181872f06ce4b62405c3df04fa0d8440591b8907b19fc5944819997a2064654483b87ce1cc48d145218c5e1484372937519063444413ccb11043105c33f4521953615542908aeb163220645944521953620846348c7b1d5614841c84821953615544108eab105620cc75d882921364664682482199be332440cc61b2825205e55a92471631202e28a908f24d20b940bd802880c7112417184290f9a018c2df823b04ce49e412c4063837605d40314801883e08d23fccf0d246d1fde30c93b28fdb01b40f247258312086229dc4370e4911ee23d853a8f9b10a4985479197ea401467b47718ee21e423e4cfb721e11eee3dd8ba28f7b09f416a876907451ece2af87b28f772e840448b608f673dec37b88cd1cb91ec636c88e08f47335c0108bfa8f3f10dc2188cde8f3710dc21a8c028f2f1bdc4668e22805b19fc6014003800600b2005c00300151e5600187a28f23000c4324787800620f2326c0030c991de600187948ee3000c3cf449f8006127a394c7f316f51c9e77992aa8e4b10cc648470995da10941b083e3212a427c48882750e0308ec95246f58c360dda369c5550d5f314ca098c0e8d57203c940469f87b2474234ecebb231a1cfc76092af03420f34153906306ce16da349c0af220d1a4685c80151e0919fe21b8eb72135055e0ab867e8d1f42e40ba8f0521fa16fc07082668d0310cc3e7467f80f20782335c4430efa088c7608ebb076a207a334c36107be48ba170c2e306a242620d7c17d1e3502de3be84350446105c1ae9235221e44b4375882b035e3b0440f92ab016e042c3de82e08cb7103483140038006280a32cc0a9028d162631d88730faa162231ac0a9043512f62f884bc88bf09f48cf445d8e6a485a001c45f08ba27f400190f9086e20b49fc436986d244ea30fc7530e9e04b22c4c2330abb057c2014527a57209a227cc6e30f11132e09e9216897310cc9234489885203a412240a381462b3404c802888b7155c40a42398472063c0dc8015042601dc25c445984d2094a1fcc63103ee096a001c00313f9026e11d8258800724dc001852707f2000c29385890006149c04d84890c3e18d4265845908b642e478281750b6e124c71d852f1c911226293809b0912132e003812708b215542b08e3c8913000c501809b091215543be845f08ba18f42ae88708913173c85c81c51e0a43f48768175017600a424990a325ed026e293800301360fe61fc890a8137280c2938003013616243be88e32176132c78290b908b242ec1d28585092634dc244846126f9026e293800308b2116c04d80071c75026e216862f0b9e116422d90b91e0a05d471d85851aa614bc04d910d09f1001e216800721ba196c48246478392191a04dc09b0c8f3c142dbc0e101e200a2293ca030006149c852890a8a4f175c2ef85cf0c8e10b43cc872f0c5208944fa85670fb6164c2db852708f218c44ab45b78efa26ac2db89e08c8f10b43cc872f0c523c1432c89f50fb6485c3234659910241c44ec45b78c3616dc8cc464988f2155c9d085388c8f110c111877d08be11744d589e113ce186c85e44d18c5207540fb814109a116de22f845d10e221f4412883507fe) (ReplayFast.packedGroup 6 0x1b4c93b80cb118611541b9815f02f6015c189849510ca172c4eb81a103b2285c10083d91489230e28d843721161ba445e835105c6112493e8346917b1bbc53648bb9b221fa4255487f886e21c443e917f10fd22be54985db150d22ae52385db149913361f184cc914f28942ee8a98912f28a42ee8aa09123181c814488f886e279a3dec3ed0f79221e3b58777074114260628ea70a12187a442cd71124e35b474f487990de2c341ea8afe8d831af4360812c8e9f1d3c3ad87f6894f1124253486f87b20f6c64e4849a5ea21243cc413d8ace04f430f847f88fe4e7a436c4910259214e2aa863c90931b8c36e861e8b830b8c1a885c08d2318c408b869104751c3e4b686e30dba187c387812c902f010c48247f7819625b21e3c367078d1c3e2b6870e8d2315bc83445c1885249721f5c1cb00390d361f5835104fa02641a64375882e2362183c1c90fed015e06f805682a71864424407586ce4b1a036c075101e205c183843500da41bc1ba8153061f186c67d4153886a33ec65a854b22d6279a036c075102e0c1c407815306de49dc3178f050b0a1cc49ba80df00d9054e21a880f21724b640a983750b8220dc424830e8b8310d4214822510e221f4760883524261fcc4f38c9d18c211146d74375963625a457f430f906e18f42a58d00860f205c03a880f0852110c2e085670c5241bc7b6918f0bca0dcc22a83750f321cbc183830f0b26465424989d710e20e4458a882b10e2279c1c88ca48b83205c03a880f0c5e3c142c280df0b820dbc93b873126ea01b615c92410dc61b74189812d0ea6125443285cb0d2201b442948658bd21dcc9ce85631cb238f46fc90211c91170685c880f044a4b640a988650c32186c58b926d004231e42e08cc690cb42e496c8153101e0894221886524da21b4438887d1d8220d43f989e7192e31642e0c4450b8121b61c88869906e33d2432c96715ed214e2af80b29033152c58a4075902e01d45fc8555102e01d4407881920de214c21b866310bf186c5f44819901e2134a09937126c218f420b86e910fa20d442f8eab10322ee47808bca90bf203c40c8abe847317746864075a1fa08e4318884f0c5e42e478280df03ee095c12a86f7023e1c4c03b807524ee1cc49ba86e30dba0c4c09693730ea61dd435b485987b61774169484f8c62112412c8257039e08ea40bc5550f9a203c85c8f05102e05d406f884e90a7105c5e7484f9c3617ac2b1484d8c32186c5f548498c363402422c54b17d120f62b386250cc917ae01485ed24621d942f548178f9a3c1406f90b902ea00a40e485ed24821db43ad821d00e2172a3fbc1bf00511f2e24984f28bd717ac0148309217d1ece2ed92728f5b17b47524239885218a42f28373047211523d1c0df018a18241b9479b8bda1f3487681c524ea24747c780770c0e00a405d83728f2f1eb490947918e7e495c1a4438d84fa3bbc18c8781240900ee1c6905b12da194c01d4713803200340cd470b9652177468b42ed803e054c1764709a19a14cc4b645c185c64b1a290c2a71165125e31182928797055c1a243bf909a14721dac4191a490e1620c85dd1a49090630c861b19f900b60168d0e82e3105c21b845310563aec8c68ec1255e20b440681710e2609c41c240ef888a0fa498783ca80af03bc014402d805a2a6c2aa85210aaa10ac120862b0dca1e649ba8057076a4dc430e861917350ed620d841716dd015e5d18cbd0c3a438402b42418aaa1eec120937108362e52120c7bb0aaa34145d1820ba1c248da02bcba30f26345a016ca9b005a1c242aa805704820eac1da820b0c3234221dacc531a2e10643fb42418aaa0ed424b820b886a10b41bb9371274618f420b887110fa307c760883503061cc412583f321b60ec46164057953600b41df87090aaa015c1d58d110d1e2ecc47e8bfa80af2a6c01683bf0e12155402b8bb306062fb202bc62f085a089485c90cb0482099422481751e0a47848c985850abe094c6d380bd1c7a0824103820b082638b46b18e570e16015c2e08e5e876b314c1818d0482e33aec858869b0e8606ac1da864d02e21e5236bc6d704e20bf21dac41d1d7642c434d8ec10e8645fc1da81ab07061c9e13782710ee11c261df82e1005a2a6c03186d30e12186c65484170f211c2654d80630f36198c20b8cb087973c141e580ef06ce00a235cc74303561dc218fc6b90ed20c7a369c62f03061cc41f7937526ba24121dfc3bf06b21e5a1dfca9b101e1eca0dbc1b70f96002a016cd0f153600b41df85550a411abe21b853b8c3a1eaa290c52121c62e52290cb4f09da314a1dfca9b0aaa00b429083bf163e3c14063879b153614ec951882b106220cc76087c1105204cc47d81f11d5e2fd229dcf05018e1e6c2168a9b1766314c357872700420404616853b18961a763cc85290da21b6c449820d0dd20cb229dc4450bba20dc402887107a61a721dfcf05217218bc2168a9b23264ad405e8f7d102e155478280c70f3618bc2168225108a4dd483786d10a760efc3d186190bba1f3c402841907b230b21dfc44507c60d841e583bf1efd14ee2aa86af0606238463d45219536155458f8a9b005a1b4c2168c45083214ec22485211e3a1cbc3cc85290da21b6c384843711264a8c374882b106220cc75d87a91052427438288fb0e7e1ae42e785df064633a40be84790476)) (q (ReplayFast.packedGroup 6 0x15543ebc02b06b24a023d9d371153d1e96147804f009624123d1c041102d1e0e365896c8ea71d943bb85ca8e9b1d943bb85c880df09f48ae874d05a201bc4ea80df0b391d3602185151d311c6e30d83728d7b1bbc71f43179e7e465418b468b8a922a5a2cac8991dba1e22023c047008616522e2cb870bb62e7a27bcbf9020e321a273c21f09ce13da0f1c1e31aae35740fc8d648b7308a479a459d84fa4814777457795ce041c563456395d2176c57141d9854e07642ce44838052015c06243af85ca1e8a12ecb0d164a097455c43738a92504a1a1c631038a129a036c6270e35016e398855a80570dcc03683432722016c93b87fb0e621af4241855f117a1d4c72f802b0c7a21c42b183ef243216e436e87830dc6032c30f848b0ef638f41d786a90aee22ac4eb8aa08b731cc49c893750b721cfc9988a3f27de29422dcc6050c0e397c448877b0b8a06846e988df1c7a15dc526456380da0d0c9c8863d10e23aec02d9277263a4d0444b88df231a275c0d0873f0922224413dc0cb26e900ae1b782ef0892213c875802b050e225c6fc93310cf21c1c722827a8ab70e8495c8da286e7156c1b9805b09070dbc2cf85e50bd2158c9ce84830ec61dac3bb87731cbe38f40098e2d1cb21c1c34a868b113622747e1888b27721d3472483b10b723752345c6770e2d0dce2ad83728b0b10c42198a6686e7016c345883b00da0d0c9c8837321f616121b9c05b0d16157c1f7827d0d8a02bc1b993628b0b0fbc2b1939d0b0a1e9445747538abe22f472b468b8ea60d0c2af88bd114e395a241c4830d161f5a3d2c8db26961ecc465434386861d4e02d86bd8bca49dc95686bd0c4e032c1d7875307da3cb223ec47d20391a8e2f292770ace4ab435e80cb09224eea1a1c7a50686187446e841b00b61a8c484490b886e10c45f046a38c3a106c8b287d510e61a8a484c7fb11e22fc247cc4370866321a3d2c34300b613343fd87a491ef10c466a47a5883618744788cfb19aa10c4923455b8ff6016a252c55520f10d0e02d87fb00da016c1a1855b0bd221f441a88711d760fcc1e986c50e622e64252877a8ab701b402d8b9317021e945c18b890ab6395c234876b0fae38f2159c62b0565214e2a58b888687016c03683430ff64d121a1c05b00da1a8c3fd8b8880b701b41a18a3910a6016c08484031522057c7fe919890a701b41a18a7714722a6420b87930faa20b494e8a9e9093057c92146cf8faa21cc42945cd8c362dd21a1c55500b601b447b83430b9a187446e937d0faa48dc758879317d2057c9218bf28b9b105c59b84350856198c802861917124b145c9434391ee016c2f4806d11f2212430e85e9068610dc24d863d052621cc3ea93591d621e4c063815f19ea173458e43438bd234343c987d5105a21cc1ba863f19aa17743ab84471ab6075c8818fcb16463a9c448856d092212ac8a084f9025a032c20783430d9d241e218829291f323dc0368631044e241c30b861b0c322e2447c8b92920f105c4788b988b9b071420186e50c563bd427c875b0eda3e3c93a821b0b9a48aa47cc42b098923de0368b6b0c3a106c65a88f1886e198a02dc05b233a01b402d8a3914ee1af45448a991193176c47b47a59726176c5c1405b80b61af62f285670c4e10ac39784030f323bd4832405b8aaa01b435e805b0ac2395c3d288c911cf1874471c6191725232631e887d106a239c2ed8bf327f62e4a3d2c7a50bb633b23d2cb9f11ba2ffa09ec5e525ea17943a9813c8a27071431885128d7b01b4471806d0d7a016e2f6846700b51af62aa85611cae15542b0822700da43cc35e8ef50dca35143b487211cb6247472c836d0f4a018617180608f4b1bdc37d8e5c8d7b155446491bf268a1e942ed88f101861af23d2c7a5118e4d8247bce4d0f2523c66538c5b09722db2473d3710186106c5b348e58a961e5a471c5e51093238c0e2884891c717942b388e3109310ac42448e38e5e189c74148df8c7a39f443848db9542504c53748cb94d2504c54744f988561cb427c47a598ea339c25c8b868d7b34045cf84b919190ebe21586bd0ed2032c3c4405b8332167c9ce85631b7e1d8c3b9876b0eee016c0098e591cbe38b434a866d0e0e0df438b889b11463f0c3d2874d1b560ec41d78df91baa382479f82af0b722212464c199273a158c72b8dbf00b6176c2ef8ab315f2126c58b44f18d8213c2461ca311476289c0b28a78917b152454846b5885200a402b8181048916162b1939d1cad0dce78a82d4859b02c46b140ef839206fc07740b783b20744014406d80da2a7c036880f016e1f6c397921b06e503be02b8f04816f01b44078a91233201b440788c3059a23243a785850b9e10dc21482ef10e23aec3c788bd06420b8c05b81cb07d23644255844501de3a9c35a897701be031406583350635230e036880f11860b32464c74f0f36230a3a7c7530e9d230e2c2837395220dcc432c833105246622c2c5cf0c5e4dd439886d324ee1b8c36e931d0196187c35e83ed0ef50c4e1ea82d2859b0c4c036880f269a18ec43e88351c0a1cfc21b908b0b0a10a411282ef0abe2a4445e832105c60dcc2f6879b016e072c2228f471b2212ac07786b501be032c16640b7949629dc53f83d5016d0dce21b8a7713ce2892189c06d101e4d3431d88750106381439f88710b0a18bc214836f26ea) (q (ReplayFast.packedGroup 6 0x45494b81d5039e356c0a384370526266c30a89a110d1266e1a9899a9347051c5c48be903d7106c30e843503da18ec16981eb06012686439887d0faa20d4943941907b2331a4cdc2e31d3a04fc3748eef246a0f6464a499590e221f47608835280a2eb43f98c269233246431f47b395ae288c8718aae8d0f0d4c74e813f085622d423141478d0e051c4ca87b2930b261450f4995860628924b1c0d11b051ece343802b028e2b622b1c6d90ac5051e34383970d0e051c4b1830312c6106430d87b2828f186c21b863d10fa20d495181470c3618f443e88350d0e3aac0158c289323106420b8a54931f075c3194147a1e6051a343c1470c621a8400446158c62089c2b385e50c4e1cbc30a8e830b264dd434386c90dcd0a2e3589297039e075421588b5051525ce1ec919692bf1f544ac456388324c641fe895e828f051c2b18ac68d5b0abc0a141478ac6186c0a385490c7a21f441a802b280a2b620a3c5630c3600240a3854923324cb4439887d02021f5441a940515c20c2c1718353161a0dd457f834106322ae21a0cf2726b1051e2b1834110fa20d4221814725462b620a3c563068221c475d918d0e7e42c43748ec12556040495781a110fa20d400482e306a61ab474e840b080a263c4b980e904923bdc0a380cb0ab212442f485ca931f15b489d497395622c148bf94188683186c8a4863c828f3b0475d928f12e60d0415781468f2f106c43f45638a921e5c2b1802b131e2edc1818a50931f158c015861b00120ddc31e887d106a263c998873f1d5616ec5d547978ac60e5c2b1802b0c36002431e887110fa3b0441a8991280a1fcc3cb8c309323186c31e88711d821fcc43e88351d76158c0158009255e46340d0873f280a4fd4614492585360b521e4c29b21860f240d08e41124926262228f5a8ac746644c889890ac6002443e883517b20f6438f8995133310645d749959216279c5e7835304fa09261718248932742844824991a33226242b1800910ee21f43d488350a921d5c84089910db21c0c1f986e907a643024c8cbb7111e16ec5d4498f911e2ea24c6c18f02fa043c0898028931346644c48563001221c443e8ec1106a1fcc21a940513ce30a44388ec10fe60b8c07483531dde325a4c4d199001221c476087978f2e3aba056c3e706aa0a6c0568c4c93074b3c4b04797834218ca2b1c0090ac61e5c8cc861b10e61f542a48983165a10649b88b3e93074a1c758916d02be100c5d84797a33210d4438887310fa3b043ea88350fe63abc4f381a10f2e260c4c49405168926263ab902b07a60f8c88784191685158e8cc89890ac6242c59b887d106a21cc3ea841b250e3ac4228815f07b2100c5ed4563931200241a985170ac52626004898d233107b620d898903da443c3e981f31cf92636438887310fa3b043ea88350fe610d4757824d0f2e04041858b7693133ac420d81ed03f2443a4c2c4312545260e21a89e7130350145a1497f88322cb22b1c8730faa158a4bed07322da308a4bdd073193925de36c89758a921e2c40390a692df177467a478b8c3620a431b412382461e2a4b1c02b1891257e8b680d7253525760158c3892b7034499e492f957a177c5de473d959e177c5f34563979e2cdc2b88ac6863303a4777428d8e7a064c14642e78ac6177c2ee8c70851704fc065831b06320b9c497828b025925665bf916d1861255e5db916d167d254e0f491fa927f033c0688b4a917b464451f80d714c507ae0f58ffc89ef13dc54f459580a21652241c92f0905202e214880a8c931894324448787b6121a0f6c61d03d90ede39f83b680cf019c49f47098aaa46721cbc55511790e2e1cb838a8097012c384495187e23c42323c5d1140906fe0df8646857b0fbc15e490b886a242a4a6c02b00590da63a8836889c3133c270439b85c60e6a2ddc4450b750bce22282f2807b19dc01e432988320ca24a4c6191dd9251621a912c92870f9c785493f8d4a3e5a1a3c449068d24f62108f1e927312ec7a443b58c320ed249bc433086e10d45e4493588320b4a486c433086e29c23b8c02b14b500263b8800918ee2c545f4890d19f619fc20c8417187220ec65249318bba2e4a004c771001231dc5c48cfb11b7106c33f48178c3a106c16947718a921dc22e4c3d90b911dc63b8881711b6186c63b48db95ce236c21a863d10fa20d44f38c5891b710d431e88711d821fcc43e883511b6249e9518c0a91b720ec63248af8c3a186c5ad48178ee222bc5e047718ee20c3c30c861b0c2e205c21688db124319fc83c84170da21e6465348dba6ea1b4483c48178c361f5e30e8b888f2f106c75881eb221d1dc6a098433115e205c3b8863d10e23b0443e883513ce232c3f987970fae236c6118a7b21022dca46dc8db1076335248dcb5310762dfa3b8d41317f111ae236846b0ee1205e40b89138c362c52486c02119891f1e3e3800a9213186c30c8b1691bf106492c48af801222ba465c433254522be4658c771712187445748dba8263122465c61b115e2b9c5ae863d10e61f54758928702be100c64048af8fae22aea098b9882cf261c0b38d0c902f504c59147d788361a022e4c41b0e3d142e36c9078801318c400441f788323caa0aac13f1ddd00263178f0521fa1f5c06c800903ee05542b7850b0cc225b43ad85c88faf205c45e87d6914f29b43778a9e902f) (ReplayFast.packedGroup 6 0x141a0871f10760d841128445084a3d4c31783e304be4acc9ba483b8682186c68885d70c7621c443e8ec1106a4dfc293883b14c6232c538483b8b1a18bc78280d905711c7e002806f03b20d0430d8d110bae18ec438887d1d8220d49bf883b0e3e29ea41dc7911076161e08a83550b0d20ee38f8bd48f23321c21988cb13ce308a293cbb711962f221a0c61b085234442eb863b10e62144293834120de2a841cec36107be09f41ce90d72089149e688861b0bae18ec4388ec126fe0894293844505c6420452892c706ce170411d839a8a4f344430d85d70c7621f441a908114f624344f3434181d20d5c1ef827d1dde14541728275012a0a8484b41d980de00140ec8127005a152c8b988730faa48dc5cc41d980de186c00281d90682149c5d18b7f16a6175c1ec84311269149e20d85271e5221cc43e87d5106a49644ac45278f3e337c4b98c528683001403781d90c3634442eb863b10e221cc43e8ec10faa20d49bf895706822d4c4658b650f220d8421391b905d20fcc1e987310a4e4b7a3c8c61b1a22175c31d887d106a2dcc38fc3db07e50d06037800503b2344430d85d70c7621cc3ea823112f9076630d834103b21e442eb863b10e221f47608811106a4dfc41d8865147e2cfc5b28b7f05c6112408a835307b210c40d483450e3e0a4485548658c7621cc3ea8423083608d494280c7129610bc218938912162a1466d82e3022a0d4c11392ad23b2260a41dc5d70c7621f441a894f08363aac5bf47919746337c20d83d910ca1c7a0ecc86f03b2175c31d88730faa1e44218897b16fd1e4631d887d106a279c169841b16e507663cf81d88683186c1a08d110bae0ea4177891b0c761ca643987d504611a361b08447044e4b1c172842324421a321a0cd111732186c2eb863b10e61f548398cb483b332f41498ba280df186c002895d03b2049c2a5802d26620ddc3a4834100de30a4002895d03b20d040378425024e00b430d854b26621cfc1bb87df0f2218bc3989375110616ec5d3406f872221dc3d4861b0a96049c01693310e92175c41d87910e6220141e9831f18ca0d44037434183b20d041c888730faa48dc30d854b06ee2d2a1a0c1d9024e0e4443987d5246e0014016861b0a964cc43a4896f16ed076630d83410bae18ec43e8835086e076439492a30c36175c702874918511ca61a0861b0bae18ec43e8835086e4a8c394498d8e62220c9ba472992ba07641a0861b0bae381439f87290b76302a394c61b0d790d060ec800510ca10dc9518c4484633ac40af849c83b3257430d800512de1ca42eb8e050e9207648408a7e83b3186c39485d71c0a1d2453f861b0bae38143a4863b10e61f544388ebb086e422c374898d04620b8c1a9865506820762118c23116ad263630d85d70d7908c61ab83ed0e6208c2394ca9b2102219430d854923324d84a0988710dd22634760835303b6264c3948b3a932707aca0c83d917b9263663485c916c125be41d895d8c3625742a5839106ee21f441a888f183625741c8887d106a223c30d854b000a049c01693310e92325c30d854b26c21ba4780839110fa20d4447879118b1143e063850f1325257621b861b000a25744b785d71c0a422c3a486e9131a29cc4ca854928263c0453249958c7621f441a8437254629524c6c5d7132a263420c8c1a931b186c4c64995a10226544cdc41b16d5265630d85d7131b10dc692496f99622576432888e910746e41f186cb1e624812434c5c100a60e6a3c8c61b01111dc67ba917d03351276398849c8d9341bc5ff45b18e9216c2363c5ef0ccd1a7e1aa829b0f224c22118c27d0b3a08c41d1468d87c61cc414492b9041a09a48194587888e096412986050b0d1a168368b768b0f16342c881cd0592220c0a18043047d11f687e8f75217107660a3906d1661051e2218fe8801310fc7f44005828e2c54002802b08fa051c004818d03b21a1420c85868d0b00ac3b88c2718760f642ca458788221a7a0ecc42d0c5e08942b387db0bca1cbc20187990d46164c34286e70d92161c318868d03b11a7e69285dd0cc62a4a0c6c43708623332004c005005611f40c680088b2b1774402418d885a18bc0c6875721723c149b592d90ace179439785930cce1652002c869001211f42be8147000a1a7c620841903b11a7e004814708fa21a4002857d0d3e10643518bad0fb6265441b8c3a8d3f051c23e80090afa21a4002868d998a22c45f440058afa07440c68005007114262a7863e80731a8c65283db0072104630c8cf4807325bc1694005885a18bc22282250ace179439784030f320da40be8f5d0d0a1b9c20886c7131a0d3c1538039000a0b2428441d983a22fc434f8ccc83a310dc21a8bf0831b1d5c2228225084a0f8c179836124ee0d6c0ec8f53025a074412f868d031a00a41cf82e9071521a6840847c8d47106420b8c188c2b10d434f447d828e2e240a38cfb0d4600240a381eb17d211243188257109e43cc015847d0c2a268223ec61d086e0a4c8bc88370b9e177c671895d0f5629d423e8a988d47051c00489a3022a356c3518b7507b2112494b81a1039e075443483f3106620a441b8615171521a65ba82e306a604fc1a282911dde1bcc5b446a38012268c2248115252e356c31881470c3a21a466683d90862267c1498d01195a1a8c30a4869883618744d180090892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c67c42b38dc20aca42dc2dd1196451495f46cb988e143402584190d96442442d89a512e6158c5be83d9089e13044158ba11afa15f45b149a5a21210644b98563134a22c45be4973a2122e944b98ce090b71b2c36c84190a1a012c42d8d13136a15f466989b31a1d26d678280c719a632141ec896e93670f64260485b8d964424286804b0f7b4a8c4158ec113662fda365c9b50db2143402581e7085a216c22382130f7a1b2c96c90b91e0a07342dc8253201e04dc71049b787b63bac4f3485b97ee4c5c951882b1d82216c3ab8419049606849fa8993931a321242dd317254620ac75d8ec1083214340258bf722ea216c68d92ab0202264a4dac563172d25be20c896e93671fcc669485b90b6323a4c9cd1b0f1a4abc858873f03421ba466c47a5885a18bc85487a4931b19fc689485b8cfe346a289c51321d9206e207836512c11e76406882d03ed1b0e08680a902ee08521c9c0a907ca0e4a025c04b19f116b61aa898c89c703a432084e30382120a11fc181047d002e40d800a898310dc97d439b87d216b410e434d84ce0872025cd1316421b0c0259081069a1a1c59e862307361a1c5ef9081167a0d54054843702aa2f4c1ea938110b639da1a6c2230736420419080a9024e0fc40aa89930c46106c3ce8cd324de0d348bf8cbb0fa617b4260823293272df45b8926f082e0f545d089450bda264a025c04b172e158c62346c39642344c3618c8506ae49423d8c1c50bda0872361c6c31e0a432c0638c850cfe1ec420b8c20935f0fc405485ad0542087477883cc935b11ac2c0479d883610dc3be9419105a4f5c4d7434d883610dc3be837507aa0d7441689af04c21e720aac731069a05544d68e52935f106c311843728324e044a28e77105603540a78ec1000609324d6c01f02ed26965da93191679196e207865a8d871b0c929867e8d8730442b18b6285031b0c14082d887370d4c14d8acd07360f944d2485b82be031c4a8885a935717d42ac46879f56112408a81bb03821a1a4d2c113021e469401449a3a1f617cc1f780ab1db105561a982e302a9268605483550285012e3178f0521723b841d2804b132b024c86a4037815600da4c9c1a1043905de0bb8187005105561a68154931b0f945fe498996a232fa4c1c79302be100c68c497d9aaa50124bdc26104c6207a143c287005125be853914503ed25765828749163d25665558749156924d6222829b07ce08349584921a5724da248dc40905d2464a469c43307aa0d7446981f687330f541ae8398921b3b3c84e47338d4e1bbc39948f786a63bda441c35520c11f5e1ea8aaa8d53188c9ac43c987ce0f2225ccab9097228a203ac2e3088a01d227dc4fb0d5213ca2d8c5b101a2033c55245b1942a035c50c45918dde2b9a26ec437248d0d6e2aa8a7c80df1554535403980de33ec01c806f000a33dc66281478bae10f43a485b10bf245c201cc4dd0c5e10b41ad814700721a344c6403980de13741ad81470bae10b421b80390b2218643eb8a7511f6155443e8921106a315c951886918311f5e2eb83db100a2a4201cc4372102084c01c46cb842611f47d541478bae01bc21b86cb21fe051c4268e0521161cfc37785bb177d051e0d38147245a1bbc33493548d9701bc652806f08ee2fa21adc06f09ba0014016843706b62fb484082130f7a00e21adc43700de00143658ca921fe090467e85dd28020c0470286ef03421cfc1ad8c7a8d9710dc0378005111e105c415867f1d823aec63d824d02021a7a26ec6cb0bae01bc26e8227088e1f5c213836123720f8c182934500b64f6c70247d780de1f5c2c8cfa510fa20d44478ca489bb137424e815f0b22187459a81a7245a1bbc33488ae8b2316447fe8fa489bb137430e8b3508ee2da226ec591028e13745e646cb80de220a182d2ad0e761b2c1cf83051e61237e2aa8a489107001467b45b1a0da06a42d845919722051c59a42138b1a164408682130b16050420380e3059209a484447338fce22fc3994865883220ee2a493b2826f04dc78243b98b9e18fa1cec43313cd09261a280791fe64b1a0ecc101073501be002806f0492049c016839d03b20ee41ec830318611e4643783f287eb3aac35641d9873a092409381d90f220fd421282250c5e464c3efc2e913111e461ce80050492049c016854b22e621f441a861b0fbe076403785270f221ef6317842513190e76124800500de0e743de480b86ea33523dec127005a1ef41dc46c987b620121cec1d904920014093802d0a9645cc43988510c361f7c03783f5101610a41ce86c887eb01bc1fa881187b632d21fac0050492049c01683b98bae201212fc93713cd09260ec806f0c36001412f8249077234442eb863b10e221d443e8ec1010620d49bf83f50e3e204453188df1509204622485d7022a094c12c81a10c0a466c0af82010f7b0f6466a471f976e237c5f043f58bae18ec43e883527121ab41ec83f48d5b30c44658c6c87eb175c31d887501060b4c20c8c310352322a1dcc34110de186c68885d711ee0b4a1a0c419082e308a124c61b06820924840802d150a175c1ec81a90c760b4c438887507ea204404183b904060804148807f02be1ef21a0c24910de0d02124c42f08624e244858a8505c60d4c08a80e9068a1ab412443418c360d042eb82d3082e420453d4341a1022a6a12fc1d900de) (ReplayFast.packedGroup 6 0xfd425c859d143a1fec51185490c36504c514459d897210ac1fa859d15fe022425286190da21e6457c459d9646133604484a50c2e1b449ba44b987ea12e451485bb143112e625c859d15fd12e63988427099a1b44956805912da4d1404484b91635133621984a515c2106416e88e1127a198c0638ab90c32470c59243f587ea29b41fa8039086613342a0894d08561b942eb879914f229ec30c89b08a8310cc4c8845310563aec84d8a7a899b10cc01c862b0ff64dd436884cd005a175c24b854114c628fc20c88e11a4a031c30c91c3154115062eb84330dde051c33f8541211610649c890ff14ad133601c862b0ff60d6421382270c6213342628541150a225c7558833263e153c54785e91c39150684d867f117e1064414883714bd0fd601c85550a820fd44a6842b0dca3bd43fd91730f321c444398c5b0faa4a1c4a48b550c8b057c8f543f58a8231642aa80390c56089c213873126ea1b44322802d0bae45cc402887310fa0f4c42e88350cba304c1fa841923a5197621b89268c8b00e43158427044e18c426684c527121914419882911f6196e2ee8c808c8b4a8c7558c068a83155401c8541129a1fec8b988711d76426c65a45418a82188e65a859d8aaa022483c867f0c321b4420a84190f3230722a0c4330aaa00e431593750da212942a0802d22e621f441a92a31891150601c862b084e089c31884cd098a0fd44198829047223ea273c7352251125e30e894a8913177c805435f906e32ba1a6cfab022a02a486c89a103760afc2ac86c50bea139c3bd42a58152070c10a8175030219120fcc6250a8107762f39150837b06f48be41138be60fa410d40e989ea4d947fc40a1880e3e5204bc07b03b9012e05080970051007600e80e90dca18ac77a804b03ce4dd43978113003a03a477a804b0eda119c21580ed0dca23dc31591e50e5e1bdc9ba8489069a39940fc8dc4822742040cc40e98226012c0f3801d06ae1cc41f68e53208a16741b180e901ca065c956873b06ae0e34822813f06ca025406582a5212d0a2e006819482271b7c025865b0226442424b83d9051632ac65f8b710c4617244cf8e77105632dc0af8ebb08061972145c04b0cb6007436f811306a60b8c0f3835f044e195408a844900c20d1414581571f550d7e20b849722121cb41af88b10d85125e8848496822700741a982e308560c2c08781131a5a01d409f802904fe0c5224bcc9b16fa125c665472d97de125c59e46df8e5a012c32d84370dbe208465946df8dbe31f2396c04b003a341c65f8c930866420436146df96c6125c62f46c3892e2e921a6c1e7033225cc6de930716e1012e0258b21003a3bd43968721085603b437288f70dee1b7c09687690eda119c054835701e60b5c13582a505ca0d3400e835704d60b9421580ed0dca23dc89a4299a1da408c320415d84ce181c302825704aa102c08886410532057232dd08100391886760865b00d24aac1508101057e22dc01441b78c421084415882d1d821f5495592af26b208cc02f80d3019206da2c6d0ef038616341f086c29307027c44c4739821e1ce24b9c199173a36f23dec6d100b1006e16e801b020241e43de8802926b150c0a2493381523b6a3dec543218d1b2e054814488b3111c22c44cb926a04b21c3c5570be246ba131c631098908be35f812c803b311c4b992530d9600741318227070e132c8848cf90c5608bc21387bd254620b43ea9287126618c42628d0a9267334c1ec8d0f0982344a3decba516fa0f6426087bc845f442449992a3105a334c1ec822f196524ce5d28b7d16e2247c3dec57d174108be110822e89970e1c8ed929325450e1e13184cb066f04541aa829b11064c2419b82eb1e05098e00e826323c61ef21afcd0717de22c4665422f82ca0d741174263870e00744b992530d96098c1af862b26ea1b6c37080be86bf0d8498b84451a0e2fbc95189331055098e98b92ff254620ac4168ec117ee098c1ed8cb284c72e5c093832119660594243822f049a092c069826306be000a47ac0ab0aae0512040c0810ef5007600e84cb17ee012c08a84491642094c0e081bb11670afc4d044cb92e6132a3d6c3f11a6916ee6be85ad9056232a265d25313250fae91292be817f08342dd401d886a02fc951882d0faa20ac75d8ec1003a0e1c190822312e6494c093824d0496132c3be878d27ae1cfc5cb8b2100da0fac6858cd30c4206ac11982350abb05b400144cb886a02fc951882b1d82092c0d0882d0faa00744b99253174a2cac0368d190c4208cc178c15f0f5902fe00e8387086a088c025897324a602fc951882b105a3b0475d87d5049a092c3c7878d02020684374873f172e32cc59082f10bce172c2268cd306ba0f542ae822e889b40d445982a909961fa205fc01d070e10d44b99253174a2cac65f844d19c21cdc05f444d886a088c1ae83d5089a20b43ea8983045d02fe0e585ac803b0e1c21a80bf254620ac7608ebb049a092c08081a111ea1e3439f898d003a343c9378cd2931b091c3348cdc91eb2cac68d86a70b5a338205fc387086a02fc39bc101049a3b0423fc82b254502fe65984351a264a8c687882b017e3aec34f8cd2870f263464242f78e6e11fa0dbc163036d0bc665987931a1508be40687d5046608bc1c183870bfa0bdc17888f48e2b226c38a498d883226324b9c42d22ce)) (q (ReplayFast.packedGroup 6 0x261a25bc4350c8e1ca425b461f886a18846488b611912303c4cb940510560ae40db457b87de17b493b822f8c3e08bc3bd44b78ba2191c180887d036612da28cd0cb02fd0b9e2f6851882b305fc1f7801b02b2108c01582e7031617cc39a865f21b60d8c212c2190fda3b62173c15900360b9c212894d086a15ec537872d145d15ee46e8b5c884b25345218bc3165e1fec2e8841b177e24048b242e782b21b4c0bf415982fe0fbc00d82e7031617cc39a8ed904323ab404c90fb107a056433981e4870b1cd41f78f7306ca470c3ed90ff235a17cc95683ab11023d74362938285cf006c43582e706b218843988e25070a155421293ed16810e165178435070a261c2bd8a6e884b18f41dbc4c710f90b9e00d886b02fe0d640c1842507de0edc3118a6f05ce1cc4482849d1056155402c8531191a319c8bf8e80876f0d640c183ef0c3221ec529849d0aaa304c603933124de219c39f83b7005a0684989487b83061cc415e8905093a25b413680c70da20bf442e882d124e10ec951486b974e2f0c30c895906ee2f2215ccec122fe3abc12693811cee06ac15c4623a80a3032310c61d0c322d7a29dc93d0c462d7a278c549129512de41a8926870b10d424b84cd125a24f2173ca6f18f20c0c606417f82fe316215cc035000505fe573801b02fe00e43fd8731057207ac5ae42b980722cbc15c8937130e187420d815f1a4a46a449741a594862cbc5d389370a7505fe01c801b02fe10949ec817b140e2bb43fd82b9190218642ee87fb034a18ec438887d106a249c1f182e7280a304a173c4430c410ae65e18ba7126e18641c2417f8c5a1094407906f1f0e090c1ac82b90e624dd471286db239214c429a8e17096e3874173817f24ee124c27844b78cee01543bb87730ec6385470f8013096e1c1c43d87171c02226c03c807d1c1a373c4358e1892b31554521494b8366219a49ed4051681249ea028c0691f31864640470d8e1a0db245ec42d0f3122c64398646912f4f9441b48039726439c621465b82020fe2304c0850aa204ca1b9c5d70ba22c9214cc74902bb1524998401b803631641b98299003605740718ca5196a2dac219811d0b1a306a271cb43183e42942e88c1c823b047483387cd02ea182427142998036057414c458d8dde1b64856415d82ba006c1b990bb16d50a6601c8af682bb006c071c8db1969006e00d83730532057432d80e316ba268c2c693891902320c396c5d1092d196e01c8ae682bb0574002429980360dcc047865b16ba05742c693890ff60a646408c83274e21f441a89268cb70dcc00d865b011e2d7232dc01b0cb61cb40bf9179112e21ca396c7350e5a200c2e7872922f1200e39a872d07c60d8421392ad0a5246e41cf86db041a3fdc158c2b10ef51cb64018eb102be46a4396917915ce3ca42ef8c7282ff22c42eb85dd191105667e4817f02b23f4a458cae90ba22baa32dc01b0cb5225e3ea8eb122862b9a32dd0f30cb645e4396c87d106a1cb232dc8031d62057c57384e70cb5200e3ea882d0e5b2b9c2e48c648d1b15245c445098bb6142223dc5df0a11048e2ab81110c820afc23d401b86e6006c091908117321fec219841b08a620cc414919919f5059e219803916362ae430d854926f5048e00d812302ce42043fd815d1346426c9a288bf10522e242a486370b0b2e542e88b9282cf048c21987fb07de106c30e898726e2125c0af84610b9e3a1a091d08111b61fec3468039000a2abc4ac8ab50c361524377907902461b442e892ad1565006e0b390cb00362e6400d841b0c3a057414c85850e5a31042a486808e5b1f644658d011a0a188e39688328b0b0fbc39884270866016462486d105ba232c4c3882d02be0fae42e83ea8037161446d90cb1696006c36c8b8885f3106417c4585a19618ac9ba86d111b62d2c00dc4190dde02a400d41678b0a059c3118039000a2c6c5708ab91652106483786d91e0a2c9406385d112e9188e0b390bb1731059e2198c491646232c4c381671066057c4148f29080634422c2c8db0e62161401c862312da3c1436880c70f7a106440147bd95ae1d462a490788c472abc55285490a15161685d83f587ea19fa2a0c7350ad605fc4438fd285330fbc2f980a91db105762f6829881c73b8485780e301b2057214cc299030e0a640e2809f042d13369c884971a4a106451643f588322d2a1b9c3f50a822534266837314ca1b4c3fd868d272229ac2c28a6714e2152439d437387ea15042668a770da61fec9c88623083628dc1b98a3e8c471a0433f868a899b15044a683f5099a316436987fb0d1a155445793890cba2d5c39d8b64899b133465a842b0112129430c86d10f3232ba266c4330cba1b4c266454187ea188c536854107de432c3a88a2d119620ac75d909b147d1d469c88731084e10cc20d898708a6057c415882d07463aec3ea885d04da426c9ac8a63117a0b7454b87bd257d188e1fa862318b215548658b5d0c3a106c9b8861d182623e43d546238c461d4486584cd899a2e623a8c4330c3a1eac0448c488e771d248b7472d9052191a391c37f21d91b7e5a9906d16891b0e218865d8c3a106c331428988460fbc113844706c24f7c1448617a44208322f4c7510e4516762298d251056174475d8aa120da2a0225cc4330832232c1bb8d251056152c2e88ebb20da331a1fac3f515ce) (ReplayFast.packedGroup 6 0x4e2a3ddc6e1084e0fb422485af05ae094c40d807904a2016a3d9c54f11090dae3b086bf06d604b23d3c43116191aae438887310fa3aec42e88350eb21aac95f475995a641b457047339452289c50f8a210c32153c9ee45b18ba2175458842838506498a0e9c11702320fb44ea41cd839a074a2adc0fd0a2b1ecc2d88d8287bf35d42cd41d387be2ff20e6c29b1106074c1ef81cd05d214540144305884e0c142ad46538a922064511461f8c8e45e45c9451585064adc28a41e98892089c7a981e9074113ae3848e568797103c1e544e989d213ac2d7c119022e112411382d90b5e0b5a2fcc29f1d8d16be19e8283137515de08a8449044e0d4c171842303b603b48ec84628a370ba445b43f78aaa2a7a1ecc4490a362bb411d92a507f10ed6329864f0eb10a8e2bb8a2483e70f64564419f8d8a0b620b3c2b10256067c0f982a30ff6059c33f871b08362aba151d06f101e0a8c592871b162d0a8e30c85d10d7a2c8a0f9c19f0ff600e20cfc12b0562006c21381f30e620a8c21f819f076a0d841f1849d073e057c13685af0ba20fdc95689870da2216c55245af892e2ae42dd8aa4876b10fc1da841b08a620ac76086a70cfe2c321dacab90e662aaa0cfc43f0e62109c01c85d7034e45d402c83010fc63b043f386d10bf2187404187a710e222fc0cf85af0c7e1cfc1da836107c612741cf815f04da07fc257861f0d8e23fc5c3461f887e175c0d383010c32187442d8b4c876b426c0108b7e8547167c39884270f7600e42eb83b500b20d841f1849d0da21b6c370820d0f7a3dac363812d0d7e0a8c1e688e91efa10bc03d86b70dd2187a3dec2e708660fd23ddcaa311b62b3a1dac5d70866125c13acb3f028e2cc20f9c12b056207cc1da90ff0f760fdc2e8827487ef2c942dd8ada84eb18bc9ba843f0da21864323830107ee21f40d08101106a09d495187bd15c109d61f184270e620d841cf86891222127436d820d20660f3420682a104ea16dc45b47bb876a43fc15881f3087e04ac00491750c323b043f3882b117e4a8c84d8c4e876b0ac40f9843f02560ed4242906f07b11d46581926f1635121630c85d10ea10f66583926f16490ed615881f3087e04ac004917520de1864760882b00424a8c61541f38c5e1cc49ba86d1084e04ac158801b20de0ed42eb83d906c20f8c1cf826d10b62ec40f98bb687b3006c15883b5007220f41ac84850bae1fb43dd83d90fa23aaa41ec2b1003620f41dac3b50ba22b2241ec01b0b3e077c15885d70fda379c6f585f70ec61dcc2508ded1bd21c1c3368d230e2d1fb60d487bb975616ec5f047518c760c0443e81b3106a501456943b595762b2421983b48e531bbc5fc46a980722c622d1c43f09990fd6692849712fd0b9e30e8619167104ae17382b1003604ac2d1802d0d521eec39483ef07ea2e342a4941317450fd621f841b27de261c24b84530a92153c0af85cf10560fd4672472980722ad43948b188d531cc4865896d00722ca436887511631168e5f684f70a92186c21990cb26f62cea27bc039159504ae173802d0562006c0958bf487d73b048db8eae83e7186435e412b887e109c39887fb00b21b4409581f303d6106c4c3867f08a6057c5948c53105a0fbc16e83ea83e72e8c2dd8b4e8257281c865812b09ee186462585bb1a2d04ae38586ef0cfe04ac916841903e62b7227bc6bd1f16106462943f581563b042d1821a85cf0ac400d83f509ee0b9c35447dba7de4ecca09841916a51aa6002806d268a1aa420d93ef0cfe152467d46a98d1a22aa29dc63d2332237a27bc4f7000a10cc036884d05ce4dec59b44f78a922fa2173c0050dee0b9c36983590242157c1cb8e9109ee36d21fac53b07e908be93b84270e62016437086db045d0fd635487fb0fda1f6c41e81eb20de0fd45cc483d9a1a16ec62147db8c3217743ed47ed95b216ec59147db8d7a3e2c20c8c488d531fec5fc89990cfd13de37784f68cbf2ce446d8bfe8c3f4e542a78497166515ee2a78be28abb155452545518e12386a25bc41920f5002e20d861d086a46642a4887110e621f49968ec10faa20d475786a70d52114402f81ad07ba02d406a800a8563056462c417f8bb6154431c406f8a9201ba0acc17f0036056415884b68a330ae441542b188be45ec3fd88af024e146421a82b10af61f6c32f855d233231e43238c7a8abb1df420d8435044621c4439887f1d821f549eb8c6718d23abc1268eb126b206b42ae457b886a088c457892316be2d845b28b5b0af617442b286470efa127499083011c0a422c806887302be017c0d687410e8e1bac05c885113590ac68bd87fb115e0ac45ae87db0efa106c21a8223024e1fb4438887310fe3b043ea93d718ce3abc126861f1d611fb68cc8c768fb731fc394c54927dd14663fd88af165e2efc20d854926e22f2225bc15902fe006c25b85f3015244140d0917700da19cc28c84351d5e3b0441593f9127914665d38bc9178a2eec9c4906d1d6a4a8a25bc01b02fe14645e084b702b1187e9ac816d02c6000a2bdcb6524de2d5a25bc621024e079c25b861f16ba14ec2bd82b18bda1cc421383ef06c21d5c25582b1073d15ee20d857b1812301c609887f233115ee21a94050ac620ac4c58c7f0572318a29dc731084e016437086db0af512de21a86210a7612dc646926f18ce197e24e862382be))) (q (q (ReplayFast.packedGroup 6 0x3e45d9906d1755064602d84270e62016436d836f02ce02fc0198191032611742bd863f0c7a177c30e8b32832720dc5f9419190fa20d40c88bab0b922cb20c8c87d106a03e648592a281bb0ba4087850701ba031206dc5571601016e3278651056501362b084ea80670dbc0b3803300b6074c1a88449044e108c17191d9009a04540ed834508c61ac407280db01f23cbc8e240f985c611241a28735208a0a744e2404d800a089c772842305c61cd42248191022e04640e68389062a01348c782b6809b03e40c98011009a095c30693e2839b046408b81cd231e27520e6c42305c64d7c88f81cc83230fb400282271dca1cd40c841d38ff6016a0e7c5ef23cd073621182e30892089c0c88117023226ea0c8c44904a60f2c822405b83220dbc0b3835500b5065e30e861b155d016e02d836f02ce064401981150e6a112495693d51eba1b9c79786890caa0fb4902409588ae21ca02dc36f02ce06441aa83ed06de059c019819108921cd408a805b044e109c9568529039a206c20982e9005202548f481d51e5d016e312848103260a3402d81970b3615a44b041cd86c615020cbc48103264004954419180664ab439a836f02ce11240e783ed074e073401c86531eba157c0cb8f2f238606449508e8f0746103c95e41cd80660fb439a83a7255a1b441b7816703a6064495091ab039a0c8c207870923fa173c374939483a700cc21381a3005a14a41b78167255a1b6c05f81cf07da1cd41d386d10892089c1ec81e103a607fc207836506c604b411d829f0d7e096416a860d04da0e2c7e986ab077107fe1b78167084e00cc29492ad0db602fc1f6873507b2068c01683a70da215041cf85bf04da0b0c8f686ab0c7e18f42e785d50c3a47fc55641e18a86456c38441d38066109c0d1802d0bae0dbc0b383ed0e6a0f6495686db0a520e9c3138449044e18fc0e9840f06ca0d8c096823b053e1afc12c82d50c1a0e2c2cd91a91e8625aa0e9c875010621c442b8427034614a41f68735074e1124113854108260ccc9c5839f047616fc198815f058606848f681ff03a61cac35b897883a71cfc3b185b31cc612d41e141cf80664ab439a836f02ce073c8e181d31eba4dac79783ed074e08f4175834683a7064495684270e6a11242948aed0646074c40d8886839f073c01c86530abe065a0e7c033255a109c39a836f02ce14a436d80bf0346073c2a08449084e089c20982e90e6a0fb41d3938b0b7e00a48af91e903aa1bc20e7c4270a52189c956844906c6206c08c823b03c212040c983de8347189c113826282af00e400280b38d522ad42b18adc80670dbc0b380b306aa02cc1b7816706a200cc01c80050ca6055c016842723722c7430c85d1140a21c443e8ebb106a1d641bb87a72545065e01c855a82af0dbc0b380b3065e0bac171819681670dbc0b380b30066068c224822705c6108c8ec811503b6118c0728ee5000a0d1435886f124423b8c0ab85be83470dbc0b380b3022a073c32a8033000a068c22483450d62089c213841302ae096c378860527aa4dd20e7c36f02ce0bac0598115032f00cc22483ed0e62481414286e7081e089c9ba896d0c0a0c1412d40b387da0dbc0b38449044e02cc0cb82e3084609f47778eb92506476493886c505a20a7c065419787da02cc01980390ca6073c398828306de059c22492830abe065c08b813513aa14520cbc36f02ce112405981cf07da1cc4141834b068a22d444a82af12c20e8c213896d0b72065a0e7c0b3006600e42af865307da0dbc0b382eb0e62481414282c50dce073c19f8e8c839f0dbc0b382eb00660fb40028731240a0a1437380b3055e102420783a108920d2437882f322be096c3029374816700cc1b78167000a00e4329855f07da073c05981d51fb2094436285f7005a16c472b425180720b6482587b309ea2c3a059c36f02ce1124019873106960d14830836f02ce001488586e90abe00e41f68fff04a21b14059873284a30b643bd904b27c1073e1b781670066157c39883ed08120bac02d9205050a073c11d836b0b5d073e1b7816707da075417580330e62481414284cb00b6073a0eac29f0d7e0b5a0e7c0390ca60b8c17480fb1aa24d3450c916b13090736488870113a9068e1aa81cc811f0454224929703aa073c1fc82bf0a35016e2078409257100ce1b7816700660d841f1909f04a2068a019c36f02ce11241f684270c564dd43708033022a3eac04783551036016a019c36f02ce18ac9ba86e10db61cc421383ed00660f6419e86bf058649ac09643d985820a0c1cf83a3109e0d8c8af85be867b00cc1b78167084e0fb42248227067a094c08b8119066a0cbc76389ba867b00cc1b781670c564dd439883ed067a0f647c38f05122200b48f6877f0a6213d42fb87091cae33bc2d8433d86de059c31593750dc21b6c3fd8731084e0fb4224805b081e0d941b1812d053e17e411d834f0dd244bc3bd85cf067a15541fb843709990cf6368939480670dbc0b3862b26ea1b8436d8731084e0fb401987610d7e1bc409691e906ca254c1288921271500ce1b781670c564dd43fd8731084e0fb422482270f760a0c427802d0f7a094c12b81170232074c30789bb01623e0419e84a109d200cc1b985d70ba210dc55987d18cba289a019cdd71c5e399c73180331c1513a627484e50a711ef675f915f06c6) (ReplayFast.packedGroup 6 0x10842ce428d94be23745a6428586de00f40ac93270b450a0e465914505f109f630c84b7147509ee3e4921283d302a488241b78a9e2e0a02dc39723521c2201ec02100b600f4036c06d0ce6189c0c583ef0be619942b5842482ef1a9c760882b01f1016e01090cb00b5034e20c8f8a80b7016c0db805b169600840f480d300b605dc1318c4504eb17449378c2a84e7466461e4263989e1744629422f886a00841f7887110e63b043ea824b114a3ac20bbc02103d2034c02d8177045e30a420d84350642076c130c82b08a508f68cc8c38845f00841f785cf045e46646204177886a008443888731d821f541258eb103420bc2069c05b0042034c5a68619140a21c47608ebb07de07a45a98b45088645c4957906d034205dc5a740d3807a008430e863b10fa20d40f4841b0269016e01e80d305ce008402d8b39083208f42e785d107de2cec1178b3f166a15249b8423d807a08ae0c38b3e80b700f406982e70456173c11e856300b62fac2e88bec80b7109c39880590db6016c01081e912160fbc07c89871056057c75d938b06ca04b435f877b0e7e42745fc423d80420fbc117856317d108ae01e802103d2242c1fa40d381a62e4c01081e90642087e30c84350832088c95186631f164ecc415882d106a15247608ebb1d5e09345cc877d21624f5c37586ed0dfa1bfc5bb81f39d7646343be805f044619ac0d5874305be042c3dc8503093e1e1c301847104e615d433e40d380420fbc06941e987de109c040849c83b7187446e84350572098433540d3886a4a8c24b89871056173c0af83ea8193237430e84352546261c415882d1d821f54757824d270e017c0a780d3019205cc08587b70f890756360877a836f00f45d74187886e0fd20bdc77d27ad05de2f683ba826b242c22940bfa55e000c95540b992b60e3c5d6409b900a28ca040c36124fe01140bb407380e648fa022c22b0fbd00f60108449007a43ac0138fab038202a41f7835503aa3c64022821f02ee1ce47ff834c808b00847d581c1037604544d082bf1356436201ec449004200f480890af03063b843028259026a0fbc9a7876b043d00f60108427007a0d840e183e124fe46e47bf82e9055205dc0f4403d80420fbc3988045007a487c04d855f02f64e741b78021243e03f401683ef03ce38b472f8d8302f64d2c71e80811cae17542e880b91469020633b87630ee6004c72c87070e2e228c44e881d11160f749dc83b11c923d346ea403d8e6200841f7842700b2487c04d803d0e1217d4040409b8892489c8b1809a807b0dbc0108731243e109c02c850d008a00b41f7803d010201342ea85d1017e2a2a040c0af0d8a087404091fe807b079c2e785f50ec61dcc30f85612126004c43888731c5a396471e8e5f0e0e3aec42b87d50cda1c5c45188a1113a207479e888b07ba00f49dc906d07623ac44a08b9e82f717d405786c51d661dec1da848a81734d1431e887110e63aec3ea80b920da340491b8b9e817f0084022802d0ba2161432e90e3086e313a022c3ef0c6207142f69023094e061c02283a28173331c91b8b788067186432385651fd50086010836f02ce01541a9851700420dbc0b3805506a60b8c135825100660c640cb80b9017e076c27881b6817f02e40cb8ac5159e0a6456040b9800a13dc58c8b0916522ad43cb919880ab00841b7816700aa3b9417986130c160da413d405584a208f4329803306de00844a6873104c641bc85c8f0512da24240f9815f02f6031c02b86d10c7a17442b2894900aa21c44398ec1109621442c0867704ea076c05f86a7265a147c23681ad12062c3405c84ff0f2a4e8c3a387410c9909d656783251581098e329819704c618f40ed88711d821a9c0db4263942e2b043618aa284a300e411ec7fb004107fe56585d51585074e1b9870a82af2cfc5288ea3176d02fe0f988d7088610ec586402186de059c019802102ae02fc01c81ff03a502fe398896d044a109c222836107c60e7c7a98689017d07fe01c800503b64664438887d1d7620d4a02875915b9076e01c80050ea21aa20e9cac515762b3c0c9c61b032315241bb415780660dbc0b38021007206440ab8321032619a45708b1b0ac62ae20c9c039000a1d440c981b79206002c5554191958a2a8c2b18aba80431cc4213836f02ce016c02c86db017e00840c8906f036e074c0ed84351652121459241db83b62b749378ad283b710d4a02882b1d7625743c641d3a0de49dc0968b2315b22c14a028419105621fc58e8509140a2c3c2e7849113ad06de0198ac68323008402d836f02ce109c39880590db602fc0198321158e0644582819383262ca44be8ae0832710d4937802d15ba245455a8127280a187428c419186de059c019805b084e1cc402c86db017e0084563819109ce057c21a8987156106462cf819112062b4c5558b0d160e06dca024191886a0c840c88ab315b6243c592861d0d5e1464a02419196462b6430c877d086a088c1909405083220ac41693d70cc60ae4558402180b60dbc0b384270e62016436d80bf032241bc0c98021199e20dc43e8835280a30a20c9d06f00662ebc01980f9106620a40c941cd973e49bc5bc41918322016c1b78167084e1cc402c86db017e07ac0108b768323016c1b78167084e1cc402c86db017e00cc0c881cd17ea3ca413a41cd90e221f475d88350e3e)) (q (ReplayFast.packedGroup 6 0x57c782827d036a1864157854b18ee12e461c42af886e15942e886190c6e21c44398ebb10a241b43c785830b023314388846912da231c97291cb0bea3a2a0c1c04f01160a941bf90ed005a43bc0da85d10c32060c45f8829072e18da13ec04f011609f4152c04f25da06d404590b91e0a05d407085b704ce0a9401690ed00d601dc3a987b0854b1744347801b0c3208fe21b84171a4906d60da808b009e08fc391802c847f06d4045804f04fa174430c837f21de4e2411f427d807a03ee2248227217243f47828265085a03ec174803b082506d6045804f0c5a06d487690eb237e17b49648405048616dc1f892f6847f00f41a08d24836b00f41a0802d0ba21864347894f190d022e02781b518860514045823f054a322211fc23f028a006c13e8145047e006c85c8f0502be031c13a8cce84fb105c646828518cd06d6027808b036a311411f8c29028a006c20b8285189106d602781b504fa0a960a2823f0036022c85c8f0502be031c13a8cd084fb05140458c82836b17440da81450036105c11f857921723c140af80c704ea25dc662427585ba105c1ea879d03ee0094416871110ba49344b641b5847e05140da801a847f0fa415241b5882e321c1428c64828b1a847d581150c0a183c0e081bb05920eb411f8028809f06d402781451a1a1abc6214145809e051454c41b59726013e02781b5003605bc13a8437130d09d600d87930faa20b420d9403190d06d60278145055e070c0da827d0f261f4c75d8275213909f601e827d0d5e306a0dac03d036a1f544398647131e00b2157c2af086e0adc15cc16f130d0ade21b8619007a09f43d58c1a856710dc43e883525450abe01e81b50faa20b440582a9807a32d213dc437092d06d63c98a7b2302308a027c04f0462006c20b8619028a06d469284530ba220ac5ca8b5d169612ac4048d5b05ba48ea118c433086e2d920daca39082e18649c48662809f46fc5ca8619237e051413d863b10fa20d44388ebb036a43bc08b81c3159a028c1f285bf042a08740278942836b00f436f8b6b06ea192c5bf418d82be195a0a2c231036a05140c682a904423204877810118861df4465882b105a20241f48328855306346864231831a05140da82310036343414f83d5199d0a7e875842f08160714876861d1cee205c0af85cf216a0a7410b4231803608841188d1719ae312c1cc8c888463343466781e5a0da3ad41ba41b5831a2e4a0a2c18d007a11248df80a91f56045401381a1038206ec0f2803d046232bc0a28cd719fa312c3cf829e828b089c30e803d055210dc15791790c7a173c2a18145018e06d425f9380855f21c44398ebb0faa41b49ac8c2b01ae331a154cc4f19b63404218829f87aa465a118c61d057e05142a1863d10fa20d420d937119720dd40618cda83cb2db45cf8b7917360d741ea88ac831b06340f2801b0f261f54439882d0fa63aec20f8619046243ac21781c521da43cc00d837508a21ab41e9909d0c761cfc2e7891d043a0a7604f86408463006c3c987d510e6191c41686190c76173c131837518d2232c61641e5831a07948798b950c8e21f45a5883511962d720f2c231031b07947d581bb038246fc0138115007a22cc0c6829d05061e4c3ea882d06ea334214ec6470e5a21cc21b843112bd063630c818d0e5a34146548cc902de251a0f2cfab037607048df8027022a00f445981e516d50a3601e8b6a850b0f542604283807a32c20f2cb950ba24d14346863710e221f475d883503ca1a145bf83d50862461213ec03d14ed09ee2e8802c84eb1cfc136c3e92185098e0e189328463006c9c48b99045e230441a8417089e0f545bb422fa1362d720f2c6df169d060e8368a7e82ef155452e406d9c1e224a01ec1770c321874036836f007a006c0ac802103ca07a40c18905057a031c136828283d316ec59f41e5965a0e145d8417786de00f409581770ba2008486581e500da006c0ac865f233e4ab413686d110b505de1b781e5007a05dc0ac41e580da0dbc01e801b176e0dbc01e815900da008400d90cb11b62cb203dc95114b101b601090cb06de00f40958159004201b403d861d0c320794118836f007a04ac01081cd0be607a20f2cb4d16a619cc9378b4480f701ec1b7803d0256056401081770ba2079411782318ce616ec5cf422f83ca0dbc01e812b02b201ec0bb85d10b9e01b40f4c36f007a056421f812b004207340f481a104963b042d641e586de00f40ac807b03ca12740af93770faa20b446541e580f610841b7803d025605640bb85d10b9e0b74036843f004207948cf92ad03d209b436881a104961f8442e82fa83cb232c4158ec10d4e333a0bbc63b10fa20d4465407b86de00f409581770ba217540ac802100f62d345a387db0a9248f45a4407b86de00f409581770b3e0564010807b0ce6236c131407b86de00f409581770baa008403d8231247a30949378c3680f705dc2e7806d06de00841f7803d0256167c00d822f0c7a150c118918b03d243ec054836303ca1b1403d93628463167c13a826282ef2d2c1b7803d025618ec43987d502b210fc18081b304621af4618406d86de00f400d8159004201b40bb861d0c3209f45a6417786de00f40958021003601b414285d1051a1cc41f7815903ce0d6470a8e250c86228c40e817707520f720bbc27b02ee2de213dc43f04f6) (q (ReplayFast.packedGroup 6 0x340c3863b001a21f441a85268287038c0a180b5816a18740b98b4a82f7105c21a85fa82e702d430e83b70c7e06d40db40b58ae602d20a7c5f302f502d631d887d106a21cc3ea843506024c840f3940502f2017c01e898112e23ac49ac8035029e05cc05a87c6849f187459b414381c600340a181b50af508de2f8845a8287003431f887d106a050c30e8b2d0c962cfa0a1c143046b00345d741438c7e21f441a887310ba1f54006841925460fcc1fe8143037a3ac41bc92bf0da204d444184090f31050e006814284633b0475d821f8a564aba0edc41b06ea076c4154189818e19620bdc41b0c3a10d440b83010c760f4c0d088730faa08cc0af863482db00f45b488651685038e0c4821f01c605b46218435057105b60c4821f08361874a02882d27de1f542a18235018e1b2a0b1c17b1415038e01e8c1b0836079c01e80e3197219fc06440e3824e00f4071841b0c3a10d4a02882b105a261c76087d502c605b4757824d046a269c001421f96962e4c146841703c20624190940510563aec10f869f1731083e00681bd03ef2fa42b18bae831300340c481bd17e61e4c3ea8baf038320b4951843717f106f60068b36827b04f44394189807a2f3a0bcc4171f15050e01e818717a904f63ea879317620ddc5ff40cf818e2002060c0a90285013e0ce82290b1d009e1f4930f088a06f4014400d809e0034013802d0ace179c0e28631018200f4313872f0806157c1cb8593031205e47c183431bf2006c1ac8e930e9a0dec74040c1809e0034013802d0be618941138631038a159c2e38fa3027a14142de4047893218f2006c04f214a003401383970abe03f402380c11b06033c1048cfa8183011c30e804f0be6003401383970abe030472b81c1038637542d39331153d011e02785f3001a009c1cb855f1472083c0fb862704622ddc0e18d990c1a0fa410e8047001d08c60f2828c841f03f45a989631721003602785c3001908262aa84ec80b7187421b898726f6057c397805a83ef006c20b81e18462114c41581bb9d7608bc5cc404183822dda006c1bb0082009c00681c194fe0c7461441bb80822ddc006c4470386009c02785f307d2003400783590e5e0702060c0c10c3a06ec31e81e507ed06ee15b887c8183187401e82a9087a1d248b7855514ed0106027872f009e009c2f981bb06b207dc8e3815f08f24e84060801b083e060c30e86250082070421781e11f0214e42a190e1046507de2b0855083c3095430686231fa507062cf920904ae094c3068f81273e14fc23c852d0e1231bc6f28e8b0b4a3a22020c027018206ec1ac801b009e060c2f983a9007a099c0e085070c1a1b340208405081a10bc1278799018a14d431193c08083141c1138259239e01020e0c1c1273e3e0c23c85610e123a4c7998e808377013c0c185f30752167c13e81f7009e167c1d485f3030609f422480c10c3a009c0dd82670476146c12c80c70c1a07847e9939f02be14d43cc841521c208da0e0c20f04123f4a060c027051a07041ac83d51b1d010606087850a7d003e2df8179043100362f9800f001a062424082bb055a15840208efa8383013c397804f0be60ea42cf8183038209f613e85bf02f215ac7e9427d889206ec8af823b1fa6183412c41c1809e060c2f981c103ef16fc0bc82168383013c0c18449004e0a342f981bb04ce08ec28d825907e20784306939f0a5e0f547164183831212049e041458866125a045d0ed022204340fa81c50bce130c0e04027809e17cc13181451852022c0a28183004e013c2f98263086e07dc210867f0ac6318a0fbc04f0be61a8430686050e5e188c2cb4027809e17cc1318511168a013c2f98511086e009c1318b570b1a2dd2013c511004e2dda0c1c145009e17cc04585110306098c6668b7f0fb230c20a2c08b04fa05140fb82a505060f541ba829f04e720cc4148272854b013c2888b4a83ef022c13e8145050607dc30e8221087a0f5414f83992702465c15980c718f618f408a80a9126907de13e81450506013c28883d5054a0abc0fb82bd90563aec11742a58a220a92157c5f30a220af45b042a58afa2e52141c01b0afa0a0a0a2c27d009e17cc0a282bd18a50516027827d057e0abc01e827d028a0a9215fc5f30a222e8c15ec56709ae0702152c01b0afa32f213ec27d0642006c0f282a4856f20d41ba42a59892013c13e82a5055f0c8400d822107aa1eb446942a58a222e6213ec18320da230441a837520da230441a843d007a4a8c60d4183809e17cc15481450306098c6364183804e33520a2c08b009e0ea40a28c7f1826186c8528b6527120f5406b9380828b022c62481451732158c67d408b809e0e4c02785f30116006c2bc872f036a060c0e088cd190609f45bd88db19bd09f620b83d5246a34420e0c5670a25060e027808b003615e40c181c103f218745bb41f999aa33042ea84648383105c21c82850382175467641c1892e2e620c1c04f01163194027808b003615e40c1861d03ca2d920c1c04f0116006c2bc818303ca304a0dac72f0be602ac1c384790aae13ec37083c083074e241ea81830baa2d749c081e5018e192463a4183a7121074169408b8d423eac06e860d038206ec0fc404f809e006c0c18d0d1886320420e867e809f022c027803d01f71a3c07d41838306013c04582a506fe43b401690ef2172) (ReplayFast.packedGroup 6 0x49bc0a68a6b14fa501402f882a82c710640a68a96826700bc0068a4903262942043c03f005a1064043802f269a20ec9a68132810f00bc9a6800d14a2293421b8086807f00fc8528002827b333414a8cac81c7106446580e31f1500fe01f8003083200bc85c8f05074a04f4120883b19ed04f620c813d029b186c41d413d886a1064099861902a6501433f926f105631e466382a7030504ce1db863b0c8e3404a0280e3846220aa01fc02f001a213401f8bed0322300a01fc03d00061e94017800d01c6064c4268bff2332152401f40e3909a10640e8808717d500fe85c8f05074a031c0af81e7007e2fb4601850b132a2f1201fc87d106a21cc428885d10e23aec20c85650ba2160c2c0871112da1b4417f82fd07fa00fc8c2837b20be41b45ea405f888616d2017c02f0756000a017c02f00be038c2aa893b1885038e02f802f001a21c443e883501c600bc01e813306ea308c8bf83f282673b049098435005e00f40648417068230542da82b081c700f45d48bb1176e01a620b861911e1017e01780e3001a290452f861900be05dc31e405f886a00f44c885fa805f04f40718003007a1e940348435280a20ac760824d02063abc02f8833105220c43d487c1105a217475d84190756088c0f381b5005a17b40df8caf02c6343484e878f13ae155447d86ed0dd6070425084930bc23c142db886110c6031c0a68175063e127c44686d7026609bc01791211b9507062b088bb1bf2333c13782710d7106fe21a8419037b186433141b58c8e343410f88fa80d3000c1d580e31532000c0718069005a06fc09e86190bda10d411184190a1a4a8c7c593b3105620d42a1919d1d823aec757824d02020fdc3be909d0f1e25ec39f88a70d363a9c19092a50dfa1bac37f892b03e6009c53f406980060eac09e84350832038ca02882b10663b0441486a70c8e2a0455083e90cfe01a414d8a6e82af10dc169413d801a000c09e81568357101c122415787562fca09ec00d01c6157420c861926e22fe2087c6c507e20272071d0bb000502d63948bc08153186c472407b81524c02001c0030202038c21a824d1d8220aca02813d01c6000c0808435049a3b044158ed707a61f843ea8eb102be21c446e80b5007a29543c9837514be295c0ee810f00f5038e00680e3175d043e3af802c81c702d409e861d001a038c3d58a4a81c7003405a813d0c3a10dc07187d510e6157431e40e3816a04f430e800d02ad02d609e8003020202d40718435049a3b04438882b280a08f2071c101086a0934760882b280a038c0808435049a1f843ea8eb102be187499085cf1d8220ac76b83d3265e4cb408781ab0c3a1f549ac80c71d62057c2a1803d18361e4c62186251df61204014856b222906ae21a8736816b003409e81f7027a000c05a800d02f103e65ea909b056102d60068baf021e003401e8bcf0c3a02d441688330faa20a475893590f2618f40af80c717e608dc2bd40b5a546070407c84370faa1e4c054835517fe441c3b080b4827b06f40018101086a0934760882b007a260420b80c9886a114a023c54b008d02e645c87e110e6087c31d4041883619fc21a861d130e114c0b58161105620b406493848007000c020800d027a02e446e8a910ac6297205cc61d149602e49ac87d510e6211431e413d9472214c5cc8b890dea2d2a020c00d000604f402081ab027a237402d8a9e83571874006855d0c7a21cc3ea815706ee08d2020cb37169610d41118a390aaa00f420c9405276641ec415882d106617f47608ebb12f620344148eaf049a2dac31f81a117322d7402f81030b9e4274858873f0d36169c37486eb005a275c226804106ba0f540d587430e4e4b0c201413d801a06d409e88dd007a297446e8435254620b454c924b14ed04f630e803d0aba2f3c09e863c836b28e40de8b4b0aaa106447193b283070fa4034417b8c7a053e2a28c3481933b0411180bf8efa110c4bd80be816b009c39781828007000c06480b501c7106c605867f189102d607180b5029e000c0648435280a4fbc4c3882b02be3b040bd81b483b731dc33f8cfa836b3abc0d0846107e212f20bdc61d280a20b43ea9359018e10d44c393ef0a9e150c20d85cf03ce08ac0af85cf102a19fc67640c9969610640f04003829e038c2b981b502f6000c20d84350bf608f2001c61d064210d409381e70192158ca028987105620b40b581611d821f54757824d26b22774001417b807a076c5a48b4302f646620edd405106620a48cc8b88836b053c05a80e3041e0c8406e81e70b9e08ac01e81b51892306c62281db03ea22ec61441b58baa06d461a422b8c3a10d42b98127019250149f78987105620b42a1854f02be05ac0b08ec10faa3abc1269359018e000c40a89d2841f2d2c07180b5029e083c2e7822b172907d605584790aae490c279849303e908ae01e872f030603742b3840305ee07d41478994841f50144158ec11d5e3aec07185d50b4e42740da8b8682f3106c0b6cbc10cfe2fe20a7c20f01c600340de814f086e00345fc414f883618740da857b0f9d050e30d8b88816b02d4071803d0286053c30e861b16d205ec346863e829f050c0a7817902d9050e0068143030f187430d8b34828700340a18bad0a9218fc43987d5030e255a0a1c1430ac605ce0068be88287003411540b581c602d40068143049e))))) (q (q (q (ReplayFast.packedGroup 6 0x22543738798812b3c14063842d006e4c6c109815b00721e64368809515de2b8443c896e812b05ec83c8ae680f70b8c1858248809f056c00d8abe806f000c03d835305c609ac001807b06a6013c01b8435017a187404a80ab0bea04d41e9809f0c7a150c072409f90e221cc76087d51d5e3ac40d0815f0181025603d803700060d4c05e861d0ab21184996863d020221cc3ea818926b101ee01b807b012a000c21a80bd08363bd43b6898708a6057c4158e7f0181025601b804f00f602542a18435017a106c00186e51dea119c813876d1dba3b5404f821b03421be4229407b817a106c03d809481cb0a040cf8eb304fe122a060c0ab245102569f780bc809f013c01b8435017a022e3118402809f013c01b407b8a92076a027c435017a1874001842b0f321b94027863d0a861184055808b06a601ea045c0bd083646640ed407b826a0f4c36282d723ea3c5c074404f800610ac3cc86e50e5e17cc05e887110e621f476087d5106a3abc7588ed70342057c1e98599043612f44c14037806e0d5c0014037800600dc171826b006e013c05e80030d0e2fa45f9919910e61f543c98155179d013e02785f5017a000c343861d0e5e2fa45fc854926621cfc1f891f6809f02f40278461017a000c343861d0c7a21cc43e87d5106a4d640638bf917c62fcca0c88c907a60e345e7404f88c2000c171861d009e057c9d2404f88561cbc18b93c0806f000c01b80ed08ce09ac37282e5018203cc08e807a806f02f4001803706de02540bc4037817a000c01b804f083e05b2027c17f056100de02785f504c602ac05e8003012a107c9c480e5017a21cc43e87d5106a3ac4228815f07a600da027c0bd045a000c027855908c2000c04a80bd031a022a027c5ed0a2643b4027856f0539022e9c486f71cba231c30e88cd1192175440b8e5707aa17cc0fc8c66809f17b428990eb21da18c404581430c0e18442b78405081a0444027813f25dd039605e861d000618f431d85430b9e05240a5810d018e039413393332701063605e83e90c3a098c0e185cf0c7621cc3ea818d1d6105fe04a88db17a9050e0e28216823b099c8ab40bd800642040bf80bd023a105c00181430c36064477a872f11cd050e001835305c609ac0a1411d882e04740f0419196b619fc5c8411d80060d4c171826b0d1a4cb431e810110fa0c2c41a837516ed02f605e8b37023a466205ec17f166e02f45c4417f82fe0644158871b173106465b58155000505fe0018b890ff62daa08ec003023a1a1c0dd887081030f8404040338ba200ca064c61902fd005e00b80c88307194c590417ba2922c820bbc909164105ce01c819680eb08a403a4061844e01820b3c2b118bd058e0f3825082b70dbc0b3412b86de04aa0acc15b0e19053e1b781588073079c01c414d844e1a4209ec4a9072904d620d8954824708a417641138c4a1312064c01f075902f605e8619000603b421586e511ee1e642338b9f04c608bc75a8112817b000c37280ed085623dc77a879908ce1db405e8263019202ac74388f5043a054409140c9836e18dc2e280c92136230441a81130bb60dd4660411386ea2de2064cb5f0bb62d6205ec0030dca03b421588f708ce098c43e883510e23aec117841711b22dfa04ac6870035024e424928880bf107c02f40878db21c6202fc61902de00ba01fc36d12f100be04a863a801b15241df91988007000c8cc887d106a024c20b80c9007d000e043800300be00b42258087005e003452d8093082e00fc21a81bd1875017e006802f007e024c20b808714b641ec6048c41086a0a54613805f04c1024e01e800d1835021e001803f001a00bc01e90a521723c140af83a5018e036404980870bda07241cd821d07a6044c05e861b026a105c8878833105205ea09ac03d183a053460b40bd8d4630ec6138c330c32176c9db4087800600bc01f8435001a021c05e8417026a0a541398374826b000c0068f0521720e9404981350bea0e6c6144135810e00340a78003001a00fc0438435017a105c30d93b2817b186c78290b9074a024c063815f214a08b401e8c1d09c6307c0a68301182e06cc2fa839b1829021e0018f0521720e9401e87a5007e003401786a3183230f414a89af184d00fe11a800d810e003430d8864801b04f4043803f001a02f420c817302c604d20b9c75704da24dc9518163906620a41c88a4a817b000c01f800d005e04f4043803d039610b4317861b044a464c85c8f05017a157401d8413085e45ac951413d800642e478283a5012600fc06c813c829b186c2a284690bb6210442588510c0104f687e8133860e17b49804113a17205d487e85ea810f00fc001844b000600bc01f8087022610642088435072e1f3a089c5ed217243f478280d9074a0c1c0499300810f00bc0b9403f807e0034001802f024e00b40998087280a20ac4198829022608c447d4113807e00f40068003005e049c0168133010e50144158ec11d5e06844198829202e10648028185027a339c0578112810f17cc0438437254620ac41888331d761ea4414906d213a0e4439f8bd707d21cbc3bd8555063d04ce01f8127005a003420c802f0266501480288331052191c67a4133824e00b4043884d083210dc1bb8d250a964e32043c30317e100fe01f802d010e04cc0018185083200bc2168799120a1b4406388e102c6) (ReplayFast.packedGroup 6 0x56c0958821006e056c84d88bf10520d7a095c0370217208457b40f98bba1af2044c00d006e056c04480f901aa32d4006801704be20cc4148d11009611ec676404b81d6155c02540f9801a00dc0ad80d5196a097c4198829106e343206ac0371645022665a803708ee2c8a037cb351662152c39d4059901e00e201ac61d0c322e7a006c0f90216253401a800d00b20694044861d03d22cb202cc10b01aa01bc4a680350aaa0162085c035001a03e40958131157a0ac42aa85d7021504c62aa909b117e20a431f85d7158d04ae03780e301a903e60068bf880df00d42aa800d00de253409580f9026104ae037894d000604ac01a8555001a2ffc5ea8acf0bba042e31f887d01db20d412f406f81aa00d4006806f007a03b45fc406f801a00d406a806f0aaa03b4001810b02632f0c47e8ba682171554044909b0c3222fc564882922e503b62aa8ef50e2203e41588bc301da25243228b2e81f3022430c8bf280df2ffc5ea861900dd035606a8039006a003407c8acf0216117c00140f982620ac407c8bbe8263022425281870da222f2085cbd517e203e630d806e81eb23bc59f40d5806a0034426853b10e23aec06a814f01122fe206ac0f9109a01be49b8966806b00345218a512136230441a8441006a25349518a40806b00345218a51213622fc4148647149a1c6c52480e3142e175c2ae863e801b00340a7843f025601bc909810724da23ac2aa8ec10f7e187430c803510e2031c06a406f829e04ac01e802101ea01bc937871b0ce614dc53e40f58256053c037871b213622fc414864701ea2a4a037c06f01eb1fec01e406f8d16008486593ef147d003607a810b0c3a2d740c48177129a01bc2aa800d00b310b41ac91c90e5e0162085c10b00de110c07a813082ef0624085806f0aaa505c07a800d01c605dc30e872f24aa2a9c4b68359085a47220c4c10b00de03d447c8177888604c2085cc8701eb01bc936806f11d6155430e89a9018e3c145cc40d58c7e175c06a80e31e0a2ae2071d25500050356592814b173d01be5368a77153e01bc4a68003087e426c45f88c10fce20d4126888f054501be54f800d21361bbc45f922d1052069c323806f2722289400183b3153101be84d88bf0dde48b40d388b90faa1df411194130d7a150c2d0882309fa01bc00180e3143101be31586e50a7a031c07a880114710036006806f01aa110c085803915ca000c15888dd12ce2d6c79193548263259c158410b8562186c221896681ab31fc30d82b1015310d44b3406fa4da00d690987e50f82041c0548039163623ac2aa80030c3a054c098842b02ee2e42006c02b153600e4111818914e2286c4678a6b00de1df422180030856466430d932b22de0f1443888730e821d1c3758ec10462214495781b1035a16a4806850102161ee424f87870daa11bc00680c701aa00d45178581023a29ba0c4c189152e208453a41898c361c6c040ca7b0d16105c340404588460f84022808106c2402493f828682ff10d486f417b8072000c5688a1d06062bd20bcc03715ed05de063811c82db186432385650ba23b2a0aacf230005052e407800282931f544584145972a050e30e92d481b7031c07880e10cb604c2025c0db0a0e012a0a0c7110992147209fc003157500ae002802b0005012e92185e308f206bc02587cb0281015602a8a1c819303243e18608826f3a8c3c98c4e826b1f54400411d8c524a32088c165007504361aa83c881e720b43ea8571173103b62e8871c81d318642a284690c7221cc42885810afe0e046fc904b1c79039e2fa8dfa81cb42ec01c40dd806e025400d8af7002e15dc01e40d981ba459c07588550b1502ce01b8ab0813f03b4372842b11ed025600b90bb06de005c01b862b013e2ae405985cf0baa0dcc04a8b12816700dc8bc887d106a0dd45868145066e2bba04fc09f0baa174405940958e5e0252059c437002e00dc5588b0f163a1cbc055c6232351027e21b8037092e2ac204ac64908f246a407390590b2501ee1ed815680e700dc573404fa176005a01dc16f1639005e01b8039162a00dc010803915ee186c00b84171075005e01b8039158e01ec02780370042045435086050c1e005c8338fab0892089421690b90b0e11f401d835500e5013e01b8039009e01ec04a80ab013d01ee01b8039158e00dc0b980210072036403d8aa915ea15242b18ad11dce1ba49b08afe80f700dc002803900f602cc01b807b01ca045401c8b15006e00e48cc887110e63aec3ea916d15c21a7c3ac40e582e600e45578aa50a920ddc55c407b9dce0d4c224811505c60d1435886e9044e00dc0b98005007210ac185807b04b605ec797860526c21e643c4871104b9036601c8037009e00dc20b8173007205ec3408aef0b224d8205ec1e5155502ae01b8357082e00e40bb815b000a3c1485c90fd026e031c06c815f08b202f40bd8ae701d218dc0e980ab01c903a6438887d1d7620d484d88791e55030601b8ac6813f00dc01c804f006e056c002803925b23c1485c90fd2102031c0af817b018202f404f8aeb165203962858adc813f00e405e86f702f602ac04f86d112da19843b48e94818310b422385b9201e25b43b6875b0ee1027e01c80ab013d02f65728b0304ea2b5a055c005007217440e98417050a2c1a04fc78b117e201c3ac90cf15cd01ce0a08f5300e6)) (q (ReplayFast.packedGroup 6 0x68430a8477005a33543198008828300ac1ed8417221e20ac75d8141213a1cfc91a86e9086a20cc41488372652040430a8009065a333a0a0c02b07b6105c8878833105220dc4a281a10c2a11dc0048cdb0c66345a098c80d023b490c96e9216821f0d4418d40f1834600b2029c4450c5a0a6c0298ff501e2063c0d5410d9ab604640eb862d0eae430c3bb91031f962474753856d0b6e2414727922b0a721b8436d886d0ac103ce37086db041a4fd2071c42d1e3a14a43cc86db041a014a061c799016f14d49cf4033888a0432015c03301c6049c8a780c30066008408784370012038c093802b05c203cc4198829016e10b431f85cf0e5e1e6408e802d0ace136c9cf411d804210dc079882b1d7641b458240b78012038c093802b05c2043c21b8033004203cc8a780b681e74a8c0798452816f0024015842d01861e6436d85290e5e0834803812d1e3a038c0938833105218fc2e7832302fa014c08e8f05005a03842db80b7092a172a08ec10f0262167c41988290c7e20c43d4842d01861e64019800901c6049c015843703fe3c1408e831f08f214c495d40c38066038c093914f0066002401582e1021e00840618ad111fa2be2061c033021e030c30c8b1c8057038c093802b005a043c0198021030605040a4861b15ea07945814149886e00848b7874912ce2bc20a0c03301c6049c0c1810f004205040bd8913018505060a088690011050601980e3024e060c015802d021e10dc0108009028205ec20b80c308a6186c0988ac4828343f47828445085a0b8c03a92d90e5e1e6492086d10e322592029c3e700a61d74861411d885a1a72087cb230067038c019810f029604740a084370012000c03188450292186c426917717990526004800300c6042c8b787490da62f2a0a0c43702160024001806303ca04744b48bd6823b00240018063108a217c21b800925a20f12087c0330012000c0318bf88067052c071811d0216043c93780330c36110c001812706b604c422986d3082e325208ec0e3023a043a098c82b106608c498f410f861e00ce085810f01722144425926f0efa088c098855502564e8c9b0932d0c7a1cfc3a387410dd6041408188711d8208c49578805035a16a41e98825021618f443b87a900061b4c64a899d0066326439785f3063e1dea098c10f023b002474b8002806711ac28781410065043e21a90cb12ce32d2071c04f01c503e62218017006e173c2ea82310c9211fc56a40f3882e2b42071ca250006038c3698a7681c70dbc0048003085218bc17080e30e5e061408e85f3231e1e649e080df1f1a14cc44c856b021e1ad2071c00300120b849a6810b00c6006c20b839726e1006e0048a510d162a5c20b861b052a4cb40ec8a84801b17bc0ea400981c6002400d8153111e20b43ea8571001a0af203dc41700f5003607180392176054c07c80e300720034004802d14da03cc00685550012006c6408619018503e607180392176054c07185d7001a002400d8a6d0aaa18fc07c887c81c700340718ae70217000c01b894c81c7055400480dd001a054c0718aa70412286a071c00901ba05540a9813101c6042a098c00d026229b2085c155021605240a74155801a056c0aa8ae682b700340ad814b15cd056e0a9800901ba00349aa83970abe1bdc004801b1cba04ac4534153801a321a0a7c00d0012006c646808916c904c600688af0261052600686210263002400d812b886e259a085c00d0012006c06e8a2f011229ba07cc835111d02ce0e18ede801b003400488210035020611c863e801b02cc0408127001a00e4004801b01da00b44a6835907ee386c39792170ac103ce21681a281db175c36440b582d205b2059c081001a002400d8d0d0bba155431f887d106a0e72040c00d0012006c04080f3073902060068039217602040068039001210b405981a3153502ce004801b001a0e74419882907ee45ca040c00d0012006c04080b30ae21f54416839c816700d4006800900362e7c219814e8103003401c90bb001a002400d8aa1086618640a7400d801a002400d808101662ae430e80b50866495457087ab1452261c04a815f0183100c59440b5801a02040598ab90012006c592816f0866261a059c0090036000c01b92550866253401a896701250206006800900360dbc039843312ce005c039808081272a8451f808982921e4a023c073002e2ae458d8047145101ce30e861b17210036006815516450036006814b16450036004801b0866054c00b836f12ce0202004c009001a00dc0ad8bcf011201cc004841707b602d491a4089801a0024060407397f2002603981eb011200245ae4089801a0024044807301260ac400b80b301da012c20b825f07b620cc91a882908f6231a076c2b1082e0f6c4669234816711dc158409391f2110c640814f056101ce0048073001902266438009801a022405980ed03d6002430e803702b6005c58f909b15ee504c2a788b9161e1f5404940098c3a002401b815b021503b601b815b0c3a03b409580f9195d04ae2b887d31d7642ca076d09b15ee2c7490a879281670224006803703d62c8a044c12b01120034059800d006e056c84d8b6b01da2302095cb99011304c4044800d006e056c00b812b02ee209c0258821193e426c2ef854f272505de0d388fe82630224098800c829f105c42c4131806e) (q (ReplayFast.packedGroup 6 0x4a240b58161017e15c443e8835002e027c01b800901860254a04864b15b9030e325813e817f3b0405f40b7806e001c0048aa3012a15f455a40b5806a002400380b7016a50245ca40b5806a02d404d8007111e20ac59b80339d76427439f80091d8200ca05bc03500120cdc05b80bd800e2cda05bc477016b00d4053c0370111026e040861d014e02d401a80810136107c30e80370b122ca205ac0350102005c004809f006e1f748bc8ae101ba21f42638ace8137187404d80a7a1ca15c204dc03700be2c92044c007156101660038b76809b001c05b8916801f070c392800e806b029c044803500b2013430e863b10e221cc43e8ebb0faa20d42b8809b21ce126c05a837515a502d64a6906d24aa2c0a04dc375143d01360448035014e016404d80b5005a001439785e5242e013205ac91f0169026e00380b7013502d600380bc80b302d402c861d0255016605a8003000e495442980590c7d02d60858007272218ec438887d1d7620d48368a33083e4a72053c0a70112030c05a82090c3a18ec43987d50ae221f441a864b143102d604480a7016a030c003843711f621f441a888f25462a92061c0a7011200d492a800702e608fa05ac007272208fa053c003085600d4313872f0f320fa42f980a189f21b7410690070ef61afc0654089806a020404480a10c3a011c43c80a71ae62b844838c30814f1874514890715090286001917910e621f43ea883524aa0dd466692371509022604080350112187402380a7005a43cc05a88dd014102d651481eb14a1029e3ee8a2921ce2b82023c007129a1f7492a80468113020401a8009000618748bc88730faa4a2454f880506fa1cbc2f983511d3502060038b98806b001c01a8081016a042c4a680a7082e02dc0448156816f0f6c3eb40b5886e125c034c1e5000e28cc0348b78814f253408580070c3a18ec43987d50ae24a243c988c321ce2b6a040c035082e0204003823f011318644019390810310dc003804f272217ec47d404f801210dc968908a806b001c01a8417009e02040858879014e02243ea882d06ea03ac58640a7800e4edc5bf4081882e001c01a805308620c4a027c417000e00d4027802d21e60204872808881432b3c5db83db1ae502067c58b3e809f001c049804f010203b455c40818fba0202027c007006a18ec43987d50126013c004800308560b8c37280a11002031c08740a180063bd40038035001202a459f875b038609b2044c94d0216001c01a8571026e28a2040c0891649013e0039345047e013a02cc87d106a10dc20b8452809f001c9a28039008e042c31d887d106a0dd40278053800e2dfc0448cda809f001c01c80470216024c9a2863b10e61f542af804f00a601644778cfa80b300e4003804702162e7c5c8856501d1014e0038b87011233c2027c00300120d443628692805703d45f8400780560394003404b844a10b40894007800e02840158039085a03c4015804f0096058c0a38c97000e0284015803901c60022027c007001200ac01c80a100a6012c0b1804f0b9e175c2ef802d194618c492181af09a2063c253404f809600ac0b18a7b000e002401c80a100a623ec402887d10de20d478e872f04d203ca003c04b0056058c0408007086e013c47d887d106a4a8c015804b02c6306c02c802a800f013c004802b00720284029804b0c5a058c65c88fb100a1864438887d07a621bc41a8869131e308c01692a30aca0ffc20087a5104a13f404e8ca3000e158486280c8813b0a6c36282d5013a029c13492e900510286027802b007202840258163085a3c142aa8bcf02fe1cbc01687990bca159c05b40a1805600e4407804b0056058c6578bcf0c3217740698c1a81031774657404f809600ac0b18a76809700240158039009e03640254053822e4a92025c053009e00ac01c842d034610b40158081111e20cc414804f00a6159c01c804b0aba3c1431f872f0b9e030a040c053009e00ac01c842d0346013c015803900a6012c1ed81e70102042439e4053805a0284015888f10563aec84e873f123e175c0278009016a00e41ed880500a629fa05ac02d005602844478833105245cc025855c814300ac1ed83f726da45ca040c80514a1013e027802b0102223c4198829106e028402581630072079c0048bf3021a2a64004802b007211241ed8417246a223c4158ebb213a1a6c4198829106e20c43e0882d101a1bac2aa8ccf13da036c1ae8743120a057c01283830cf21de438a40a1805602044478833105220dc01691730aaa2a62040c0a100560f6c02580b5001200e40b181e7021a0fdc07588331052020205acbff0b2a2942050c02b07b6079c01681d3014205a441b80b510ea21f43888083106a08040d080f3805600e4004896d01e603ae0b1879081432014550404b80560f6c20b910f105600e4004814101420524075804b0bca275c3f48355024903ae01584170c2a11dc668802b0072052407583db082e443c4158ebb0142427439f92350dd210d40a08009265204049528945034214842c5414980560f6c20b910f10563aec050909d0e7e48d43748141106620a421a9329020225140d0861508ee00e4004802d19b229fc244872f242e3302050c14100560f6c20b89450342185423b80390292344466a85e5009603ac31687571f961fa40508242829300ac1ed8417128a) (ReplayFast.packedGroup 6 0xdc00282890216001c9c88a330ff61d240ae8a36801300242188081083618743318003007a00843fd80090862020420d861d006e1a2c3e7400981021874001803d004200dc0028289150a1fec2aa820b199900160028003007a00243fd861d001e10dc32e8003004200dc00b800f0216291414c8a488013000c01e87fb001e005c002861d000600840858443017249bc110877d006e058c1b7841b04124f5c0058a7c800b003c0018021021600dc01e8009000e006c51580050ff610dc0c3806e8037000c01e87fb000e000c010800f021649bc01b801716ea28cc494861b072215249d180b910e24d8499687470e82214476082310dd6041408192af035a16a400d815f031626b40e6401b800600f43988e52802f000c010803d000a0022007c003007a1fec007861d0006008401b801717e229443fc853a802f003c0018021021600dc0b1836f11ba23b40058a96801f000c010810b007a001c0048b3f000a2dfc3538ec110e21fec8cc8b90800b01d40224003801e00ac00d8003002e0014004809f0066108444b802f195e10dc045402f8056001401785d7196100ce0028c1a805700140bc8003803600cc002802b0006011c57f80390bbe175c65181091979000e00d80470006006c30e8033000a29ec36780348057006c019800500560104023c209000a29da020c61d14f62bfc2aa803912324954611403594f648dc92a8cac8067003c002801b005e00cc00285dd0ba2042c4a68055063a2b42019c20914f100be00d827b001d00ae007801b0c3a18ec4388ebb021641b40018005009e0824539401b800e00145b5400f800a32d2006c3e9001d001601785cf0012003400d8005024e00dc00b862b005600cc030805b0e5e100c2b3859300a2023c0204033805e003400d80050056005c01b800700a62ac439785df00f6485c5c1402b8012005c04f8037000e175c2e881e515562c1c3978046800b006c006802f086e00ac02f802d000a022c0194005801a006c017802b082e01344158ebb213a1cfc4198829000e017c01680050c5625342e780350e5e159c20192170b263a0c0288fa10b96065429284e1003e158438480f70c7a353c9c8405f8056001c2eb81e51556082450f402b8006042c015820903ca29fa015c1e5086e001c0348a3324aa17344b3401b801a00bc004802b0036049c01b8017013e017c397804700c2502402040478c3a10dc1498017006e167c06e8047015607fa023c61d086e0a4c118804701f1010630e84370526010456340618c3a10dc1498037163d017e015800d0036016e21b80370222261a023c7d3019d006e015800d0036016c019c61d086e0a4c01780330572289c3578ada806725342e887d0803700ac006802f0b9e000c21583e9003600bc08585d1086e197454c402b801a00bc0038009005600dc00b804700a61cbc55885df111e20ac019805f2812485c599405f800e00dc0a28ab080a7001c49880a6808f00bc2eb80a680570024222802f0b9e001c015810b005a00143158757006a159c201872f242e4e7c74180511f9606543f483d0806b001c4988088805700bc00385d7156200bc2e885cf000e000c1f48b930856006e313872f01421e62006c02f003600dc00b800d006a00ac0a180350c3a2c345948375105a1f54944879302be100c5924035800e2dfc9a38ab906ba0dd41ea84170bae177c4168ba302622e1a006c009001a00ac06a81ed006a50246884035806e0024056873c8057005c01b85d701ba17541b98acf16261cbc21a80aa803700bc02f8073003615c43ea882d01d5006e017805f00e6187400d810b129a28a443c8034803700bc02f80730c3a006c0158a2906e621e402380359ae62b82015c02f0ba2017c039841f0c3a173c0048003005601840ac80350c4e1cbc2cb815f04660fdc8704035800e024c029843112cd006e30e8247006a000c04a925511ba006a04ac0070152024a039c00716fe28fc1ae841706ea10c41ea882d101a01cc9a38ab90072175c2ef8ba3023a2e1a039c0070006042c2e88b9f24aa01cc4b3405f805e003402f81e700721f742ee802d21e607ac39e810917fd017e02f809502162ca48798ace812b017c01785d10baa2c8c017800d0c3a173c00183e90056070c1fb863d10e61f54944815f0436025492a80af19e102561f481c30c3a4a240af821b1002031c004800300ea0b8c20f8a9f22ca3404673872f014a0c249bc823b018900ae0038a5117fe495429d8f0d0055017e017800d048e00d4001810b0ba223745509255003500d646e8a28801b001c0069347157200e42eb85df174604245c3400d800e000c085842b0ba217545cf8b8707d21cbc3cc86e30dba0834803800c805f00bc30e809b0c7621cc3ea857110fa20d404a803506ea002400b809f0c3a18ec43e8835006e192c569402f813600bc04a8035016e1df4004805f0bfe016421e835d028e0f5c03d80bd0892045494b81a1082e223c91a86f310561ba414882db103d01ee0038b9480bf01ec05b402f806a049c02f80b504460024190861d083e00bc31d816b02c221c443980bf026902d601a809500be029c447882b000e3b043f98b7680bf025401a80370102187420f805f005e18ec0af816510e22c345928ec10d4e030204ac009064200d4093809b016a088430e841f0c7621c443987d51002)))) (q (q (ReplayFast.packedGroup 6 0x4b3202ec085006d014e00e80948077014c02e803b00c1026606688d0812b00d40044091882e266a007c00f002d013e09380fd009e35fa03dc0350065015e87e8631037211f412a404f927e013c02b4077803a0022029c091006500a613483c70051013e029807b01ae013a029c0d1019a014a018c0311c5501ce039807681271b841de4073a46e01ca040c6c508f236a2036c3e7013901ae0fd8dd680cb10dc486405b8ace15bc0cd404580c60114040806d123e016a021d13f0439007e010804d07ae00ca00ac06b027200547328fcf25c213642778e5d0582394473580931bf9005600a82cb1cd500561638e35027201ac021801f1ca20ad47088015094212ec05888471c860b040f38ddb1dba3e446fe80651ce21acc1bd8fd1002500561638e35003e394415a8e110d32025426a84cf1cba390c3378da522b2222c6ed8f0f002a22a46c44095856a38441638e350272211c1608ddb266a37f200fc697027201ac04a8e5d058237f433892e11cca12c400f40958272024c1608dfc812712b434b86711c46007e35d867100d61a5c4448e0d003e39947ee8ddb040e054415a87f51c21007e444888b00d6010c1088fcf056a13947088e431f8a007c801400380062622048c0031739023e00191e4811b000c66e408b80064c0a044c003262d021e00191088103000c56f407d800633e203dc003152901de0018b7c80eb000c64d40738006332a038c00319fd01be0018d1880db000c628406980062fba033c00317a5018e0018c2080c3000c57e405f800632fa02ec003156d016e0018c2e80b3000c5da4057800630fa02ac0031749014e0018b8e809f000c51e404d80062c82024c0031809011e0018d06808b000c62a40418842231201fc003254d00c66ae8df50062380c16782d50d4a010471480451b42011c01f8f4e808b37d46ae8049008a38b2024c1010d4a00c469a8d31095e3d847a787ff0ffa210c093812f08723cec6bf80bb0efe38cc33a8e0704f20b7417a835d0dfa0caa023c8f3025238b48208d7e807f0b546ae8df51c060b3c0208e290d0612842578e2d2082011401f8d7f1b423d0c296832706ae024471a40458276137c7a1803e80831a9402e8031095201146d08041207620e441f8ed11c1a1ed414b8fb31ebe235404683210752167c09381e700ce4b247ea8dd0808301146d086a5091a12a433d805d00621ebc3f5883911aa0234891827908ea034417781691afe01046de4045895219ec02e8031008a11d4239850d008e1ebc3f588d5011a3f848918279024e079c6bf82ef02d24dac6de80491025011e352848c808b1a949e64041809212a489380150a1a374481d813d00ce20e201fcdf51c6619d43528d5d006241046bf933704ee0c443f587ef0fe20ea4706889f079e00fc71b80411c5e123c2598dd122223d7c7f081e703c6167c6948da0808319d47d88dbd07021d9c00987070e2d00fe8208d7f1aba00fc259876f1c5d00fe76e8d5d00ba1a9413b87eb1da20a5c19087f1079e383433a8311075244447aa8f5f1fc2079c0f184a3024e167c6d0830d1fdd00f60018c0521362f1a013c003172d0076001801c8047000c54e800b8006009c005802d004603ec31881c501fe0d648f28e228047009c005802d0896000c98b8bf7000600e4229882b1d763b0401191bd005627e46898cb31a16040c08290b10dd605c42da8cd28073000c9754037800633aa013c00b005a1d3c005802d0072009c2f680ef21723c1493a8ea702ea015c01e8036804f1f342f684290eae072c013889101be090a01cc00b005a1d3c005802d0f360484005802d0f9a0ebc18392750bda2244753842908aa00e403887cd001600b41d78132807b072403b9274807306040ba8482806f18bc27c8019092a01f4038803906e200dc38740398c5e13e42148225116a1fdc01f876d0ed20ce416b40378e421e048da812c8047000c9098c848017432c005401b886e3adc84e400b800632cc003801b0016008c07d87a5000600e40018037082e0a544e38c2f280a3b14415882d106204140818ec11d7608c442e87a9255e463485881ad0e8e1d04375872701ce000c01e8ccb1986154c18f8df91e0a031c29882fd0cc21bec73c403d81a21b6417e40238006002c003801b00c6008c01cc1e517bd008e0058022806f000c5278a8306ba0f540d988ac8017000c0038437082e006c132844507d200e43d2803d00822ed4566829b02362f942a990fd1e0a002c01485b705d202ec01b8bee808310dc1fd8260807b10dc0018f0507d21114566829b02362a3401e80e10b6e028c0e389431d9900f60018a610c5e2a541bf891b0db2151c03640398006006c13280071d2e2fda01bc087069d008e0018417052a334a00dc003003600cc0118008806b000c0114033800632ca017c0031a1500ae0018c468043000c669401b80360d6400191e5249d006e00190b902ea3c1402b800703ca002c669401780062fda007c003020e3212006c0031909002e1f481c705420264869400980062a72003c0031a2500162f9800c8007001c0048209000e106c00484370006008408580051d6e41b2002c003004200f401b8005051229fa003c00900060084085800b001e41b445f88290c8e0e44001803d0042001c3fd845f1715003e001803d00420014144805880170024001803d0042) (ReplayFast.packedGroup 5 0x79c0938015003611f49fa800e803700d40f3801521fa42e402d8f050c5e10b400487570e5e17943cc85930d8e220200ac12700121d5c01a81e7002a159c01486270e5e179474193f4802b0f9c01a807b008a079c0cc80708013001c01a8443001200cc760882b13cd000e0f38027000601ea005c07f013607bc03540098fe60082002c52300350006002800107ce005470a400187ce002c00e872f0052001401c800106a2005403a80090d8a3c144b68e3123961bfc7164015803a025400a403b90222c8a004c095001217a403a804f0bde11e48d48667039e2c2c3aa8093245500e6005801d088e0cec12982590c1a189c04a83e7007217bc3338e83225e25b201cc09500ea0056039804c800300241d48e71002a0a6c7088001007e158472e40018d8a17bc23c8e6b1cca390c34c8f9f000224e200ac015001100a6004808f0dee388c1ac9255002b157c7bd8e5c800b002c0e183e9000a17cc877821d04321bdc04780151c45002e00e80950076002c223804d013e00a401c803b0c5e10b41f3800b088e089c27c90fd0336010c3b84039801210b41f380950f4a0d6401c808b10621ea403687a303361dc42dc81230eb61e0a036c2d9033e00fc18f40298016007404a809f0e264b6c01d804d00120f9c434829b00721e94014808b00da1e8c418803f124a1ea418f409fa17200ea045c45307e610dc408404386ce185a01dc00b003a02540cc803b21e6010c04f8dc101160f9c6de83db0099027e1d485f70ec61dcc3b584670026370c6e386950cda36ec1ac926506420a6c44492071b71010e00e8009012a066401d802d004e01340218dc1003a002403d877700e30f6c6de4043809a174c03784dd00e1002e22381c304a643cc00e8009012a002c1f481c3013e00740168119022e070c02182ab066a38646e785ab0b4a004c3b18e1c80870fa40e180b300521d8c021409f801231ac04786f72592067410c82150bea1d8c01f8561079a0ad4748408597e61e4c0334045808a009a039c3db0065014603d8076808b059403d4019806e01741014003803e049c042872f003200b4043848707e6033441680450faa3bd4001891f00e5006639786270ace100c2f280191d06164c028809f024e3dec2af8e2d1cae37543a981f109c2358a04fc127242e158401f805d05990216026802f003e021401340758012158401f8e2c8083057c0204055812a01d2001c08700aa011c00190d081130224923409d81763d9c427811e8137357471781f11ba102168ef9286806f176401b4029888e00a202bd0ed00ad002e093800a80c3105c4db401980320a2a007c0090242003c6cf8359101e)) (q (ReplayFast.packedGroup 4 0x24016800b03fa08140d385a700ce105c03280488017049c004802d02be0064008801d002608040d081a707e620ac75d83e7007a002c3b193f4802701fc0f88127001200b42e985cf03ce004400a8035085a3c1487e80131eea05447be8799012e01e429983e70061004e04d87650eea1db4009401d824e0024016815f0032079c008808d03be374410087650eea1db42e98013802637646ee86950e0e00e200cc05d006e0812008c01103ce00d4000801f002a057c0938009005a0fcc415882d106220bc75d880d0f52020c00e802903ca06a4269802503fa08043a2874b0e22174c3d0896d0da2006403786c5007237bc38284790a9a011a01cc66d1ed24992014c001004100460f380350002007c0938009005a06848af80111eea05448f683f3105e020c00c86c50102157c8a5401d80aa41b402f4015806a079c0cc807b004e049c004802d0006000400a92550036026402c401b88ee01ea00ac009006a049c001800100f6009c0168477001f02240344009806a00240af8403006605a40174009801200d400080030c5e003c010803306ba10c41ba806110621c443d4896d1dea1b4436e8f7b0e061ba404784490b820534792400f8012049c02980010006079c318805721723c1487e837f013a012c3894009802e00243ab8035048e) (q (ReplayFast.packedGroup 3 0x49c01980210f260794004802c800b005c093843500a2105c229882b1d82002c016824b20f61a9c0d08007001a0014010400b80060134093843500a2014c0118027248e01f421a841708a620b43ea812700a6008c0138793001300bc92a8403008200aa001c1270012000c00d802c8007002c0078001217200d4001400f806a00441f9882f010620b43ea800b024e002401690b9004e01140428019001e1cbc8d4401183ce007c1ed800100cd002e01a80110016004c1ed80668027049c005803503ce007c004802d26fe3b04415843507b600ec951926d00c63a5c0b3400b8016020c41783f2801700440af8035024e) (ReplayFast.packedGroup 1 0x770006013409380530046001c0298091004e00140008087248e01f4229882d0faa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32357 : (runProg 6 (evenMask 217) (s32357,get4 s32357 0) p32357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h16 h24 h32 h39 h47 h56 h80 h84 h103 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have good : Claims4 f s32357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z588 u16 16),(R (R (R Z4646 u39 39) u103 103) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5298 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z146,Z3767,Z146,Z146⟩,⟨(R u84 Z922 84),Z4842,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1756,(R (R Z5559 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z7635 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,⟨(R Z1121 u24 24),Z4992,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z1880 45),(R Z5801 u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u56 Z2852 56)⟩,⟨⟨Z496,Z4348,Z496,Z496⟩,⟨Z1327,Z5148,Z1327,Z1327⟩,⟨Z2158,(R (R Z6937 u16 16) u80 80),Z2158,Z2158⟩,(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4741,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5438 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z180,Z3848,Z180,Z180⟩,⟨(R u84 Z970 84),(R Z4888 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,Z5610,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z7741,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4131,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1148,(R (R (R Z5031 u39 39) u103 103) u112 112),Z1148,Z1148⟩,⟨Z1950,(R (R Z6110 u16 16) u80 80),Z1950,Z1950⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z512,Z4423,Z512,Z512⟩,⟨Z1356,(R Z5178 u112 112),Z1356,Z1356⟩,⟨Z2193,(R (R Z7071 u16 16) u80 80),Z2193,Z2193⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z720 u80 80),Z4769,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5480 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1027 84),Z4925,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1835,(R (R Z5664 u39 39) u103 103),Z1835,Z1835⟩,(R u124 Z2668 124)⟩,⟨⟨Z398,(R Z4186 u127 127),Z398,Z398⟩,⟨Z1191,Z5088,Z1191,Z1191⟩,⟨Z1976,(R (R Z6323 u16 16) u80 80),Z1976,Z1976⟩,Z3011⟩,⟨⟨Z543,(R (R Z4484 u39 39) u103 103),Z543,Z543⟩,⟨Z1403,(R (R Z5227 u39 39) u103 103),Z1403,Z1403⟩,⟨Z2232,(R (R Z7195 u16 16) u80 80),Z2232,Z2232⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4808 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5520 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,(R (R Z4018 u39 39) u103 103),Z282,Z282⟩,⟨Z1065,(R Z4965 u127 127),Z1065,Z1065⟩,⟨Z1857,(R (R Z5701 u112 112) u127 127),Z1857,Z1857⟩,(R u126 Z2777 126)⟩,⟨⟨Z465,(R (R Z4224 u39 39) u103 103),Z465,Z465⟩,⟨(R u93 Z1281 93),Z5109,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z6784 u16 16) u80 80),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z562,(R (R Z4591 u39 39) u103 103),Z562,Z562⟩,⟨Z1442,(R Z5257 u127 127),Z1442,Z1442⟩,⟨(R Z2266 u60 60),(R Z7320 u24 24),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3536,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z594,(R Z4655 u112 112),Z594,Z594⟩,⟨(R u93 Z1486 93),Z5422,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z163,Z3793,Z163,Z163⟩,⟨Z927,(R (R Z4860 u39 39) u103 103),Z927,Z927⟩,⟨Z1762,Z5566,Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R Z7652 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,(R (R Z4090 u39 39) u103 103),Z314,Z314⟩,⟨Z1133,Z4996,Z1133,Z1133⟩,⟨(R u109 Z1917 109),(R (R Z5817 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2916⟩,⟨⟨Z500,Z4374,Z500,Z500⟩,⟨Z1335,(R (R Z5157 u39 39) u103 103),Z1335,Z1335⟩,⟨Z2173,(R (R Z6942 u16 16) u80 80),Z2173,Z2173⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4750 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3855,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z980,Z4908,Z980,Z980⟩,⟨Z1822,Z5619,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z7798,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z4141,Z354,Z354⟩,⟨(R Z1169 u24 24),(R Z5046 u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1960,(R (R Z6298 u16 16) u80 80),Z1960,Z1960⟩,(R u126 Z2979 126)⟩,⟨⟨Z522,(R (R Z4438 u39 39) u103 103),Z522,Z522⟩,⟨Z1360,Z5209,Z1360,Z1360⟩,⟨Z2205,(R (R Z7075 u16 16) u80 80),Z2205,Z2205⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4775,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1593 93),(R (R (R Z5487 u39 39) u103 103) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2502 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z255,Z3982,Z255,Z255⟩,⟨(R u84 Z1033 84),Z4930,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1845,Z5674,Z1845,Z1845⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z404 u80 80),Z4196,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1197,Z5093,Z1197,Z1197⟩,⟨(R u56 Z2044 56),(R (R Z6342 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3018⟩,⟨⟨Z547,(R Z4495 u112 112),Z547,Z547⟩,⟨Z1408,(R Z5234 u127 127),Z1408,Z1408⟩,⟨Z2238,(R (R Z7200 u16 16) u80 80),Z2238,Z2238⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4816,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,Z5526,Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z287,Z4028,Z287,Z287⟩,⟨(R u93 Z1082 93),Z4972,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,(R (R Z5762 u39 39) u103 103),Z1861,Z1861⟩,Z2787⟩,⟨⟨Z475,(R Z4250 u127 127),Z475,Z475⟩,⟨(R u93 Z1293 93),Z5118,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z567,(R Z4603 u112 112),Z567,Z567⟩,⟨(R u124 Z1449 124),(R (R Z5277 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2276 124),(R Z7337 u24 24),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z606,(R Z4672 u127 127),Z606,Z606⟩,⟨(R u93 Z1496 93),(R Z5426 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3823,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z936,(R (R Z4868 u39 39) u103 103),Z936,Z936⟩,⟨Z1799,(R Z5576 u127 127),Z1799,Z1799⟩,⟨Z2575,(R Z7663 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z331,Z4094,Z331,Z331⟩,⟨Z1139,Z5014,Z1139,Z1139⟩,⟨Z1936,(R (R (R Z5827 u39 39) u103 103) u127 127),Z1936,Z1936⟩,Z2946⟩,⟨⟨Z504,(R (R Z4392 u39 39) u103 103),Z504,Z504⟩,⟨Z1345,(R Z5164 u127 127),Z1345,Z1345⟩,⟨Z2182,Z6994,Z2182,Z2182⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z693 u16 16),Z4755,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z5453 u127 127),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u109 Z2421 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R u84 Z1019 84),(R (R Z4913 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,(R (R Z5626 u39 39) u103 103),Z1826,Z1826⟩,(R u113 Z2614 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4155,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1178,Z5061,Z1178,Z1178⟩,⟨Z1966,(R (R Z6305 u16 16) u80 80),Z1966,Z1966⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z530,Z4444,Z530,Z530⟩,⟨Z1370,Z5215,Z1370,Z1370⟩,⟨(R Z2212 u47 47),(R (R Z7079 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z768,(R Z4783 u127 127),Z768,Z768⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5494 u112 112),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3994,Z263,Z263⟩,⟨(R u84 Z1037 84),Z4953,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1849,(R (R Z5681 u39 39) u103 103),Z1849,Z1849⟩,Z2734⟩,⟨⟨(R u65 Z434 65),Z4203,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1228 84),(R Z5097 u112 112),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2048,(R Z6719 u24 24),Z2048,Z2048⟩,(R u124 Z3029 124)⟩,⟨⟨Z554,(R Z4512 u127 127),Z554,Z554⟩,⟨Z1412,Z5241,Z1412,Z1412⟩,⟨Z2243,(R (R Z7296 u16 16) u80 80),Z2243,Z2243⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z901,(R Z4825 u127 127),Z901,Z901⟩,⟨Z1732,Z5544,Z1732,Z1732⟩,⟨(R u49 Z2526 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,(R Z4047 u127 127),Z291,Z291⟩,⟨Z1101,Z4979,Z1101,Z1101⟩,⟨Z1865,(R Z5773 u127 127),Z1865,Z1865⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z479,Z4317,Z479,Z479⟩,⟨Z1309,(R Z5122 u112 112),Z1309,Z1309⟩,⟨(R u109 Z2128 109),Z6857,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3094 124)⟩,⟨⟨Z574,(R (R Z4623 u39 39) u103 103),Z574,Z574⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5284 u127 127),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2283,(R (R Z7398 u16 16) u80 80),Z2283,Z2283⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z614 u80 80),Z4736,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5434,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u45 Z2330 45),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3841,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z960 u20 20),(R (R Z4876 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1813 u103 103),Z5591,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R Z7669 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,(R Z4104 u112 112),Z343,Z343⟩,⟨Z1144,Z5023,Z1144,Z1144⟩,⟨Z1945,(R (R Z5846 u112 112) u127 127),Z1945,Z1945⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z508,(R Z4402 u112 112),Z508,Z508⟩,⟨Z1352,(R (R (R Z5171 u39 39) u103 103) u127 127),Z1352,Z1352⟩,⟨Z2186,(R (R Z7053 u16 16) u80 80),Z2186,Z2186⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z714,(R (R Z4760 u39 39) u103 103),Z714,Z714⟩,⟨(R u29 Z1564 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7442 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u1 Z207 1),Z3882,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1023 84),(R Z4920 u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1831,(R Z5637 u127 127),Z1831,Z1831⟩,Z2628⟩,⟨⟨Z385,(R (R Z4160 u39 39) u103 103),Z385,Z385⟩,⟨Z1183,Z5066,Z1183,Z1183⟩,⟨Z1972,(R (R Z6311 u16 16) u80 80),Z1972,Z1972⟩,(R u126 Z2990 126)⟩,⟨⟨Z538,Z4479,Z538,Z538⟩,⟨Z1381,Z5222,Z1381,Z1381⟩,⟨Z2224,(R (R Z7189 u16 16) u80 80),Z2224,Z2224⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z774 u80 80),Z4803,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5513 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z275,Z4004,Z275,Z275⟩,⟨(R u84 Z1041 84),(R (R Z4958 u39 39) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1853,(R Z5688 u112 112),Z1853,Z1853⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z447 65),Z4218,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1251 u96 96) u120 120),Z5105,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z6779 u16 16) u80 80),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,(R Z3051 u127 127)⟩,⟨⟨Z558,Z4567,Z558,Z558⟩,⟨(R u32 Z1419 32),(R (R Z5250 u39 39) u103 103),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2251,(R (R Z7301 u16 16) u80 80),Z2251,Z2251⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z907 u20 20),Z4831,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1749,Z5552,Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z7546,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z295,Z4062,Z295,Z295⟩,⟨(R Z1116 u24 24),Z4984,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1869,(R (R (R Z5791 u39 39) u103 103) u112 112),Z1869,Z1869⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z489,Z4324,Z489,Z489⟩,⟨Z1321,Z5131,Z1321,Z1321⟩,⟨Z2151,(R (R Z6932 u16 16) u80 80),Z2151,Z2151⟩,(R u124 Z3098 124)⟩,⟨⟨Z581,(R (R (R Z4629 u39 39) u103 103) u112 112),Z581,Z581⟩,⟨(R u29 Z1471 29),(R (R (R Z5291 u39 39) u103 103) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z590 u16 16),(R (R (R Z4647 u39 39) u103 103) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5302 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7412 u16 16) u80 80),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨Z148,Z3773,Z148,Z148⟩,⟨(R u84 Z923 84),(R Z4844 u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1759,(R (R Z5560 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R Z7636 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z302,Z4073,Z302,Z302⟩,⟨Z1124,Z4993,Z1124,Z1124⟩,⟨(R Z1894 u39 39),(R Z5802 u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z497,(R Z4366 u127 127),Z497,Z497⟩,⟨Z1328,(R (R Z5149 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2159,(R (R Z6938 u16 16) u80 80),Z2159,Z2159⟩,(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4742,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5442 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3849,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z971 84),Z4904,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1819,(R Z5616 u127 127),Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z7742,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4133,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1161,(R (R (R Z5035 u39 39) u103 103) u127 127),Z1161,Z1161⟩,⟨Z1951,(R (R Z6111 u16 16) u80 80),Z1951,Z1951⟩,(R u124 Z2975 124)⟩,⟨⟨Z513,Z4424,Z513,Z513⟩,⟨Z1357,(R Z5182 u127 127),Z1357,Z1357⟩,⟨Z2197,(R (R Z7072 u16 16) u80 80),Z2197,Z2197⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z721 u80 80),Z4770,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3976,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1028 84),Z4927,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1836,(R Z5667 u112 112),Z1836,Z1836⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨(R Z400 u80 80),(R Z4187 u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1193,Z5089,Z1193,Z1193⟩,⟨Z2030,(R (R Z6331 u16 16) u80 80),Z2030,Z2030⟩,Z3012⟩,⟨⟨Z544,Z4487,Z544,Z544⟩,⟨Z1404,Z5228,Z1404,Z1404⟩,⟨Z2235,(R (R Z7196 u16 16) u80 80),Z2235,Z2235⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3730,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4812 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5523,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z284,(R (R Z4019 u39 39) u103 103),Z284,Z284⟩,⟨(R u93 Z1070 93),Z4969,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R (R Z5753 u39 39) u103 103),Z1858,Z1858⟩,(R u126 Z2778 126)⟩,⟨⟨Z466,Z4227,Z466,Z466⟩,⟨(R u93 Z1286 93),(R Z5110 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z6785 u16 16) u80 80),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z563,(R (R Z4592 u39 39) u103 103),Z563,Z563⟩,⟨(R u124 Z1443 124),(R (R Z5269 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2270,(R Z7332 u24 24),Z2270,Z2270⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z595,(R Z4669 u127 127),Z595,Z595⟩,⟨(R u93 Z1489 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z928,Z4861,Z928,Z928⟩,⟨Z1763,(R Z5567 u112 112),Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R Z7660 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4091 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1134,(R Z4997 u112 112),Z1134,Z1134⟩,⟨(R Z1920 u103 103),(R (R (R Z5818 u39 39) u103 103) u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z501,Z4385,Z501,Z501⟩,⟨Z1341,Z5158,Z1341,Z1341⟩,⟨Z2176,(R (R Z6943 u16 16) u80 80),Z2176,Z2176⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4751,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5447,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7435 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z185,Z3857,Z185,Z185⟩,⟨Z988,Z4909,Z988,Z988⟩,⟨Z1823,(R Z5620 u112 112),Z1823,Z1823⟩,(R u113 Z2605 113)⟩,⟨⟨Z357,Z4142,Z357,Z357⟩,⟨(R Z1172 u24 24),(R (R Z5050 u112 112) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1961,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1961,Z1961⟩,Z2982⟩,⟨⟨Z524,(R (R Z4439 u39 39) u103 103),Z524,Z524⟩,⟨Z1365,Z5210,Z1365,Z1365⟩,⟨Z2209,(R (R Z7076 u16 16) u80 80),Z2209,Z2209⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z4776 u39 39) u103 103),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5488,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2503 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z259,Z3983,Z259,Z259⟩,⟨(R u84 Z1034 84),Z4931,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1846,(R Z5675 u112 112),Z1846,Z1846⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z405 u80 80),Z4198,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1198,(R (R Z5094 u39 39) u103 103),Z1198,Z1198⟩,⟨Z2045,(R (R Z6343 u16 16) u80 80),Z2045,Z2045⟩,Z3019⟩,⟨⟨Z548,(R Z4496 u112 112),Z548,Z548⟩,⟨Z1409,Z5235,Z1409,Z1409⟩,⟨Z2239,Z7209,Z2239,Z2239⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4817,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1729,(R Z5527 u112 112),Z1729,Z1729⟩,⟨(R u49 Z2523 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z288,(R Z4030 u112 112),Z288,Z288⟩,⟨(R u93 Z1083 93),Z4973,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,(R (R (R Z5763 u39 39) u103 103) u112 112),Z1862,Z1862⟩,(R u56 Z2789 56)⟩,⟨⟨Z476,(R Z4252 u127 127),Z476,Z476⟩,⟨(R u93 Z1299 93),(R (R Z5119 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R Z6821 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z568,(R Z4618 u127 127),Z568,Z568⟩,⟨(R u84 Z1453 84),Z5278,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2277,(R Z7340 u24 24),Z2277,Z2277⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z607,(R (R Z4706 u112 112) u127 127),Z607,Z607⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5430 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2324 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z172,Z3826,Z172,Z172⟩,⟨(R Z957 u20 20),Z4869,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1800,(R (R Z5580 u112 112) u127 127),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z7664 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z332,Z4096,Z332,Z332⟩,⟨Z1140,(R Z5020 u127 127),Z1140,Z1140⟩,⟨Z1937,(R (R (R (R Z5831 u39 39) u103 103) u112 112) u127 127),Z1937,Z1937⟩,Z2966⟩,⟨⟨Z505,Z4394,Z505,Z505⟩,⟨Z1347,(R (R Z5165 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2183,Z7009,Z2183,Z2183⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z694 u16 16),Z4756,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5464,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R Z7439 u16 16) u80 80),(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u84 Z1020 84),Z4914,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1827,(R (R (R Z5627 u39 39) u103 103) u112 112),Z1827,Z1827⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4156,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1179,Z5063,Z1179,Z1179⟩,⟨Z1967,(R (R Z6306 u16 16) u80 80),Z1967,Z1967⟩,(R u124 Z2987 124)⟩,⟨⟨Z531,(R Z4466 u127 127),Z531,Z531⟩,⟨Z1374,Z5216,Z1374,Z1374⟩,⟨(R Z2214 u47 47),(R (R Z7080 u16 16) u80 80),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z771 u80 80),Z4799,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R Z5498 u127 127),(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z264,Z3996,Z264,Z264⟩,⟨(R u84 Z1038 84),Z4954,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1850,(R (R (R Z5682 u39 39) u103 103) u112 112),Z1850,Z1850⟩,Z2744⟩,⟨⟨(R u65 Z440 65),Z4208,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1230,(R Z5101 u127 127),Z1230,Z1230⟩,⟨(R u56 Z2049 56),(R (R Z6733 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u124 Z3033 124)⟩,⟨⟨Z555,(R (R Z4557 u39 39) u103 103),Z555,Z555⟩,⟨Z1413,(R Z5242 u112 112),Z1413,Z1413⟩,⟨Z2246,(R (R Z7298 u16 16) u80 80),Z2246,Z2246⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z902,Z4826,Z902,Z902⟩,⟨Z1735,Z5545,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,(R Z4048 u127 127),Z292,Z292⟩,⟨Z1102,Z4981,Z1102,Z1102⟩,⟨Z1866,(R Z5778 u127 127),Z1866,Z1866⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z483,Z4318,Z483,Z483⟩,⟨Z1310,(R Z5126 u127 127),Z1310,Z1310⟩,⟨Z2136,(R (R Z6886 u16 16) u80 80),Z2136,Z2136⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z575,(R (R Z4624 u39 39) u103 103),Z575,Z575⟩,⟨(R u29 Z1468 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2284 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z615,Z4737,Z615,Z615⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z5435 u39 39) u103 103),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u45 Z2331 45),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z176,Z3842,Z176,Z176⟩,⟨(R u84 Z967 84),(R (R Z4877 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1814 u103 103),(R Z5593 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),(R Z7670 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z347,(R Z4120 u127 127),Z347,Z347⟩,⟨Z1145,(R Z5028 u127 127),Z1145,Z1145⟩,⟨Z1946,(R (R Z5856 u112 112) u127 127),Z1946,Z1946⟩,(R Z2970 u60 60)⟩,⟨⟨Z509,(R Z4418 u127 127),Z509,Z509⟩,⟨Z1353,Z5172,Z1353,Z1353⟩,⟨Z2187,(R (R Z7068 u16 16) u80 80),Z2187,Z2187⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z715,Z4761,Z715,Z715⟩,⟨(R u29 Z1565 29),Z5474,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7444 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1024 84),Z4922,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1832,(R Z5638 u112 112),Z1832,Z1832⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z389,Z4162,Z389,Z389⟩,⟨Z1184,Z5067,Z1184,Z1184⟩,⟨Z1973,(R (R Z6313 u16 16) u80 80),Z1973,Z1973⟩,(R u126 Z2991 126)⟩,⟨⟨Z539,Z4480,Z539,Z539⟩,⟨Z1383,Z5223,Z1383,Z1383⟩,⟨Z2225,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2225,Z2225⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z776,Z4804,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5514,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z4012,Z276,Z276⟩,⟨Z1042,Z4959,Z1042,Z1042⟩,⟨Z1854,(R Z5692 u127 127),Z1854,Z1854⟩,(R u126 Z2768 126)⟩,⟨⟨(R u65 Z452 65),Z4219,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1254,Z5106,Z1254,Z1254⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z559,Z4568,Z559,Z559⟩,⟨(R u32 Z1425 32),Z5251,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2253,(R (R Z7303 u16 16) u80 80),Z2253,Z2253⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z908,(R Z4837 u127 127),Z908,Z908⟩,⟨Z1751,Z5553,Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R Z7567 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z296,Z4064,Z296,Z296⟩,⟨(R Z1117 u24 24),Z4985,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1870,(R (R (R Z5795 u39 39) u103 103) u127 127),Z1870,Z1870⟩,(R u56 Z2841 56)⟩,⟨⟨Z491,(R (R Z4338 u39 39) u103 103),Z491,Z491⟩,⟨Z1322,Z5132,Z1322,Z1322⟩,⟨Z2152,(R (R Z6933 u16 16) u80 80),Z2152,Z2152⟩,(R u124 Z3102 124)⟩,⟨⟨Z585,(R (R (R Z4630 u39 39) u103 103) u112 112),Z585,Z585⟩,⟨(R u29 Z1472 29),Z5292,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3531,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z591 u16 16),(R (R (R Z4648 u39 39) u103 103) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5306 u112 112) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z159,Z3774,Z159,Z159⟩,⟨(R u84 Z924 84),(R Z4848 u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1760,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1760,Z1760⟩,⟨(R u113 Z2553 113),(R Z7641 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z305,Z4074,Z305,Z305⟩,⟨Z1128,(R (R Z4994 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u109 Z1905 109),(R Z5806 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z498,(R Z4368 u127 127),Z498,Z498⟩,⟨Z1329,Z5150,Z1329,Z1329⟩,⟨Z2164,(R (R Z6939 u16 16) u80 80),Z2164,Z2164⟩,(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4743 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5444,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z182,Z3850,Z182,Z182⟩,⟨(R u84 Z972 84),Z4906,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1820,(R (R Z5617 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z7749,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4134,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1165,(R Z5041 u127 127),Z1165,Z1165⟩,⟨Z1954,(R (R Z6234 u16 16) u80 80),Z1954,Z1954⟩,(R u124 Z2976 124)⟩,⟨⟨Z518,Z4435,Z518,Z518⟩,⟨Z1358,(R (R Z5186 u112 112) u127 127),Z1358,Z1358⟩,⟨Z2198,(R (R Z7073 u16 16) u80 80),Z2198,Z2198⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z722,Z4772,Z722,Z722⟩,⟨(R u93 Z1590 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3978,Z244,Z244⟩,⟨(R u84 Z1031 84),Z4928,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1837,(R (R Z5672 u39 39) u103 103),Z1837,Z1837⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨(R Z401 u80 80),(R Z4188 u127 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1195,Z5090,Z1195,Z1195⟩,⟨Z2041,(R (R Z6338 u16 16) u80 80),Z2041,Z2041⟩,Z3015⟩,⟨⟨Z545,Z4488,Z545,Z545⟩,⟨Z1406,Z5229,Z1406,Z1406⟩,⟨Z2236,(R (R Z7198 u16 16) u80 80),Z2236,Z2236⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4813,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5524 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z285,(R (R Z4020 u39 39) u103 103),Z285,Z285⟩,⟨(R u93 Z1076 93),Z4970,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5755,Z1859,Z1859⟩,(R u126 Z2780 126)⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨(R u93 Z1287 93),(R Z5114 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z564,Z4595,Z564,Z564⟩,⟨(R u84 Z1447 84),(R Z5272 u112 112),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 Z2271 124),(R Z7335 u24 24),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z600,(R Z4670 u127 127),Z600,Z600⟩,⟨(R u93 Z1490 93),Z5424,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3799,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z929,(R Z4863 u112 112),Z929,Z929⟩,⟨(R Z1788 u39 39),(R Z5571 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),(R Z7661 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,(R (R Z4092 u39 39) u103 103),Z328,Z328⟩,⟨Z1135,(R Z5001 u127 127),Z1135,Z1135⟩,⟨Z1924,(R (R (R Z5822 u39 39) u103 103) u127 127),Z1924,Z1924⟩,(R u113 Z2939 113)⟩,⟨⟨Z502,Z4386,Z502,Z502⟩,⟨Z1343,Z5159,Z1343,Z1343⟩,⟨Z2177,(R (R Z6944 u16 16) u80 80),Z2177,Z2177⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z671,Z4753,Z671,Z671⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5448,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2364 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3861,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1016 84),Z4911,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1824,(R Z5624 u127 127),Z1824,Z1824⟩,(R u113 Z2612 113)⟩,⟨⟨Z360,Z4144,Z360,Z360⟩,⟨Z1175,Z5058,Z1175,Z1175⟩,⟨Z1962,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1962,Z1962⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z525,Z4442,Z525,Z525⟩,⟨Z1368,Z5213,Z1368,Z1368⟩,⟨(R Z2210 u47 47),(R (R Z7077 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4777,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u32 (R (R Z1627 u16 16) u24 24) 32),(R Z5489 u112 112),(R u32 (R (R Z1627 u16 16) u24 24) 32),(R u32 (R (R Z1627 u16 16) u24 24) 32)⟩,⟨(R u49 Z2505 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3992,Z261,Z261⟩,⟨(R u84 Z1035 84),(R Z4932 u112 112),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1847,(R Z5679 u127 127),Z1847,Z1847⟩,(R u113 Z2720 113)⟩,⟨⟨Z406,Z4200,Z406,Z406⟩,⟨Z1199,Z5095,Z1199,Z1199⟩,⟨(R u56 Z2046 56),Z6541,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R Z3023 u60 60)⟩,⟨⟨Z550,(R Z4510 u127 127),Z550,Z550⟩,⟨Z1410,Z5238,Z1410,Z1410⟩,⟨Z2240,(R (R Z7294 u16 16) u80 80),Z2240,Z2240⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,(R (R Z4818 u39 39) u103 103),Z883,Z883⟩,⟨Z1730,(R Z5531 u127 127),Z1730,Z1730⟩,⟨(R u49 Z2524 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z289,(R Z4045 u127 127),Z289,Z289⟩,⟨Z1091,(R Z4974 u112 112),Z1091,Z1091⟩,⟨Z1863,(R (R (R Z5767 u39 39) u103 103) u127 127),Z1863,Z1863⟩,(R u56 Z2792 56)⟩,⟨⟨Z477,Z4314,Z477,Z477⟩,⟨Z1304,Z5120,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z6840,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z569,(R (R Z4621 u39 39) u103 103),Z569,Z569⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5279,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2278 124),(R Z7341 u24 24),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z612 u80 80),Z4733,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z5431,Z1500,Z1500⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u84 Z173 84),Z3829,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z958 u20 20),(R Z4871 u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1811,Z5589,Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R Z7667 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z334,Z4097,Z334,Z334⟩,⟨Z1142,(R (R Z5021 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1940,(R Z5838 u112 112),Z1940,Z1940⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z506,Z4395,Z506,Z506⟩,⟨Z1349,(R (R Z5166 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2184,Z7017,Z2184,Z2184⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z695 u16 16),Z4758,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z5465 u39 39) u103 103),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨Z2446,(R (R Z7440 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1021 84),Z4915,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1828,(R (R (R Z5631 u39 39) u103 103) u127 127),Z1828,Z1828⟩,(R u113 Z2617 113)⟩,⟨⟨Z380,(R (R Z4158 u39 39) u103 103),Z380,Z380⟩,⟨Z1180,Z5064,Z1180,Z1180⟩,⟨Z1969,(R (R Z6307 u16 16) u80 80),Z1969,Z1969⟩,(R u124 Z2988 124)⟩,⟨⟨Z533,(R Z4467 u127 127),Z533,Z533⟩,⟨Z1376,(R Z5217 u112 112),Z1376,Z1376⟩,⟨Z2217,(R Z7110 u24 24),Z2217,Z2217⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨(R Z772 u80 80),Z4800,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),(R (R Z5502 u112 112) u127 127),(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z4000,Z265,Z265⟩,⟨(R u84 Z1039 84),Z4956,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1851,(R (R (R Z5686 u39 39) u103 103) u127 127),Z1851,Z1851⟩,(R u56 Z2746 56)⟩,⟨⟨(R u65 Z441 65),Z4214,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1233 84),Z5102,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u56 Z2050 56),(R Z6736 u24 24),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u124 Z3034 124)⟩,⟨⟨Z556,(R (R Z4560 u39 39) u103 103),Z556,Z556⟩,⟨(R u32 Z1414 32),(R Z5246 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2247,(R (R Z7299 u16 16) u80 80),Z2247,Z2247⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z904 u20 20),Z4829,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1736,(R Z5550 u127 127),Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z293,Z4050,Z293,Z293⟩,⟨Z1113,Z4982,Z1113,Z1113⟩,⟨Z1867,(R (R Z5789 u39 39) u103 103),Z1867,Z1867⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z486,Z4319,Z486,Z486⟩,⟨Z1316,Z5129,Z1316,Z1316⟩,⟨Z2139,(R Z6889 u24 24),Z2139,Z2139⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z579,(R (R Z4627 u39 39) u103 103),Z579,Z579⟩,⟨(R u29 Z1469 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2288 124),(R (R Z7400 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3587,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z616 u80 80),Z4738,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1505 29),Z5436,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3843,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z968 84),(R (R (R Z4878 u39 39) u103 103) u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1815,(R Z5597 u127 127),Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z7671 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4122,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1146,(R (R Z5029 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1947,(R (R Z6042 u16 16) u80 80),Z1947,Z1947⟩,(R Z2971 u62 62)⟩,⟨⟨Z510,Z4421,Z510,Z510⟩,⟨Z1354,(R Z5173 u112 112),Z1354,Z1354⟩,⟨Z2188,(R (R Z7069 u16 16) u80 80),Z2188,Z2188⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z718 u80 80),(R Z4763 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),Z5475,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7445 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1025 84),Z4923,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1833,(R Z5642 u127 127),Z1833,Z1833⟩,(R u124 Z2662 124)⟩,⟨⟨Z391,Z4163,Z391,Z391⟩,⟨Z1186,(R Z5068 u112 112),Z1186,Z1186⟩,⟨Z1974,(R (R Z6315 u16 16) u80 80),Z1974,Z1974⟩,Z2992⟩,⟨⟨Z541,(R (R Z4482 u39 39) u103 103),Z541,Z541⟩,⟨Z1400,Z5225,Z1400,Z1400⟩,⟨Z2229,(R (R Z7191 u16 16) u80 80),Z2229,Z2229⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4805 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5515,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,Z4014,Z277,Z277⟩,⟨(R u29 Z1044 29),Z4960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1855,(R Z5693 u112 112),Z1855,Z1855⟩,(R u126 Z2769 126)⟩,⟨⟨Z455,(R (R Z4222 u39 39) u103 103),Z455,Z455⟩,⟨(R u29 Z1255 29),(R (R Z5107 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6782 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u124 Z3080 124)⟩,⟨⟨Z560,(R (R Z4589 u39 39) u103 103),Z560,Z560⟩,⟨(R (R Z1437 u20 20) u60 60),Z5252,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2255,(R (R Z7304 u16 16) u80 80),Z2255,Z2255⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z920 84),Z4840,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1753,(R Z5554 u112 112),Z1753,Z1753⟩,⟨Z2548,(R Z7571 u24 24),Z2548,Z2548⟩⟩,⟨⟨Z297,Z4066,Z297,Z297⟩,⟨(R Z1118 u24 24),(R Z4986 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,(R u56 Z2843 56)⟩,⟨⟨Z492,(R (R Z4340 u39 39) u103 103),Z492,Z492⟩,⟨Z1323,(R Z5133 u112 112),Z1323,Z1323⟩,⟨Z2156,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2156,Z2156⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4631 u39 39) u103 103) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5293 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3533,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z593,Z4652,Z593,Z593⟩,⟨(R u93 Z1485 93),Z5419,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3783,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z926,Z4859,Z926,Z926⟩,⟨Z1761,(R (R (R Z5565 u39 39) u103 103) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z7645 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z4087,Z308,Z308⟩,⟨Z1131,Z4995,Z1131,Z1131⟩,⟨(R u109 Z1906 109),(R (R Z5810 u112 112) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z499,Z4370,Z499,Z499⟩,⟨Z1330,(R Z5156 u127 127),Z1330,Z1330⟩,⟨Z2171,(R (R Z6940 u16 16) u80 80),Z2171,Z2171⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4744,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5445,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u84 Z183 84),Z3854,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z979,Z4907,Z979,Z979⟩,⟨Z1821,Z5618,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z7770,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,⟨Z1167,(R Z5042 u112 112),Z1167,Z1167⟩,⟨Z1956,(R (R Z6295 u16 16) u80 80),Z1956,Z1956⟩,(R u126 Z2978 126)⟩,⟨⟨Z519,(R (R Z4437 u39 39) u103 103),Z519,Z519⟩,⟨Z1359,Z5208,Z1359,Z1359⟩,⟨Z2199,(R (R Z7074 u16 16) u80 80),Z2199,Z2199⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z724,Z4774,Z724,Z724⟩,⟨(R u93 Z1591 93),(R (R (R Z5483 u39 39) u103 103) u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3980,Z247,Z247⟩,⟨(R u84 Z1032 84),(R (R Z4929 u39 39) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1838,Z5673,Z1838,Z1838⟩,(R u113 Z2708 113)⟩,⟨⟨Z402,Z4194,Z402,Z402⟩,⟨Z1196,Z5092,Z1196,Z1196⟩,⟨(R u56 Z2042 56),(R (R Z6341 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3016⟩,⟨⟨Z546,(R Z4493 u112 112),Z546,Z546⟩,⟨Z1407,(R Z5230 u112 112),Z1407,Z1407⟩,⟨Z2237,(R (R Z7199 u16 16) u80 80),Z2237,Z2237⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4814,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5525,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z286,Z4024,Z286,Z286⟩,⟨(R u93 Z1077 93),(R (R Z4971 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R Z5760 u127 127),Z1860,Z1860⟩,(R Z2783 u120 120)⟩,⟨⟨Z472,(R Z4234 u112 112),Z472,Z472⟩,⟨(R u93 Z1292 93),Z5117,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3086 124)⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5276 u127 127),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2272,(R Z7336 u24 24),Z2272,Z2272⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z601,(R Z4671 u127 127),Z601,Z601⟩,⟨(R u93 Z1493 93),Z5425,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3800,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z934,(R Z4867 u127 127),Z934,Z934⟩,⟨Z1789,(R Z5572 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z7662 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z4093,Z329,Z329⟩,⟨Z1137,(R (R Z5013 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1931,(R (R (R Z5823 u39 39) u103 103) u112 112),Z1931,Z1931⟩,(R Z2942 u125 125)⟩,⟨⟨Z503,(R (R Z4390 u39 39) u103 103),Z503,Z503⟩,⟨Z1344,(R Z5160 u112 112),Z1344,Z1344⟩,⟨Z2180,(R Z6974 u24 24),Z2180,Z2180⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),Z4754,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,(R Z5449 u112 112),Z1553,Z1553⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7437 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3866,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1018 84),Z4912,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1825,(R (R Z5625 u39 39) u103 103),Z1825,Z1825⟩,(R u113 Z2613 113)⟩,⟨⟨Z366,Z4152,Z366,Z366⟩,⟨Z1177,Z5059,Z1177,Z1177⟩,⟨Z1963,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1963,Z1963⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z529,Z4443,Z529,Z529⟩,⟨Z1369,(R (R Z5214 u39 39) u103 103),Z1369,Z1369⟩,⟨(R Z2211 u47 47),(R (R Z7078 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z767,(R Z4779 u112 112),Z767,Z767⟩,⟨(R (R u32 (R Z1628 u24 24) 32) u64 64),(R Z5493 u127 127),(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3993,Z262,Z262⟩,⟨(R u84 Z1036 84),(R Z4936 u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1848,(R (R Z5680 u39 39) u103 103),Z1848,Z1848⟩,(R Z2731 u125 125)⟩,⟨⟨(R u1 Z408 1),Z4202,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,Z5096,Z1200,Z1200⟩,⟨(R u56 Z2047 56),(R (R Z6716 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3028 124)⟩,⟨⟨Z551,(R Z4511 u127 127),Z551,Z551⟩,⟨Z1411,(R (R Z5239 u39 39) u103 103),Z1411,Z1411⟩,⟨Z2242,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2242,Z2242⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z900,Z4819,Z900,Z900⟩,⟨Z1731,(R (R Z5543 u39 39) u103 103),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,(R Z4046 u127 127),Z290,Z290⟩,⟨Z1095,(R Z4978 u127 127),Z1095,Z1095⟩,⟨Z1864,Z5768,Z1864,Z1864⟩,(R u56 Z2796 56)⟩,⟨⟨Z478,Z4316,Z478,Z478⟩,⟨Z1307,Z5121,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6848,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3092 124)⟩,⟨⟨Z573,(R (R Z4622 u39 39) u103 103),Z573,Z573⟩,⟨(R u124 Z1455 124),(R Z5280 u112 112),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2282 124),Z7356,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z613 u80 80),Z4734,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5433,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨Z2329,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z174,Z3830,Z174,Z174⟩,⟨(R Z959 u20 20),(R Z4875 u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1812 u103 103),(R (R Z5590 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R Z7668 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z4100,Z340,Z340⟩,⟨Z1143,Z5022,Z1143,Z1143⟩,⟨Z1943,(R Z5842 u127 127),Z1943,Z1943⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z507,Z4397,Z507,Z507⟩,⟨Z1350,(R (R (R Z5167 u39 39) u103 103) u112 112),Z1350,Z1350⟩,⟨Z2185,(R (R Z7038 u16 16) u80 80),Z2185,Z2185⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z696,Z4759,Z696,Z696⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5472 u127 127),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7441 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1022 84),(R Z4916 u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1830,(R Z5633 u112 112),Z1830,Z1830⟩,Z2626⟩,⟨⟨Z382,(R (R Z4159 u39 39) u103 103),Z382,Z382⟩,⟨Z1181,(R (R Z5065 u39 39) u103 103),Z1181,Z1181⟩,⟨Z1971,(R (R Z6309 u16 16) u80 80),Z1971,Z1971⟩,(R u126 Z2989 126)⟩,⟨⟨Z536,(R Z4468 u127 127),Z536,Z536⟩,⟨Z1380,(R Z5221 u127 127),Z1380,Z1380⟩,⟨Z2220,(R (R Z7188 u16 16) u80 80),Z2220,Z2220⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z4801,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),Z5512,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z4002,Z267,Z267⟩,⟨(R u84 Z1040 84),Z4957,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1852,Z5687,Z1852,Z1852⟩,(R u56 Z2747 56)⟩,⟨⟨(R u65 Z446 65),Z4215,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1239 84),Z5103,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2069,(R (R Z6749 u16 16) u80 80),Z2069,Z2069⟩,(R u124 Z3035 124)⟩,⟨⟨Z557,Z4564,Z557,Z557⟩,⟨Z1416,Z5249,Z1416,Z1416⟩,⟨Z2249,(R (R Z7300 u16 16) u80 80),Z2249,Z2249⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z906 u20 20),(R (R Z4830 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1737,(R (R Z5551 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R Z7505 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z294,Z4052,Z294,Z294⟩,⟨Z1114,(R (R Z4983 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1868,(R (R Z5790 u39 39) u103 103),Z1868,Z1868⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z488,Z4322,Z488,Z488⟩,⟨Z1318,(R (R Z5130 u39 39) u103 103),Z1318,Z1318⟩,⟨Z2150,(R (R Z6902 u16 16) u80 80),Z2150,Z2150⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z580,(R (R Z4628 u39 39) u103 103),Z580,Z580⟩,⟨(R u29 Z1470 29),(R (R (R Z5287 u39 39) u103 103) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2290 u112 112),(R (R Z7402 u16 16) u80 80),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z617 u80 80),Z4739,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1506 29),Z5437,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z178,Z3847,Z178,Z178⟩,⟨(R u84 Z969 84),(R (R (R Z4882 u39 39) u103 103) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1817 u103 103),(R (R Z5609 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z7733,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4130,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1147,(R (R Z5030 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1948,(R (R Z6043 u16 16) u80 80),Z1948,Z1948⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z511,Z4422,Z511,Z511⟩,⟨Z1355,(R Z5177 u127 127),Z1355,Z1355⟩,⟨Z2189,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2189,Z2189⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z719 u80 80),(R Z4767 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5476 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7446 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1026 84),Z4924,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1834,(R (R Z5646 u112 112) u127 127),Z1834,Z1834⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z395,Z4164,Z395,Z395⟩,⟨Z1190,(R Z5072 u127 127),Z1190,Z1190⟩,⟨Z1975,(R (R Z6321 u16 16) u80 80),Z1975,Z1975⟩,Z2999⟩,⟨⟨Z542,(R (R Z4483 u39 39) u103 103),Z542,Z542⟩,⟨Z1401,Z5226,Z1401,Z1401⟩,⟨Z2230,(R (R Z7194 u16 16) u80 80),Z2230,Z2230⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4806,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5516 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z4016,Z281,Z281⟩,⟨(R u29 Z1050 29),(R Z4961 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1856,(R Z5697 u127 127),Z1856,Z1856⟩,Z2770⟩,⟨⟨Z459,(R (R Z4223 u39 39) u103 103),Z459,Z459⟩,⟨(R u29 Z1260 29),Z5108,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z6783 u16 16) u80 80),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,(R u124 Z3081 124)⟩,⟨⟨Z561,(R (R Z4590 u39 39) u103 103),Z561,Z561⟩,⟨(R u84 Z1441 84),(R Z5253 u112 112),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2260,(R (R Z7305 u16 16) u80 80),Z2260,Z2260⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R u84 Z921 84),(R (R Z4841 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1755,(R Z5558 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z7576 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z299,Z4070,Z299,Z299⟩,⟨(R Z1119 u24 24),(R Z4990 u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1879 45),(R Z5797 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u56 Z2846 56)⟩,⟨⟨Z495,Z4343,Z495,Z495⟩,⟨Z1325,(R Z5137 u127 127),Z1325,Z1325⟩,⟨Z2157,(R (R Z6935 u16 16) u80 80),Z2157,Z2157⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4632 u39 39) u103 103) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5297 u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32357 ok32357)
