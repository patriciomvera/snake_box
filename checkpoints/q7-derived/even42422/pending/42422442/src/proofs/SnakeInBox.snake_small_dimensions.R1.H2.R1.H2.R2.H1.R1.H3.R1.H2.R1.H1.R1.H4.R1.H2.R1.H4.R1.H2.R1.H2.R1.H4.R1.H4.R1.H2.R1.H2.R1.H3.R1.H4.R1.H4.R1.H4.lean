import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s37788 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 1044916484389896200) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 900825483422752832) (lf 891820483728162884) (lf 16308953267)) (node (lf 44535523106831) (lf 7527091329569755938856) (lf 44535523106831) (lf 44535523106831)) (node (lf 108807751488355205487820872) (lf 7896161326730020814902) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9961593105863866925062) (lf 3539279) (lf 972858889278226444) (lf 9961593105863866925062)) (node (lf 9076653868811560468630) (lf 1144026468625399884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 9371756731943835041836) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192090799) (lf 8855392028460266979400) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1288081172555022350) (lf 3441023) (lf 8559964871516177481748) (lf 1288081172555022350)) (node (lf 1548461) (lf 7379454321087469649950) (lf 1548461) (lf 1548461)) (node (lf 680011) (lf 7896026214343152943150) (lf 680011) (lf 680011)) (node (lf 65428660084791) (lf 9372026976508780085344) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 128105521160359) (lf 1008900885470511148) (lf 8560036937906308562980) (lf 128105521160359)) (node (lf 44535120453701) (lf 8855337962174994251806) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 7527172400960118521908) (lf 1990885) (lf 1990885)) (node (lf 16376496316) (lf 1107975678689460260) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 872488965) (lf 3326259) (lf 1062939679260966920) (lf 872488965)) (node (lf 134702322573477) (lf 1008911876090232867) (lf 8560262136579375169606) (lf 134702322573477)) (node (lf 62128917192781) (lf 8265042157312772997160) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904835670185) (lf 900825483825446976) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954862087049461892) (lf 3359067) (lf 972885277557686284) (lf 954862087049461892)) (node (lf 4362543145) (lf 139646433083459) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571270) (lf 9150449846254446313516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856913489) (lf 1144026463994495052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1400995) (lf 878307491057238046) (lf 8560117993903508357140) (lf 1400995)) (node (lf 12819292335) (lf 8264916051025648255006) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 9150485876150976970798) (lf 6510321741) (lf 6510321741)) (node (lf 136905775440055) (lf 134150821412872) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11068316684945203691532) (lf 95668451000366) (lf 8781541981979301953572) (lf 11068316684945203691532)) (node (lf 57730333810761) (lf 8265096195010743402526) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 1008905279020580916) (lf 7047258181) (lf 7047258181)) (node (lf 8523751521) (lf 1098979474550980664) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 1107986671322202120) (lf 1543577607)) (node (lf 31339772796967) (lf 109956397858883) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1144006672785195048) (lf 1744981) (lf 1744981)) (node (lf 1941613) (lf 1008911876090347584) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 3228009) (lf 747687700647411726) (lf 118209782210711)) (node (lf 516157) (lf 1008923975214694486) (lf 516157) (lf 516157)) (node (lf 8120901719) (lf 1080958476085739564) (lf 8120901719) (lf 8120901719)) (node (lf 16577880243) (lf 963886874261880910) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724216359) (lf 1116982328389730334) (lf 8560262109091584475156) (lf 30239724216359)) (node (lf 1614019) (lf 6715425577628246376478) (lf 1614019) (lf 1614019)) (node (lf 6376054863) (lf 8855392014166615818286) (lf 6376054863) (lf 6376054863)) (node (lf 8121147497) (lf 108862053597198) (lf 8121147497) (lf 8121147497))) (node (node (lf 61026049810447) (lf 900818886352986164) (lf 8560118003799113007142) (lf 61026049810447)) (node (lf 1663051) (lf 7084324435803647606824) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 9150666023434607001652) (lf 16443547813) (lf 16443547813)) (node (lf 3482023) (lf 1071975468972752984) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899282953) (lf 3211591) (lf 1044953867785797640) (lf 4899282953)) (node (lf 135802505339063) (lf 112161125417036) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771141) (lf 7084333445201925619756) (lf 134704738771141) (lf 134704738771141)) (node (lf 15906480301) (lf 9150666030031676768320) (lf 15906480301) (lf 15906480301))) (node (node (lf 5973155861) (lf 3309941) (lf 972878680487821326) (lf 5973155861)) (node (lf 1564827) (lf 1144037459110920259) (lf 1564827) (lf 1564827)) (node (lf 123709622493385) (lf 9372026947921477763116) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712114405) (lf 8855401042256591503444) (lf 16712114405) (lf 16712114405))) (node (node (lf 1384489) (lf 1008898681950724136) (lf 7969822184643240591382) (lf 1384489)) (node (lf 8412634141899923931268) (lf 7896026205547059920926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288977) (lf 819754093462863924) (lf 6510288977) (lf 6510288977)) (node (lf 136905775456473) (lf 828747553654112278) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1581231) (lf 1144013269854871604) (lf 8707746009480191049784) (lf 1581231)) (node (lf 100344827939109294114947140) (lf 8264925063722461151272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 8265042165009354391606) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 91262015356936) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 828744798566531080) (lf 1335429)) (node (lf 31339638579237) (lf 918839882200670272) (lf 972885277557784644) (lf 31339638579237)) (node (lf 100949364644900102929465414) (lf 9150404808059149271080) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 108807751488355205487591464) (lf 9371900852629469298742) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10134659219) (lf 3293521) (lf 828752495148040204) (lf 10134659219)) (node (lf 66524279136309) (lf 117653516173379) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 7896026213243641315372) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773485231) (lf 9150548940839411433544) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12819095703) (lf 3244417) (lf 7969732111551181389844) (lf 12819095703)) (node (lf 4362592287) (lf 8264898036627138740254) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 9371765740242601426990) (lf 1810643) (lf 1810643)) (node (lf 113039213253971786519593014) (lf 10401988616) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 15637881001) (lf 1080958476085649452) (lf 7305739405685070168100) (lf 15637881001)) (node (lf 48933703852103) (lf 7822338308443889827870) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 8265042163909842763828) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 91269867634726) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 91264834125832) (lf 1409392645)) (node (lf 134702859493557) (lf 1080969474624847936) (lf 1071975465952673872) (lf 134702859493557)) (node (lf 12396716473473078771784) (lf 918826688195428392) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9150634525732254580904) (lf 8855337980866691924032) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3691175955) (lf 3318163) (lf 135247849717772) (lf 3691175955)) (node (lf 106115288719541) (lf 963886881576763476) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 7896107278036934131756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7584161873) (lf 9150539935839179931724) (lf 7584161873) (lf 7584161873))) (node (node (lf 29140078338053) (lf 918823944785068062) (lf 9076626827968315326484) (lf 29140078338053)) (node (lf 17114325167) (lf 6641611579735509680158) (lf 17114325167) (lf 17114325167)) (node (lf 761933) (lf 8265060175009817395246) (lf 761933) (lf 761933)) (node (lf 140204310323415) (lf 90170355646476) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 90673421238057828838834188) (lf 1008901980485607470) (lf 1071946878650286116) (lf 90673421238057828838834188)) (node (lf 99135754527527676485877828) (lf 8265105202209998159902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 7896161325630509187124) (lf 7315693605) (lf 7315693605)) (node (lf 8121098305) (lf 1044942876092203076) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 1044942872669356040) (lf 2617368583)) (node (lf 65424633258023) (lf 963880277192015907) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 9150539916047970631720) (lf 48933972254741) (lf 48933972254741)) (node (lf 13429734148748914294828) (lf 7896161332227578953792) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 963870386419851410) (lf 3359083) (lf 90165322481678) (lf 963870386419851410)) (node (lf 516147) (lf 1080981565829988419) (lf 516147) (lf 516147)) (node (lf 66526426865737) (lf 8265096202707324796972) (lf 66526426865737) (lf 66526426865737)) (node (lf 64328208916533) (lf 1144030862041055310) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 88859811120682653817520134) (lf 774711505823563816) (lf 8707908119275567382548) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 810734799580200990) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 8855401021365870575662) (lf 6375989279) (lf 6375989279)) (node (lf 66528440295481) (lf 698140415546802196) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11142328850567594852390) (lf 98961281540148) (lf 1044926379995037734) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 8264916056523206393896) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 7527136373262611120182) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 1108016360619688046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 5033287691) (lf 3375433) (lf 1071984262045827080) (lf 5033287691)) (node (lf 100617327796375) (lf 954875276826345539) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 8855220876281263800364) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856929839) (lf 7822338331533634011208) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1261056277933637640) (lf 3277175) (lf 127550328799246) (lf 1261056277933637640)) (node (lf 855787295240175770) (lf 1117024662070427760) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1008925627905638600) (lf 810743595673223214) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905641205941) (lf 9150593983432754987092) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31338833174537) (lf 1144006675268616232) (lf 8560172038198548529174) (lf 31338833174537)) (node (lf 47834058006599) (lf 7379562407478526738462) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095064) (lf 8855256909476329340980) (lf 123709958095064) (lf 123709958095064)) (node (lf 136905641238713) (lf 1044920335768289302) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 16174817453) (lf 100060793167926) (lf 7969885253729721565240) (lf 16174817453)) (node (lf 100344827939107644646129676) (lf 7084360464600666636328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911015) (lf 918834384776822838) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 118753161494536) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1071939182068416520) (lf 1335431)) (node (lf 64325255864357) (lf 107215269249088) (lf 8560262135479863541828) (lf 64325255864357)) (node (lf 44535523156041) (lf 7822284270745919422504) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789404841) (lf 9371909859828724056118) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 434197) (lf 3424597) (lf 91264834125836) (lf 434197)) (node (lf 3825655849) (lf 131948912164899) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881943) (lf 9371765739143089799212) (lf 122610110881943) (lf 122610110881943)) (node (lf 1080995317913796782) (lf 9371954905720602493000) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1843359) (lf 783715955963707422) (lf 6789149498030877360148) (lf 1843359)) (node (lf 8523341879) (lf 6420241643651337650206) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 7822284274044454305838) (lf 1827019) (lf 1827019)) (node (lf 113039213249465437307715638) (lf 91269867290632) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 11745468587) (lf 1144021519279570988) (lf 8707691955289546227748) (lf 11745468587)) (node (lf 48933166964745) (lf 9150503881753393463326) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 918833285265195060) (lf 1925315) (lf 1925315)) (node (lf 140204243271902) (lf 1107976778201088038) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 1071947978161569800) (lf 4630683653)) (node (lf 134702859460757) (lf 1116998271643877440) (lf 1108016358136594512) (lf 134702859460757)) (node (lf 7718215763) (lf 8855355982071061905448) (lf 7718215763) (lf 7718215763)) (node (lf 7449976939) (lf 7822338327135587500096) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838725143) (lf 3473761) (lf 828743699054886926) (lf 5838725143)) (node (lf 136901614297257) (lf 1080980466318344259) (lf 136901614297257) (lf 136901614297257)) (node (lf 48934106603593) (lf 9371846803936382615596) (lf 48934106603593) (lf 48934106603593)) (node (lf 16175194345) (lf 9150548943038434689100) (lf 16175194345) (lf 16175194345))) (node (node (lf 88255274414894044026257412) (lf 954849988058832926) (lf 8707745989688981749780) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 7527055295275178770462) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 954858784151945262) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968232630) (lf 127553751547916) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12684992677) (lf 1116988373153112110) (lf 8707836070477622345764) (lf 12684992677)) (node (lf 128107668906183) (lf 8855446048566051340318) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 9371900851529957670964) (lf 15906709733) (lf 15906709733)) (node (lf 1729451534196801600) (lf 1044943975603830854) (lf 1729451534196801600) (lf 1729451534196801600)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 972886377069330440) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 1008916280780783688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 9371909852132142661672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15906726061) (lf 9371900858127027437632) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675913) (lf 3244399) (lf 1071946878649925646) (lf 1543675913)) (node (lf 1007659) (lf 1144031961552699459) (lf 1007659) (lf 1007659)) (node (lf 8120967257) (lf 8265105209906579554348) (lf 8120967257) (lf 8120967257)) (node (lf 112434528969722038816768052) (lf 1144031961552699470) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 100617059360903) (lf 864783498371137576) (lf 738672807629848598) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 8855247890182446678046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 9150593962542034059310) (lf 15101321375) (lf 15101321375)) (node (lf 66528306077753) (lf 828743703551475732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12819226791) (lf 963869282075697204) (lf 8781623047872106397734) (lf 12819226791)) (node (lf 44535388921925) (lf 6641611585233067819048) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986864231) (lf 8265006136212335362102) (lf 7986864231) (lf 7986864231)) (node (lf 3195149) (lf 101158827950088) (lf 3195149) (lf 3195149)))) (node (node (node (lf 5167751181) (lf 3391821) (lf 1108016358136594440) (lf 5167751181)) (node (lf 135802505322663) (lf 1008918473160097859) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 7379508371979579588652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438324303) (lf 9371864833728054919240) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 3424633) (lf 1071984262045827086) (lf 1269899)) (node (lf 532541) (lf 1144050655733727352) (lf 532541) (lf 532541)) (node (lf 1117015867454554312) (lf 8855247898978539700270) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16443416757) (lf 9372062998708729348180) (lf 16443416757) (lf 16443416757))) (node (node (lf 57728185999397) (lf 864785690951942188) (lf 972859988790345750) (lf 57728185999397)) (node (lf 98531217821735768159698950) (lf 7896071241543333707806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827459) (lf 7527136372163099492404) (lf 827459) (lf 827459)) (node (lf 1121531563521933496) (lf 747687708499165220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1974465) (lf 963877534855512118) (lf 1044936275599687736) (lf 1974465)) (node (lf 1062970472097464516) (lf 7822230227550390878248) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9076870068535266164902) (lf 8855355989767643299894) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 675621309442588680) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335443) (lf 3359023) (lf 891802890870751240) (lf 1335443)) (node (lf 93091568025198314593337364) (lf 963875879145439267) (lf 972886377069412422) (lf 93091568025198314593337364)) (node (lf 62127843434569) (lf 9150449844055423057960) (lf 62127843434569) (lf 62127843434569)) (node (lf 136904835899561) (lf 9150666024534118629430) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283269) (lf 3424599) (lf 101160438923276) (lf 117110136283269)) (node (lf 4362543157) (lf 136350381572174) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 7822284272944942678060) (lf 118211661586583) (lf 118211661586583)) (node (lf 1974385) (lf 954875276826361932) (lf 1974385) (lf 1974385))) (node (node (lf 319523) (lf 819744752982736926) (lf 7231952420594004721684) (lf 319523)) (node (lf 12953575607) (lf 7379472335485979164702) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 9150449847353957941294) (lf 1663131) (lf 1663131)) (node (lf 140204444672231) (lf 10402529288) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8633859947400709554314) (lf 864786790463569966) (lf 7969876235535350530084) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 1080950779504345118) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 8855355988668131672116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148553160883421374) (lf 101165472284728) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 972878680487821320) (lf 13221798021)) (node (lf 9002839869819446395028) (lf 1144019866924638272) (lf 9076870059731589120088) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 963862685006020648) (lf 14295916691) (lf 14295916691)) (node (lf 15906726059) (lf 9150503900445091135552) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 3309923) (lf 738672804676943886) (lf 100615985488019)) (node (lf 1116998273120780468) (lf 1117009268907638868) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526963769431) (lf 9371864818334892130348) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986913395) (lf 9371954907919625748556) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412490009117514285188) (lf 1008893184392585246) (lf 972858889278717972) (lf 8412490009117514285188)) (node (lf 565315) (lf 8264925058224903012382) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 1116988373153202222) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 90170355646478) (lf 2039929) (lf 2039929))) (node (node (lf 1062952877763674276) (lf 864790095440904244) (lf 8781713118765142343716) (lf 1062952877763674276)) (node (lf 127556839325892) (lf 9372026940224896368670) (lf 127556839325892) (lf 127556839325892)) (node (lf 16443613413) (lf 9371909858729212428340) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 130852286480464) (lf 3293443) (lf 3293443)))) (node (node (node (lf 108862792450183) (lf 3260741) (lf 118753162035208) (lf 108862792450183)) (node (lf 101717107957911) (lf 1117002666804314179) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 9150666016837537234984) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175177901) (lf 9371909865326282195008) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972877321) (lf 3482023) (lf 1062940778772611086) (lf 5972877321)) (node (lf 1548459) (lf 1117015863829921888) (lf 1548459) (lf 1548459)) (node (lf 136903762043093) (lf 8855446056262632734764) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641320661) (lf 1117024657037197390) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8486322024707362447522) (lf 918826693899681832) (lf 7969741119849947774998) (lf 8486322024707362447522)) (node (lf 125908377247941) (lf 7379517371482252951582) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 9372062977818008420398) (lf 1843297) (lf 1843297)) (node (lf 113643491687329514818043960) (lf 972862741596012564) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1071961176664260774) (lf 1080962877555081268) (lf 7305793459875714990136) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 7527055300772736909352) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 7527172402059630149686) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 129749619933192) (lf 3375385) (lf 3375385)))) (node (node (node (lf 25840603750407) (lf 3539277) (lf 675621309442588684) (lf 25840603750407)) (node (lf 9076653869361651925158) (lf 1117004865827602499) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 7896017206044386557996) (lf 65426915254295) (lf 65426915254295)) (node (lf 110621361578709332567834670) (lf 1117002666804363336) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 156136825651212) (lf 3416479) (lf 7231799298206673846292) (lf 156136825651212)) (node (lf 12953559221) (lf 6420223629252828135454) (lf 12953559221) (lf 12953559221)) (node (lf 1007709) (lf 7379517380278345973806) (lf 1007709) (lf 1007709)) (node (lf 69827109511255) (lf 9150666042126304673878) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11342766245) (lf 94568939372588) (lf 8781623039076013375510) (lf 11342766245)) (node (lf 1035937878814244998) (lf 9371810767442782191646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 876611) (lf 8265006135112823734324) (lf 876611) (lf 876611)) (node (lf 1040507) (lf 90170356006948) (lf 1040507) (lf 1040507))) (node (node (lf 92487031301390908245950482) (lf 1080963977066709046) (lf 8560262128882793775160) (lf 92487031301390908245950482)) (node (lf 1062970472097464516) (lf 9150395800859894513704) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66528037642313) (lf 1008906378532208694) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 882786895388639240) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1106053) (lf 3260709) (lf 1071938082556772360) (lf 1106053)) (node (lf 16308920467) (lf 900827140743299136) (lf 7969885260326791331908) (lf 16308920467)) (node (lf 61028331806735) (lf 7822239234749645635624) (lf 61028331806735) (lf 61028331806735)) (node (lf 108807751488355205487820840) (lf 8265096208204882935862) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9961593105864873598982) (lf 3178833) (lf 1044916484389896204) (lf 9961593105864873598982)) (node (lf 1515577) (lf 116553870327875) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 7084369473998944649260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203907735783) (lf 9150539933640156676168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1288081174635470870) (lf 3506559) (lf 8781325800401094754324) (lf 1288081174635470870)) (node (lf 1564735) (lf 7527028273677414498334) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 8264961095818015064110) (lf 1007699) (lf 1007699)) (node (lf 69826975162423) (lf 9372063005305799114848) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12416524453) (lf 1008900880973979692) (lf 8707610890496253411364) (lf 12416524453)) (node (lf 48933166964805) (lf 9150485867354883948574) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 900818886755680308) (lf 1876163) (lf 1876163)) (node (lf 16376365244) (lf 828753601303609382) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 1071946878649925640) (lf 1409359877)) (node (lf 134702322573461) (lf 1008911880586788928) (lf 8707836089169320017990) (lf 134702322573461)) (node (lf 62128917192777) (lf 8855337967672552390696) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052579048063176) (lf 7822320312737077985344) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 116560313360516) (lf 3391835) (lf 1062957271447273484) (lf 116560313360516)) (node (lf 66524816023593) (lf 139651063988302) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191327264458147414166) (lf 9371810775139363586092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7584211025) (lf 7896161338824648720460) (lf 7584211025) (lf 7584211025))) (node (node (lf 1466531) (lf 900809546275553310) (lf 8707691946493453205524) (lf 1466531)) (node (lf 12819292319) (lf 8855211861385427648542) (lf 12819292319) (lf 12819292319)) (node (lf 794717) (lf 9371846805035894243374) (lf 794717) (lf 794717)) (node (lf 136905775308983) (lf 135250333057032) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11068532865973856059428) (lf 954858784151855150) (lf 972867685371740196) (lf 11068532865973856059428)) (node (lf 48933703852041) (lf 8855392005370522796062) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258149) (lf 1080962874132250676) (lf 7047258149) (lf 7047258149)) (node (lf 8523751489) (lf 1107986673805738040) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 891820483057057800) (lf 2617319431)) (node (lf 31339772698647) (lf 109964249645128) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610195) (lf 7896161319033439420456) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129722466349) (lf 1080969471202017344) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145159) (lf 3260777) (lf 828752495148040206) (lf 118209782145159)) (node (lf 499763) (lf 1008923970718318659) (lf 499763) (lf 499763)) (node (lf 53332287332425) (lf 1116987273641574444) (lf 53332287332425) (lf 53332287332425)) (node (lf 1108019665060905138) (lf 1008922871206674510) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 25841275035655) (lf 1116979577060089886) (lf 8707836061681529323540) (lf 25841275035655)) (node (lf 1630403) (lf 7084360459103108497438) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 9150539919346505515054) (lf 8523604055) (lf 8523604055)) (node (lf 8121147481) (lf 10402529294) (lf 8121147481) (lf 8121147481))) (node (node (lf 61026049777679) (lf 900827139937992756) (lf 8707691956389057855526) (lf 61026049777679)) (node (lf 5302231115) (lf 7379472340983537303592) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 9372026952319524274228) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 1071984265065775208) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152082650513412) (lf 3227975) (lf 1062968266563715080) (lf 9740205152082650513412)) (node (lf 101717107859607) (lf 112155421147203) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 783720898397323308) (lf 119311307415701) (lf 119311307415701)) (node (lf 8855504637150434525356) (lf 9372026958916594040896) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5973155849) (lf 3162487) (lf 1044936275599491086) (lf 5973155849)) (node (lf 1466539) (lf 1144037463741677664) (lf 1466539) (lf 1466539)) (node (lf 136904298930389) (lf 9372062976718496792620) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712114389) (lf 9150548947436481200212) (lf 16712114389) (lf 16712114389))) (node (node (lf 31338833174565) (lf 1008913530189774888) (lf 8560117995003019984918) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 8264961087021922041886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 7822239241346715402292) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775456441) (lf 882790749182656534) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1974447) (lf 1144021519816441908) (lf 8781532985775163473976) (lf 1974447)) (node (lf 100344237589254090412032012) (lf 8855220874082240544808) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 8855337975369133785142) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 101158827966472) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 82468740972552) (lf 1597573)) (node (lf 31339638579221) (lf 918841539252813888) (lf 1044942872669454404) (lf 31339638579221)) (node (lf 100948774286038799349235726) (lf 7379562412976084877352) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 108807751488355205353373736) (lf 8265105215404137693238) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3342673) (lf 90165322481676) (lf 12013723795)) (node (lf 35737953558569) (lf 123156241842254) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415315) (lf 8264961094718503436332) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203773452463) (lf 9371909869724328706120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14966579351) (lf 756694358199435294) (lf 8560027921910960783380) (lf 14966579351)) (node (lf 8523358271) (lf 8855193846986918133790) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 7379562416274619760686) (lf 1810635) (lf 1810635)) (node (lf 113039213253971786519461942) (lf 85222083428360) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1044936279962468516) (lf 1116987273641484332) (lf 828752496758816804) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 7896125284738862252062) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 8855337974269622157364) (lf 1892547) (lf 1892547)) (node (lf 8523800687) (lf 972868789379727398) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 972868784883023880) (lf 2483134469)) (node (lf 101716973625493) (lf 1080969471201927232) (lf 1062977062656868432) (lf 101716973625493)) (node (lf 12396716473473078755400) (lf 7822338313941447966760) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9150666052579047833768) (lf 9150485886046581620800) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5838659603) (lf 3375457) (lf 1071975465952673804) (lf 5838659603)) (node (lf 101717107974313) (lf 1008922871206674499) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798001593970114710) (lf 8265042159511796252716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577312605488510992464) (lf 9371900864724097204300) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 55528894341157) (lf 918821190502998046) (lf 7305793440084505690132) (lf 55528894341157)) (node (lf 17114325151) (lf 6715398556030482104350) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 8855355985369596788782) (lf 15101305045) (lf 15101305045)) (node (lf 140204310323383) (lf 91269867290636) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11068532865973856010252) (lf 1008913530592428078) (lf 1098968476817162276) (lf 11068532865973856010252)) (node (lf 99135164195684672269221896) (lf 8855401012569777553438) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 8265096207105371308084) (lf 7852564549) (lf 7852564549)) (node (lf 8120967233) (lf 1071964473856475204) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 1062957271447273480) (lf 4764852231)) (node (lf 65424633159703) (lf 963880282359513160) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 8265105207707556298792) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175177963) (lf 8265096213702441074752) (lf 16175177963) (lf 16175177963))) (node (node (lf 963870385950048390) (lf 3244397) (lf 972867685371379726) (lf 963870385950048390)) (node (lf 516139) (lf 1117010366271782998) (lf 516139) (lf 516139)) (node (lf 5973385289) (lf 8855392013067104190508) (lf 5973385289) (lf 5973385289)) (node (lf 13724918087124272316500) (lf 1008923970718318670) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88859811120685952352403462) (lf 783718705078321192) (lf 8781695095570539806740) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 7822230222052832739358) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 9150548926545760272430) (lf 8523603999) (lf 8523603999)) (node (lf 8121131113) (lf 738675560972320788) (lf 8121131113) (lf 8121131113))) (node (node (lf 11142328850567594852366) (lf 954862087988478004) (lf 1062940778772955174) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 8855211866882985787432) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 864791189248278582) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 939622408) (lf 3211529) (lf 3211529)))) (node (node (node (lf 111062084173963) (lf 3408201) (lf 1071986461069115400) (lf 111062084173963)) (node (lf 135801968418983) (lf 954875284275494988) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 9150368781461153497132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826572574799) (lf 7896125307828606435400) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1261056277933621256) (lf 3309943) (lf 130849266335758) (lf 1261056277933621256)) (node (lf 1548349) (lf 1144046257687216240) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570708) (lf 7822230230848925761582) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641074869) (lf 9371954912317672259668) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 57728185999399) (lf 1144021519011135528) (lf 8781532967083465801750) (lf 57728185999399)) (node (lf 98531217821735768226848834) (lf 7527136360068471586846) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843877) (lf 9150404814656219037748) (lf 843877) (lf 843877)) (node (lf 136905641107641) (lf 1071941933532561430) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1974445) (lf 954863182198366262) (lf 8781541992974418231352) (lf 1974445)) (node (lf 100344827939109294114897932) (lf 7379508369780556333096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 7822338321638029361206) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 127550328258568) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 747687700647411720) (lf 1597575)) (node (lf 64324987297813) (lf 954868685058244672) (lf 8707836088069808390212) (lf 64324987297813)) (node (lf 53331750412365) (lf 7896071247040891846696) (lf 53331750412365) (lf 53331750412365)) (node (lf 136904835915977) (lf 8855446061760190873654) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 696341) (lf 3539285) (lf 1044926379994693644) (lf 696341)) (node (lf 66524279136297) (lf 131952334995534) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415303) (lf 7379562415175108132908) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144046262788374702) (lf 9150666034429723279432) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1843393) (lf 783713201077731358) (lf 7969741118750436147220) (lf 1843393)) (node (lf 4228243487) (lf 6641602572536254922782) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 7896071250339426730030) (lf 1826971) (lf 1826971)) (node (lf 140204444672243) (lf 101165472088072) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11611234443) (lf 810743601377476654) (lf 8781478931584518651940) (lf 11611234443)) (node (lf 57729259986953) (lf 9371864810638310735902) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 7822338320538517733428) (lf 1925283) (lf 1925283)) (node (lf 140204243271870) (lf 882806692436803640) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 882806686598234120) (lf 4630814725)) (node (lf 6936804533563976614036) (lf 1116998268757762112) (lf 8781695132953935151192) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 9150503887250951602216) (lf 5704933395) (lf 5704933395)) (node (lf 109412288176133265261412394) (lf 7896125303430559924288) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5838659591) (lf 3514795) (lf 972858889278226446) (lf 5838659591)) (node (lf 136902151184565) (lf 1080980471888609364) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 918828887218683948) (lf 66526426882133) (lf 66526426882133)) (node (lf 16175177961) (lf 9371909871923351961676) (lf 16175177961) (lf 16175177961))) (node (node (lf 99517413499013) (lf 963859941058854942) (lf 891794095449096212) (lf 99517413499013)) (node (lf 12953559225) (lf 783713201815928862) (lf 12953559225) (lf 12953559225)) (node (lf 1810645) (lf 963865983540903982) (lf 1810645) (lf 1810645)) (node (lf 9150697582724241866934) (lf 130852286480396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15906218149) (lf 1144009973803499566) (lf 8781623046772594769956) (lf 15906218149)) (node (lf 128107668906181) (lf 9150593953745941037086) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 8265105214304626065460) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 1044943973456347206) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 1044943972181000200) (lf 11208417415)) (node (lf 93696104703966975552176150) (lf 1080973872671359048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 8855446054063609479208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177957) (lf 8265105220901695832128) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825393685) (lf 3285391) (lf 891803990382395406) (lf 3825393685)) (node (lf 11585104751533025017898) (lf 1080987066810892384) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8120901705) (lf 8855401020266358947884) (lf 8120901705) (lf 8120901705)) (node (lf 13724904574675183108148) (lf 1080987063388209230) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 127005875364007) (lf 864783491928686632) (lf 7969732112650693017622) (lf 127005875364007)) (node (lf 117111747322053) (lf 9150395795362336374814) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 9371954891426951331886) (lf 17114587351) (lf 17114587351)) (node (lf 8121032793) (lf 882790749048438804) (lf 8121032793) (lf 8121032793))) (node (node (lf 16040452263) (lf 1008905283517022260) (lf 8707908129171172032550) (lf 16040452263)) (node (lf 44535388921869) (lf 6715398561528040243240) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927751) (lf 8855301946572114755638) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 107756703023112) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9887797121270128132100) (lf 3440973) (lf 90162369511436) (lf 9887797121270128132100)) (node (lf 135802505322647) (lf 1008918479804039244) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 7527082324569524437036) (lf 1761367) (lf 1761367)) (node (lf 61030076637231) (lf 954873077803106376) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 156134677839884) (lf 3449251) (lf 6051207677487115059220) (lf 156134677839884)) (node (lf 4094074925) (lf 1144050653250650179) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 9150395804158429397038) (lf 778333) (lf 778333)) (node (lf 9150688575524852891828) (lf 8855446079352376918102) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 57727112224777) (lf 878307491996762156) (lf 1044917583902015510) (lf 57727112224777)) (node (lf 127007083520135) (lf 8265006123018195828766) (lf 127007083520135) (lf 127007083520135)) (node (lf 827427) (lf 864790089736650804) (lf 827427) (lf 827427)) (node (lf 1121531563521802424) (lf 828752501791981604) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1080969475363537064) (lf 1008906383028650038) (lf 1062950674377605176) (lf 1080969475363537064)) (node (lf 120960038027460) (lf 7896017203845363302440) (lf 120960038027460) (lf 120960038027460)) (node (lf 1908841) (lf 9150503894947532996662) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 738671705165299720) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597587) (lf 3457327) (lf 90165322481672) (lf 1597587)) (node (lf 93091568025198314593222676) (lf 963875884313002048) (lf 1044943972181082182) (lf 93091568025198314593222676)) (node (lf 62128917192783) (lf 9371810772940340330536) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905372803273) (lf 9372026953419035902006) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 98966046916740) (lf 3473751) (lf 1044936275599491084) (lf 98966046916740)) (node (lf 3825639465) (lf 136347495546947) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 7896071249239915102252) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129856946281) (lf 1008918473160114252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 417827) (lf 819741998096760862) (lf 7305739396888977145876) (lf 417827)) (node (lf 12953575599) (lf 774706002561171486) (lf 12953575599) (lf 12953575599)) (node (lf 999920077649821850) (lf 9371810776238875213870) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 140204444672215) (lf 118757658394632) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1417261) (lf 878307492130979886) (lf 8707745998485074772004) (lf 1417261)) (node (lf 57730333745221) (lf 1116979577060179998) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 9150503893848021368884) (lf 1876069) (lf 1876069)) (node (lf 8523817073) (lf 972878684984377400) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 107763146588293) (lf 3391803) (lf 1044936275599491080) (lf 107763146588293)) (node (lf 9002857884217955877012) (lf 1144021520621748288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1008898681950814248) (lf 16309215443) (lf 16309215443)) (node (lf 16040943819) (lf 9371864829330008408128) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532435) (lf 3342691) (lf 891795194289242126) (lf 118208171532435)) (node (lf 1116994424628740264) (lf 1144030864524427348) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510288983) (lf 954857684640317484) (lf 6510288983) (lf 6510288983)) (node (lf 16577896691) (lf 9150666036628746534988) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526037914533249156) (lf 1008913529518686238) (lf 1044916484390387732) (lf 8412526037914533249156)) (node (lf 581699) (lf 8855220868584682405918) (lf 581699) (lf 581699)) (node (lf 6510338127) (lf 1144009971320078382) (lf 6510338127) (lf 6510338127)) (node (lf 8121147509) (lf 91269867290638) (lf 8121147509) (lf 8121147509))) (node (node (lf 1433647) (lf 864790088998453300) (lf 7231952430489609371686) (lf 1433647)) (node (lf 1044953874296258756) (lf 9372062969021915398174) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676933) (lf 8855446060660679245876) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 130850138996816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899020807) (lf 3293509) (lf 127550328799240) (lf 4899020807)) (node (lf 135802102669491) (lf 1117002671837872200) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530437) (lf 9372026945722454507560) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057627309) (lf 8855446067257749012544) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5973155863) (lf 3178869) (lf 1071947978161569806) (lf 5973155863)) (node (lf 1548443) (lf 1117015860944044099) (lf 1548443) (lf 1548443)) (node (lf 123709622509769) (lf 9150593961442522431532) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641320629) (lf 1144046255204073550) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8486285992611741450374) (lf 92369916117032) (lf 8781397859094644441110) (lf 8486285992611741450374)) (node (lf 117111747289221) (lf 7527091324072197799966) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338137) (lf 7084369478396991160372) (lf 6510338137) (lf 6510338137)) (node (lf 136905775554793) (lf 1044920335634071572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1433773) (lf 1080962874132160564) (lf 882806687403638840) (lf 1433773)) (node (lf 44535388872717) (lf 783718699374067752) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 900819986267308086) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 130849265778696) (lf 3408153) (lf 3408153)))) (node (node (node (lf 43433863536647) (lf 3359055) (lf 828743699054886924) (lf 43433863536647)) (node (lf 9076653869361651925142) (lf 1117004870861127756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 8264952087519248678956) (lf 65426781003847) (lf 65426781003847)) (node (lf 110620845065368920025317422) (lf 1144024264971239496) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1279072875734794252) (lf 3359103) (lf 7305586274501646270484) (lf 1279072875734794252)) (node (lf 1581245) (lf 6641584558137745408030) (lf 1581245) (lf 1581245)) (node (lf 778323) (lf 7527091332868290822190) (lf 778323) (lf 778323)) (node (lf 69827109511223) (lf 9372026971011221946454) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 128104447402149) (lf 954857689941966892) (lf 6789149506826970382372) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 7527172388865490616350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 8855301945472603127860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007723) (lf 972867689868099620) (lf 1007723) (lf 1007723))) (node (node (lf 12282405043) (lf 1080963973643788342) (lf 8707836081472738623544) (lf 12282405043)) (node (lf 129757137707204) (lf 9371756729744811786280) (lf 129757137707204) (lf 129757137707204)) (node (lf 66528037642281) (lf 1080963973643878454) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 891794094777597960) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1138821) (lf 3162407) (lf 738672804676943880) (lf 1138821)) (node (lf 8929043885775664726162) (lf 918839882200645667) (lf 8560181070686570725444) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 7896026211044618059816) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807456308923179341512744) (lf 8855392018564662329398) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1204243) (lf 3211601) (lf 972859988789870604) (lf 1204243)) (node (lf 35737953558581) (lf 116561319460942) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 7379517379178834346028) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192058031) (lf 9371900862525073948744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1288081174635470862) (lf 3539327) (lf 6789140490831622602772) (lf 1288081174635470862)) (node (lf 4362592311) (lf 7822176178857304195102) (lf 4362592311) (lf 4362592311)) (node (lf 12765696389844770111562) (lf 8855256906177794457646) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69826975031351) (lf 9372063014101892137072) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15637749925) (lf 1008913530458210348) (lf 8781397866791225835556) (lf 15637749925)) (node (lf 57729259987013) (lf 9371846796239801221150) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 7822320306140008218676) (lf 1876131) (lf 1876131)) (node (lf 15839494332) (lf 891803996086911014) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 828753594659684360) (lf 2483101701)) (node (lf 103916265447589) (lf 1008911876090257472) (lf 8781623065464292442182) (lf 103916265447589)) (node (lf 12396644407632502292552) (lf 9150485872852442087464) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9150666052579048063144) (lf 7896107289032050409536) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1237015) (lf 3440987) (lf 127550328799244) (lf 1237015)) (node (lf 8120705081) (lf 963886879429279828) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002144061571222) (lf 900814488709169196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7584194665) (lf 8265096220299510841420) (lf 7584194665) (lf 7584194665))) (node (node (lf 1351717) (lf 900806791725080606) (lf 8781478922788425629716) (lf 1351717)) (node (lf 17114325175) (lf 9150359766565317345310) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 918829986730311726) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421719) (lf 10401988620) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11068532857727317475340) (lf 963865983540813870) (lf 1044925280483409956) (lf 11068532857727317475340)) (node (lf 57729796874249) (lf 9150539910550412492830) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 1116991671688085556) (lf 7852630117) (lf 7852630117)) (node (lf 8523620417) (lf 891820486613844036) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 107757508788232) (lf 4764803079)) (node (lf 65424767508519) (lf 954873077803057219) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 8265096200508301541416) (lf 64327135158341) (lf 64327135158341)) (node (lf 13429734148749317144652) (lf 1116998268757852224) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 819742003734659206) (lf 3309929) (lf 882795691481792526) (lf 819742003734659206)) (node (lf 499755) (lf 1008923977362178134) (lf 499755) (lf 499755)) (node (lf 66526963769429) (lf 1144008871808450604) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 1080980466318344270) (lf 2007157) (lf 2007157))) (node (node (lf 88858040197222780681601030) (lf 1144003926154002462) (lf 8781623037976501747732) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 7379508364282998194206) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 9371900848231422787630) (lf 6376054815) (lf 6376054815)) (node (lf 8121147449) (lf 127553751547918) (lf 8121147449) (lf 8121147449))) (node (node (lf 61027123585039) (lf 918833285130903604) (lf 8781478932684030279718) (lf 61027123585039)) (node (lf 7181295691) (lf 7527046293573482151976) (lf 7181295691) (lf 7181295691)) (node (lf 9003074085041038983332) (lf 9372062981116543303732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 1108013062084804712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3293511) (lf 1071975465952673800) (lf 1138699)) (node (lf 135802102669479) (lf 112163272900684) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 7895990184446622285868) (lf 134704738771093) (lf 134704738771093)) (node (lf 1957999) (lf 9372062987713613070400) (lf 1957999) (lf 1957999))) (node (node (lf 1261056275651919880) (lf 3211639) (lf 1071964470836232206) (lf 1261056275651919880)) (node (lf 1466523) (lf 1117024659922944112) (lf 1466523) (lf 1466523)) (node (lf 136903762026697) (lf 7084360467899201519662) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712114357) (lf 9371909876321398472788) (lf 16712114357) (lf 16712114357))) (node (node (lf 22542605918217) (lf 1080956280485314600) (lf 9076626829067826954262) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 8855256897381701435422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321433) (lf 7896026217641687826484) (lf 15101321433) (lf 15101321433)) (node (lf 136905775325369) (lf 85222218137622) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1417385) (lf 864791194952532022) (lf 9076680890955053170744) (lf 1417385)) (node (lf 100344827885064449117683724) (lf 9150368779262130241576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577847527) (lf 9150485880549023481910) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 108856348885000) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 972859988789870600) (lf 1138823)) (node (lf 64324987412517) (lf 105564055650368) (lf 1062957271447371844) (lf 64324987412517)) (node (lf 100949364644900102929465358) (lf 7527136365566029725736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803303) (lf 8855401025763917086774) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161207443) (lf 3375445) (lf 1062939679260966924) (lf 14161207443)) (node (lf 4362543159) (lf 123151745400899) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748119) (lf 8855256905078282829868) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144046262788374758) (lf 8855446071655795523656) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 999903581552459926) (lf 774708756708950046) (lf 8707601874500905631764) (lf 999903581552459926)) (node (lf 4228309039) (lf 9150341752166807830558) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 7527136368864564609070) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 85222217662472) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3154485291) (lf 1144008874291871788) (lf 7969822192339821985828) (lf 3154485291)) (node (lf 44535120453641) (lf 8265060166213724373022) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 9150485879449511854132) (lf 1892515) (lf 1892515)) (node (lf 115457101795695841518534718) (lf 1044926383417786406) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 1044926379994693640) (lf 4630618117)) (node (lf 134702591025317) (lf 1080971125838446656) (lf 1071984262045827152) (lf 134702591025317)) (node (lf 1728595) (lf 7896125290236420390952) (lf 1728595) (lf 1728595)) (node (lf 9150666052578913616040) (lf 9371846814931498893376) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2080563207) (lf 3408225) (lf 675621309442588686) (lf 2080563207)) (node (lf 136901614297269) (lf 1008922877850550356) (lf 136901614297269) (lf 136901614297269)) (node (lf 1777753) (lf 8855337969871575646252) (lf 1777753) (lf 1777753)) (node (lf 132507192107241) (lf 8265105227498765598796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274378863047984037892) (lf 86866653634590) (lf 882786896194338836) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 7084333437505344225310) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 9150503890549486485550) (lf 15101305037) (lf 15101305037)) (node (lf 140204310192311) (lf 101165472088076) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15906218155) (lf 1080959575597277230) (lf 1107975676206120996) (lf 15906218155)) (node (lf 119310502125765) (lf 9150548917749667250206) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564517) (lf 8855392017465150701620) (lf 7852564517) (lf 7852564517)) (node (lf 7584096321) (lf 108862053679174) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 1071964470836232200) (lf 2617434119)) (node (lf 93694038668630720082395158) (lf 963880277192015939) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 8855401018067335692328) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057873101) (lf 8855392024062220468288) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963870386419851398) (lf 3342701) (lf 1044925280483049486) (lf 963870386419851398)) (node (lf 1007679) (lf 1117010363385823299) (lf 1007679) (lf 1007679)) (node (lf 8120901717) (lf 9150539918246993887276) (lf 8120901717) (lf 8120901717)) (node (lf 13724918087124272316468) (lf 1080981565829988430) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 100617059377319) (lf 878297596123529256) (lf 6789140491931134230550) (lf 100617059377319)) (node (lf 46734143692805) (lf 7896017198347805163550) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101321431) (lf 9371909855430677545006) (lf 15101321431) (lf 15101321431)) (node (lf 8121131065) (lf 747682760227078164) (lf 8121131065) (lf 8121131065))) (node (node (lf 11745452199) (lf 954862082686738484) (lf 1071947978161913894) (lf 11745452199)) (node (lf 1053954476615417994) (lf 9150359772062875484200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274567) (lf 7822284278442500816950) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 81365202731016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 3020005387) (lf 3457353) (lf 1099008059235991560) (lf 3020005387)) (node (lf 135801968418967) (lf 963882476215304259) (lf 135801968418967) (lf 135801968418967)) (node (lf 8117540287063797563540) (lf 9371729710346070769708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826572574767) (lf 8855355999663247949896) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302683) (lf 3342711) (lf 1044953867785797646) (lf 1302683)) (node (lf 4362575925) (lf 1144046255204073539) (lf 4362575925) (lf 4362575925)) (node (lf 1117012018962530504) (lf 7896017207143898185774) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 16443547861) (lf 9150666041026793046100) (lf 16443547861) (lf 16443547861))) (node (node (lf 57727112241161) (lf 783720904101576748) (lf 891795194960723990) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 864777995108745246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876645) (lf 9371765743541136310324) (lf 876645) (lf 876645)) (node (lf 136904835801273) (lf 1098963531296833558) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1581225) (lf 963870386754863158) (lf 9076689898154307928120) (lf 1581225)) (node (lf 130305886871749) (lf 7527082322370501181480) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 7896125297933001785398) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 129749619949576) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 828752495148040200) (lf 1204363)) (node (lf 93089501971846011145191444) (lf 954868679756505152) (lf 8781623064364780814404) (lf 93089501971846011145191444)) (node (lf 62127843434573) (lf 8265006128515753967656) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905372803301) (lf 9150593966940080570422) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5704687637) (lf 3359063) (lf 1071947978161569804) (lf 5704687637)) (node (lf 8120639543) (lf 131948912164931) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 7527136367765052981292) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144046262788341934) (lf 9372026963314640552008) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 15033958558) (lf 810737553727979550) (lf 8560036929110215540756) (lf 15033958558)) (node (lf 8523341871) (lf 6715389548831227346974) (lf 8523341871) (lf 8523341871)) (node (lf 1728715) (lf 8265006131814288850990) (lf 1728715) (lf 1728715)) (node (lf 136905775538391) (lf 107762541953032) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15772000427) (lf 810743594935025710) (lf 9002839860469435924516) (lf 15772000427)) (node (lf 48933703852101) (lf 963857187447881758) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 7896125296833490157620) (lf 1990851) (lf 1990851)) (node (lf 140204243140798) (lf 891813891691561016) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 11074183301) (lf 3473719) (lf 891813885987192840) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 1116999922857476160) (lf 8781713147352444665944) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 9371864816135868874792) (lf 14430150867) (lf 14430150867)) (node (lf 16040960235) (lf 8265060184905422045248) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838921751) (lf 3195235) (lf 1044916484389896206) (lf 5838921751)) (node (lf 136901614280873) (lf 1117009266760155220) (lf 136901614280873) (lf 136901614280873)) (node (lf 5973401685) (lf 8265060173910305767468) (lf 5973401685) (lf 5973401685)) (node (lf 132507124990184) (lf 8855446073854818779212) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 125906229502117) (lf 963857187447791646) (lf 8560181044298291658772) (lf 125906229502117)) (node (lf 1581245) (lf 7822203200455068467230) (lf 1581245) (lf 1581245)) (node (lf 1810637) (lf 1008901980485697582) (lf 1810637) (lf 1810637)) (node (lf 9372063017957162926262) (lf 135250333057036) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15906349229) (lf 819754099167117364) (lf 8707908128071660404772) (lf 15906349229)) (node (lf 1044953874296258756) (lf 9371954882630858309662) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241477) (lf 8855401024664405458996) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 1071965573368102982) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 1071965570347876360) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 1080973869248479299) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974708232082422267924) (lf 9150593959243499175976) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057823949) (lf 8855401031261475225664) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972877333) (lf 3309935) (lf 91264834125838) (lf 5972877333)) (node (lf 1564861) (lf 1080987063388209219) (lf 1564861) (lf 1564861)) (node (lf 123709622509781) (lf 9150548925446248644652) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724918087123332661300) (lf 1117015860944044110) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 127005875298439) (lf 878307491728326696) (lf 8781388851895389683734) (lf 127005875298439)) (node (lf 125907840344261) (lf 9371756724247253647390) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 9150666020136072118318) (lf 14967038111) (lf 14967038111)) (node (lf 8121032761) (lf 891797948303196180) (lf 8121032761) (lf 8121032761))) (node (node (lf 16040583343) (lf 1008905279020490804) (lf 8781695105466144456742) (lf 16040583343)) (node (lf 59928551710789) (lf 7084333443002902364200) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 9150449851752004452406) (lf 7449927719) (lf 7449927719)) (node (lf 3326221) (lf 5368807432) (lf 3326221) (lf 3326221)))) (node (node (node (lf 25840603750411) (lf 3457357) (lf 91262015356940) (lf 25840603750411)) (node (lf 135801968320663) (lf 1080976068271767619) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 810742496161595436) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826438094895) (lf 963880277192065096) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 156136825323532) (lf 3187075) (lf 6124994653782087483412) (lf 156136825323532)) (node (lf 499765) (lf 1144050657881211000) (lf 499765) (lf 499765)) (node (lf 761939) (lf 9371756733043346669614) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 9150593984532266614870) (lf 2023543) (lf 2023543))) (node (node (lf 57728185999369) (lf 900827139401121836) (lf 1071939182068891670) (lf 57728185999369)) (node (lf 1035945575462789314) (lf 8855301933377975222302) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942183) (lf 7822284277342989189172) (lf 942183) (lf 942183)) (node (lf 1121531562716496056) (lf 891802896575283236) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1466419) (lf 1008906378532118582) (lf 1071957873766563896) (lf 1466419)) (node (lf 129756131049668) (lf 8264952085320225423400) (lf 129756131049668) (lf 129756131049668)) (node (lf 66528037642343) (lf 9371864823832450269238) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 747678904554258440) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 972867685371379720) (lf 7158066364012550996100)) (node (lf 101716973740181) (lf 963875879145463872) (lf 1062958370958999622) (lf 101716973740181)) (node (lf 53331750395977) (lf 7822320299542938452008) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905372803241) (lf 9372062982216054931510) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 116558232961156) (lf 3490135) (lf 1062950674377408524) (lf 116558232961156)) (node (lf 66524279119913) (lf 136352529055822) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976533143) (lf 8265006130714777223212) (lf 122609976533143) (lf 122609976533143)) (node (lf 7584211053) (lf 1080976068271784012) (lf 7584211053) (lf 7584211053))) (node (node (lf 1351843) (lf 864780749256523806) (lf 828743700665794580) (lf 1351843)) (node (lf 12953575583) (lf 7822194193255813709854) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 900815588220796974) (lf 1810525) (lf 1810525)) (node (lf 140204444672183) (lf 127553751547912) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 24741897609229) (lf 900815587818102830) (lf 8781532974780047196196) (lf 24741897609229)) (node (lf 48933166948361) (lf 1144001175227056158) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 9371864822732938641460) (lf 7315726437) (lf 7315726437)) (node (lf 8523817057) (lf 1044936279022436408) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1105927) (lf 3440955) (lf 1062950674377408520) (lf 1105927)) (node (lf 9002857885867424645268) (lf 918844280247222339) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 1080956277062484008) (lf 16309182611) (lf 16309182611)) (node (lf 16040943787) (lf 954868679756595264) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985488007) (lf 3178857) (lf 972859988789870606) (lf 100615985488007)) (node (lf 1116998273120780456) (lf 1144030862041055299) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526426882121) (lf 963864884029276204) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443662547) (lf 9372026965513663807564) (lf 16443662547) (lf 16443662547))) (node (node (lf 8412526040113556504708) (lf 1080953531370700830) (lf 1062930883168305172) (lf 8412526040113556504708)) (node (lf 614467) (lf 9150368773764572102686) (lf 614467) (lf 614467)) (node (lf 8523620447) (lf 7896161322331974303790) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393833) (lf 101165472088078) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 25841409253391) (lf 878307492533633076) (lf 828753596270444582) (lf 25841409253391)) (node (lf 127557845983430) (lf 6420241649148895789096) (lf 127557845983430) (lf 127557845983430)) (node (lf 15906676901) (lf 9150593965840568942644) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 135250333057104) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751537157) (lf 3342661) (lf 129749620490248) (lf 2751537157)) (node (lf 105015777091751) (lf 1144024264971190339) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771155) (lf 9372062974519473537064) (lf 134704738771155) (lf 134704738771155)) (node (lf 15906676941) (lf 9150593972437638709312) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825377289) (lf 3195253) (lf 882806686598234126) (lf 3825377289)) (node (lf 1564851) (lf 1117015865977405536) (lf 1564851) (lf 1564851)) (node (lf 136904298930391) (lf 9371954890327439704108) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443662549) (lf 1144050653250650190) (lf 16443662549) (lf 16443662549))) (node (node (lf 8486322021408760414342) (lf 963862690173468712) (lf 7305739397988488773654) (lf 8486322021408760414342)) (node (lf 8412670172896167502018) (lf 819741998834958366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338129) (lf 7379517383576880857140) (lf 6510338129) (lf 6510338129)) (node (lf 136905775554777) (lf 1071941933398343700) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1433769) (lf 1116991671687995444) (lf 7969876246530466807864) (lf 1433769)) (node (lf 59928820162573) (lf 7822203205952626606120) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 7822320307239519846454) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 81365202747400) (lf 3424537) (lf 3424537)))) (node (node (node (lf 43433863667727) (lf 3408207) (lf 882786895388639244) (lf 43433863667727)) (node (lf 9076626847213796245654) (lf 1144026466477916236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 8855247897879028072492) (lf 65426780905495) (lf 65426780905495)) (node (lf 110621361574202983892762670) (lf 7896161336625625464904) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302559) (lf 3383707) (lf 675621313334919188) (lf 1302559)) (node (lf 12685058221) (lf 6715371534432717832222) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 819750794927980590) (lf 778315) (lf 778315)) (node (lf 66528440148023) (lf 9372062999808240975958) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416524455) (lf 954857684640227372) (lf 747687703466000420) (lf 12416524455)) (node (lf 1035945575395639430) (lf 900806792127774750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892581) (lf 9150449850652492824628) (lf 1892581) (lf 1892581)) (node (lf 16443613373) (lf 1044925283906158628) (lf 16443613373) (lf 16443613373))) (node (node (lf 12148170899) (lf 1116992771199623222) (lf 8781623057767711047736) (lf 12148170899)) (node (lf 44535523139599) (lf 7084369471799921393704) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129453998121) (lf 1116992771199713334) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 81369229328392) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1204357) (lf 3211559) (lf 747680004065902600) (lf 1204357)) (node (lf 1482805) (lf 918839888039215168) (lf 8781541999571487998020) (lf 1482805)) (node (lf 61028197523471) (lf 8264961092519480180776) (lf 61028197523471) (lf 61028197523471)) (node (lf 108807751456828358694338600) (lf 9150539923744552026166) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1543675923) (lf 3244369) (lf 747687700647411724) (lf 1543675923)) (node (lf 3825655861) (lf 117653516173347) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 7822239236948668891180) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203907735727) (lf 8855401035659521736776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10551960982613777367054) (lf 3178881) (lf 738671708118220820) (lf 10551960982613777367054)) (node (lf 4362592303) (lf 7895963155152276619294) (lf 4362592303) (lf 4362592303)) (node (lf 1827037) (lf 9150404811357684154414) (lf 1827037) (lf 1827037)) (node (lf 113039213253971786519593046) (lf 10401972232) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 128105521160357) (lf 1080958479508570156) (lf 7231952429390097743908) (lf 128105521160357)) (node (lf 40136939708425) (lf 918821190637289502) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 7896107282434980642868) (lf 1925351) (lf 1925351)) (node (lf 134156258083004) (lf 891803993939427366) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 882796790993436680) (lf 4630585349)) (node (lf 103916265447573) (lf 1008913531800387648) (lf 1044953867785797712) (lf 103916265447573)) (node (lf 12396716465226540220488) (lf 9371846801737359360040) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8855486620552901755048) (lf 8265042170506912530496) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2080563219) (lf 3539291) (lf 130849266335756) (lf 2080563219)) (node (lf 8120639529) (lf 963886874261880899) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 7822320301741961707564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7584194641) (lf 8855392030659290234956) (lf 7584194641) (lf 7584194641))) (node (node (lf 29140078370853) (lf 900827138461597726) (lf 9002839851673342902292) (lf 29140078370853)) (node (lf 12819226783) (lf 9371720695450234617886) (lf 12819226783) (lf 12819226783)) (node (lf 761941) (lf 7822338317239982850094) (lf 761941) (lf 761941)) (node (lf 140204310421687) (lf 85222083428364) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11068532865973856059404) (lf 1008901984982138926) (lf 1062939679261327396) (lf 11068532865973856059404)) (node (lf 57730333745161) (lf 9371900839435329765406) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 1144013269854961716) (lf 7315693637) (lf 7315693637)) (node (lf 8121098337) (lf 107762542051396) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 972885277557686280) (lf 1543626759)) (node (lf 30239992635415) (lf 954873085252239432) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 8855392010868080934952) (lf 64327403610181) (lf 64327403610181)) (node (lf 13429734148749316948012) (lf 1144019866924728384) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 963857191810515078) (lf 3342697) (lf 891802890870751246) (lf 963857191810515078)) (node (lf 1007677) (lf 1080981569252753494) (lf 1007677) (lf 1007677)) (node (lf 6510288981) (lf 7896161321232462676012) (lf 6510288981) (lf 6510288981)) (node (lf 66528305913909) (lf 1117009263874179150) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88859811084653856798556166) (lf 1144001175226966046) (lf 9076770943156391444500) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 7527082316872943042590) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 8265105211006091182126) (lf 8523604047) (lf 8523604047)) (node (lf 66528440295513) (lf 130852286480398) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11142112669538808283150) (lf 98966985883700) (lf 7969876236634862157862) (lf 11142112669538808283150)) (node (lf 5302214667) (lf 7895981175048344272936) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 7379562420672666271798) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 1099009161364930670) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006739467) (lf 3342663) (lf 1062977062656868360) (lf 1006739467)) (node (lf 135802102669463) (lf 954875282128011340) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 8264925065921484406828) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856929871) (lf 918844280381472840) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1261056277933637652) (lf 3252619) (lf 972886377069330446) (lf 1261056277933637652)) (node (lf 1400987) (lf 1117024657037197379) (lf 1400987) (lf 1400987)) (node (lf 136904298930377) (lf 7527082325669036064814) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641205973) (lf 8855446078252865290324) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 57727112241189) (lf 1116985077504344104) (lf 7969876227838769135638) (lf 57727112241189)) (node (lf 1630279) (lf 9150404802561591132190) (lf 1630279) (lf 1630279)) (node (lf 15101305049) (lf 8264961099116549947444) (lf 15101305049) (lf 15101305049)) (node (lf 136905641238745) (lf 972862741730230294) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1581229) (lf 864791188510081078) (lf 891813886658396216) (lf 1581229)) (node (lf 100344827939109294114947084) (lf 9371729708147047514152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 9371846809433940754486) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 5368823816) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1044917583901540360) (lf 1204359)) (node (lf 31339638464533) (lf 105558351306816) (lf 1071964470836330564) (lf 31339638464533)) (node (lf 100949364644899552838074382) (lf 864783492666884136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789404873) (lf 9150548930943806783542) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1220629) (lf 3391829) (lf 1071946878649925644) (lf 1220629)) (node (lf 66524816023607) (lf 123158389325902) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610110881991) (lf 9150404810258172526636) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372026984762366017710) (lf 9150593976835685220424) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1581215) (lf 774706001822973982) (lf 8781388850795878055956) (lf 1581215)) (node (lf 4228309023) (lf 9371702681051725103134) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 864786791201767470) (lf 1827027) (lf 1827027)) (node (lf 113039213253971785714155574) (lf 90170355646472) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 3154468875) (lf 1144008871808360492) (lf 8560118002699601379364) (lf 3154468875)) (node (lf 57730333745223) (lf 8855355976573503766558) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 9371846808334429126708) (lf 1990891) (lf 1990891)) (node (lf 140204310388927) (lf 1071947981182058534) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 1062940778772611080) (lf 2483200005)) (node (lf 134702591025301) (lf 1116998268757737507) (lf 1099009158747635792) (lf 134702591025301)) (node (lf 5839167571) (lf 8265060171711282511912) (lf 5839167571) (lf 5839167571)) (node (lf 1925227) (lf 918839882334961728) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 3440993) (lf 738671705165299726) (lf 3691241495)) (node (lf 136902151184567) (lf 1080980469741125716) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348821) (lf 9150485875051465343020) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175194349) (lf 8855401037858544992332) (lf 16175194349) (lf 16175194349))) (node (node (lf 88255274414891845003001860) (lf 954852741804097566) (lf 8560172037099036901396) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 7379481342685233922078) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843421) (lf 9371864819434403758126) (lf 1843421) (lf 1843421)) (node (lf 9372063017957968363702) (lf 10402529292) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 130303739125925) (lf 1116988376039227438) (lf 8560262117887677497380) (lf 130303739125925)) (node (lf 128106595147973) (lf 9371909846634584522782) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 9150539922645040398388) (lf 6778560549) (lf 6778560549)) (node (lf 1729451534196801632) (lf 108859906195526) (lf 1729451534196801632) (lf 1729451534196801632)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 108857020432392) (lf 4764917767)) (node (lf 93696104730989123407855654) (lf 963880284506996808) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 9150548923247225389096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906726093) (lf 9150539929242110165056) (lf 15906726093) (lf 15906726093))) (node (node (lf 7896026205551422750854) (lf 3162479) (lf 1062939679260966926) (lf 7896026205551422750854)) (node (lf 417835) (lf 1144031964036055126) (lf 417835) (lf 417835)) (node (lf 6510288969) (lf 9371900847131911159852) (lf 6510288969) (lf 6510288969)) (node (lf 13724918087124272185396) (lf 1117010363385823310) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 127005875314855) (lf 810740302842593320) (lf 7305649325995941199894) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 8264952079822667284510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 8855446057362144362542) (lf 17114603743) (lf 17114603743)) (node (lf 66528306077785) (lf 828747553519894548) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 16040452267) (lf 963869287243235380) (lf 8560262118987189125158) (lf 16040452267)) (node (lf 1679437) (lf 9371720700947792756776) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 7896071254737473241142) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 91262015340552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5167489029) (lf 3375437) (lf 1099009158747635720) (lf 5167489029)) (node (lf 105015642742935) (lf 1008918477656555596) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 7084360466799689891884) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856700463) (lf 9150503904843137646664) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 3375481) (lf 1071975465952673806) (lf 1269907)) (node (lf 4362575917) (lf 1144046259834699888) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454570696) (lf 8264952088618760306734) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16443547829) (lf 9372026969911710318676) (lf 16443547829) (lf 16443547829))) (node (node (lf 31338833158153) (lf 864785697394393132) (lf 8781541974282720559126) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 7822284265248361283614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942181) (lf 7379562419573154644020) (lf 942181) (lf 942181)) (node (lf 1121531563521933528) (lf 1107970730551590934) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1974441) (lf 963870381587324982) (lf 972878680488017976) (lf 1974441)) (node (lf 130306960629957) (lf 810740297138339880) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 8265060179407863906358) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 130849265795080) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3506477) (lf 882795691481792520) (lf 1597579)) (node (lf 93091568025198314593337380) (lf 954870336271843392) (lf 9002983993249698086980) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 8855301938875533361192) (lf 53331750412361) (lf 53331750412361)) (node (lf 136904835899593) (lf 9371954895824997842998) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5704687637) (lf 3408215) (lf 882806686598234124) (lf 5704687637)) (node (lf 35737953542185) (lf 131954482479182) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 864785691690139692) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144045712696983726) (lf 9372062992111659581512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 303139) (lf 810734798842003486) (lf 8781397857995132813332) (lf 303139)) (node (lf 8523341855) (lf 7084324430306089467934) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 8855301942174068244526) (lf 1728667) (lf 1728667)) (node (lf 136905775538359) (lf 108862053597192) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15772016811) (lf 864786796906020910) (lf 882795692287361060) (lf 15772016811)) (node (lf 57729796874309) (lf 1008893184392675358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 8265060178308352278580) (lf 1990819) (lf 1990819)) (node (lf 140203706269886) (lf 891813889544077368) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 101160438923272) (lf 13221666949)) (node (lf 9002857885867424759956) (lf 1144019869408149568) (lf 9003083083436616695896) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 954855485617061928) (lf 16309199059) (lf 16309199059)) (node (lf 15906726091) (lf 8855355995265201438784) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447049751) (lf 3228003) (lf 1071938082556772366) (lf 47832447049751)) (node (lf 864792845495992488) (lf 1117009263874179139) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287348809) (lf 8855355984270085161004) (lf 53332287348809) (lf 53332287348809)) (node (lf 1990771) (lf 9150593979034708475980) (lf 1990771) (lf 1990771))) (node (node (lf 8412526040113757855906) (lf 1008895937332641822) (lf 8707754996888236507156) (lf 8412526040113757855906)) (node (lf 1581241) (lf 7895990176750040891422) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 1080959575597367342) (lf 1826911) (lf 1826911)) (node (lf 9372058511608756486326) (lf 85222083428366) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 130304812884133) (lf 819754092724666420) (lf 8781695104366632828964) (lf 130304812884133)) (node (lf 118760746303684) (lf 9150666011339979096094) (lf 118760746303684) (lf 118760746303684)) (node (lf 15638241445) (lf 9150548929844295155764) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 127553751547984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 1098987168514752520) (lf 13356032135)) (node (lf 101717107957927) (lf 1080973874818842696) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 9371954888128416448552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177933) (lf 9150548936441364922432) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825393673) (lf 3457393) (lf 1044926379994693646) (lf 3825393673)) (node (lf 1548467) (lf 1080987068958376032) (lf 1548467) (lf 1548467)) (node (lf 119311441764553) (lf 9371909854331165917228) (lf 119311441764553) (lf 119311441764553)) (node (lf 16712114419) (lf 1144037459110920270) (lf 16712114419) (lf 16712114419))) (node (node (lf 6715398561535624495238) (lf 900827139132686376) (lf 6789149499130388987926) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 7084369466302363254814) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 9372026949020989390894) (lf 17114587295) (lf 17114587295)) (node (lf 8120901689) (lf 85222083919892) (lf 8120901689) (lf 8120901689))) (node (node (lf 131403384971431) (lf 1008913530995081268) (lf 8781713119864653971494) (lf 131403384971431)) (node (lf 42336231399437) (lf 7379481348182792060968) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798663) (lf 9371810780636921724982) (lf 7986798663) (lf 7986798663)) (node (lf 3244303) (lf 127550328242184) (lf 3244303) (lf 3244303)))) (node (node (node (lf 43433863536651) (lf 3490125) (lf 118753161494540) (lf 43433863536651)) (node (lf 7010591510958326464662) (lf 1080976073842098252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 7822230229749414133804) (lf 48934106488855) (lf 48934106488855)) (node (lf 110621361578709332567834702) (lf 1080973869248528456) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 156136825651220) (lf 3219847) (lf 6789077440436839301140) (lf 156136825651220)) (node (lf 499757) (lf 6346436652957855711262) (lf 499757) (lf 499757)) (node (lf 761931) (lf 7084369475098456277038) (lf 761931) (lf 761931)) (node (lf 66528440377431) (lf 9371954913417183887446) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10920940896786378440712) (lf 918828892922937388) (lf 8707836062781040951318) (lf 10920940896786378440712)) (node (lf 963880284776317062) (lf 9150449838557864919070) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843843) (lf 7896071253637961613364) (lf 843843) (lf 843843)) (node (lf 1121530463204868280) (lf 891802894427799588) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3691421747) (lf 1008913531129298998) (lf 1107986671322398776) (lf 3691421747)) (node (lf 129757137707210) (lf 8855247895680004816936) (lf 129757137707210) (lf 129757137707210)) (node (lf 66528037642341) (lf 963870381587415094) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 828743699054886920) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1089541) (lf 3309875) (lf 1044925280483049480) (lf 1089541)) (node (lf 134702591025331) (lf 963877535526600768) (lf 1071965570347958342) (lf 134702591025331)) (node (lf 62127843418185) (lf 7896107275837910876200) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506789159081) (lf 7527172407557188288576) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 116560313360530) (lf 3539287) (lf 1107986671322202124) (lf 116560313360530)) (node (lf 8120639541) (lf 139648916504654) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 8855301941074556616748) (lf 135804116066455) (lf 135804116066455)) (node (lf 7584211049) (lf 1117004865827618892) (lf 7584211049) (lf 7584211049))) (node (node (lf 1368227) (lf 864777994370547742) (lf 7969822183543728963604) (lf 1368227)) (node (lf 17114341567) (lf 7895981169550786134046) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 8855337970971087274030) (lf 6510321749) (lf 6510321749)) (node (lf 136905775440087) (lf 130852286480392) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 59926403915789) (lf 918829992434565166) (lf 891802891542118436) (lf 59926403915789)) (node (lf 57729259970569) (lf 7896161313535881281566) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 963869282075787316) (lf 7852597349) (lf 7852597349)) (node (lf 8523817025) (lf 1071957876786708536) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 1071957873766367240) (lf 1006706695)) (node (lf 1499191) (lf 918844288233209928) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 1116985074618318888) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1071986469458493610) (lf 963875879145553984) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118208171532423) (lf 3211625) (lf 1071939182068416526) (lf 118208171532423)) (node (lf 1116998273120764072) (lf 1144030866671910996) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 5973401673) (lf 1008900880974069804) (lf 5973401673) (lf 5973401673)) (node (lf 16577880275) (lf 9372062994310682837068) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368103) (lf 1080950779504255006) (lf 1071938082557263892) (lf 1368103)) (node (lf 680003) (lf 9371729702649489375262) (lf 680003) (lf 680003)) (node (lf 6510338079) (lf 8265096203806836424750) (lf 6510338079) (lf 6510338079)) (node (lf 66528440393817) (lf 107762541953038) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 61026049810471) (lf 900818892459933748) (lf 7969822193439333613606) (lf 61026049810471)) (node (lf 127557845983428) (lf 6641602578033813061672) (lf 127557845983428) (lf 127557845983428)) (node (lf 16443547845) (lf 9371954894725486215220) (lf 16443547845) (lf 16443547845)) (node (lf 3449251) (lf 1044953871208480856) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899020805) (lf 3162439) (lf 130849266335752) (lf 4899020805)) (node (lf 105015777091735) (lf 1144024269602144328) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 6715398563727063498796) (lf 134704470319301) (lf 134704470319301)) (node (lf 15906676909) (lf 9371954901322555981888) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972860937) (lf 3277173) (lf 101160438923278) (lf 5972860937)) (node (lf 1564843) (lf 1144037461594194016) (lf 1564843) (lf 1564843)) (node (lf 136903762043081) (lf 9150666019036560490540) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443662517) (lf 8265105231896812109908) (lf 16443662517) (lf 16443662517))) (node (node (lf 8486322024707295297670) (lf 1008898686447255592) (lf 828744800177422358) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 7822239229252087496734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321745) (lf 7527091336166825705524) (lf 6510321745) (lf 6510321745)) (node (lf 136905775554745) (lf 738675561106538518) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 16174669993) (lf 1144013272338382900) (lf 8560172056890246201400) (lf 16174669993)) (node (lf 59928551661581) (lf 7895990182247599030312) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 7896107283534492270646) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 90162369511432) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9961593097067773902854) (lf 3457359) (lf 81369229328396) (lf 9961593097067773902854)) (node (lf 9076653869361651826838) (lf 1144026463994478659) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 9150395803058917769260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203907735787) (lf 8265096218100487585864) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1288063580368977934) (lf 3408255) (lf 7969669061156398088212) (lf 1288063580368977934)) (node (lf 1548469) (lf 7084306415907579953182) (lf 1548469) (lf 1548469)) (node (lf 1007711) (lf 7822239238048180518958) (lf 1007711) (lf 1007711)) (node (lf 69826975260759) (lf 9150666047623862812768) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15637749927) (lf 963864884029186092) (lf 7969741127546529169444) (lf 15637749927)) (node (lf 1646665) (lf 7896107270340352737310) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 9371810779537410097204) (lf 1925349) (lf 1925349)) (node (lf 16376496348) (lf 1071946881670430756) (lf 16376496348) (lf 16376496348))) (node (node (lf 16308936883) (lf 900825489529700416) (lf 8707908139066776682552) (lf 16308936883)) (node (lf 61028331806791) (lf 7379517376979811090472) (lf 61028331806791) (lf 61028331806791)) (node (lf 66527500509225) (lf 1144014369366589494) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 972858889278226440) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p37788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441c8cb8463068216d49bdc3b306c502162ed8119008a0cec24b937b04ce032c0428089220e008c03192e50f961f3447b88a90f6a2034000814700ee43229bdc5db023201149c1823f02924dec4025383a316125c06e80cb0112441a612d38318494e162f19372a707468c9bf93710eae462c39c826703124d3a9bbc5df0bb6046419d87cb0f9e1f349bb88f7108a22a435888b510ce20348d493810c621adc2bd5381867604642ed814906de08fc2398732984b468c9b7937126fe1d8c2ef826718494dde2ed811906761f2c3e787cd11ee211445488b510ce20341b7814708e606ec9bb8732984b062461283b70b6a18940f882bca6ff467c8d18045235a4da49bec85f26f723d43e4859ca6f321949a68146a6ef163c35b86910af64dd631891a8a6e74a949b8c0d922a14dbe8d1936d81c6462a9b5c17f02b94da619d85d708ea0dba9b3c5d326c246a29b2c02726c70d3c1ef908aa6c3074c94f535f83a6056a9aec003002616fc9adc46106c54d669a893578e9646aa9aac5e50e964d4e99091aaa6a3000c0078465045e02829a7c33705794d36454880ca6971d048d653498b1e1a3a2ced33900c512462ce8606891b1244246851a8ce34b6445e46678cce19c43398d56a68f0ce42d5844706a14d1642288670da612a620390c8894f129c28784a8a68710d425253418d7616fc2cc533f807e4322925c34124954cf61259322a6770dfc1d686070b42465a99cc0250042422a99bc5d708fa0dba13fc8a90f9909f613e82dd04fd4cd62d987670c514cce2d987690c514cc6023806700014c8e08c9322a65f0464122816b02924ba4304532d90124cae47387d6a65312541bd5327800e000c06253258006031a991c5cf009a0522990c6bb0ebe1cca11ec34306e908e611e82d7047149b602b926ca63f124c1ba531d8af61c1c45a88f711c94c6e28380cd864a1e52064c0cd001e032298cc71d0cf14c5e14b9312a62b172c2cf86b90c0222f447a88e30e114c4e15382a11af94c46044809aa61f0b543cb481591b22052986c5cd0c0d4c2e0c681ca827b170c09e42618c6a1a3a12dc26104b60ba2984c32104ed4c1e2be857f0d1d43b63aa90eca60b2114463412d822e00ac0cf812c8e6b022405047318e62162439a49058bda057a421c90505a62144421530384a22404419c8f3106510de21b86c2a603026c23752ff8242064c00e52fd9e421cfc78d52e5808a4b9297dc24502914be60dd8690a5ef00442cc52f58bb61b4e19d836c826316b409886d31007200c46fc8d311bd4bce0fd82e8a5e300dc04e52ef823e17a42cc52ed8d2a1f22975c8f70f954ba634a88bc911322a444452e7a5b2220a972c33b06da018c42f88f50f9122464798890a5c70cec08c880510be052437e836ea5c3045c01585a302614b7e1d98622a5bb177431248f1852a0a946e347bf8f7e23c296dc339069d0dae19d836aa5b323d442f52d78a1a14641f952d5822e04b2400c3390b420e5c1a747d38fa62002969c1ad05d11af635e851aa5a316841cd8606a59f1bc43c152cd81120272965c55706561e5a964c53106a60fca963c5530e5a1e52962c30f015e040a961c31300fa0412960c7130f294afe37686dd0b314af618f854f0f2a179417d852f0f0a18d495843eb8a9e4ae21f2c3e509ee0faa95dc5330dc61e1a95cc31f0f2d4ade24192b5a4d21fd2959c5350f094ac63c187850d7616e42cc409f813e001c05152af806e0d7a3dbc0010f6e1ed2955c05525554ab638987950a1e1b0a3eec8f30fb94aae1a1849f0bd60df2954c3290f314a9e2da835ca54b047c131818102b94a8e2d1812ca543047c0be826302b919e6192879288cf1e2c33c445f88be119c28d529f823e178c0bf815aa53b172434f8608a5371c342b78606a53314c41fb529783f609e294ac03708d20282949c08901954a461a0811d007200721f7c5bb07de0d92470c3af24f5233e47a88ce8f771eec4704f479e8e146a947c5c300720d823ffc8f70ffd4a3610382b883a3178493d406b81e201aa0e6c1d1039a0ba21e6c3cd0a350dde1a18376a4f70d0c1bc47f1a4f61fc2205c40b25171f043fb52898b7a198a943c5530f2d4a1631a868ca507057c2f485ed0f314a062f6815ca4ff047c0af527d8112031293dc8fd115549e61a1837ca4ef0d0c2f7837c9197047c2f7815e8fa7239c3e9487b91fa21ea322c34f11961912416c52d07e51f163e2882ca4eb239c48452738a5e49c617f8784a4df23dc42a526d8bde0572465c8cb11ce215a935c8ab112b23f444a487f8fce22b23e0c7c110fd204e47c8812913b22cc44e52698f7e226241bc89d116620da933c53507f1499631083bea4c7209c47987e8a4c3215447b88be8c5b177c311462b8c5615f4316525f8afa15fc34648d78f82235a92ec28105c6076292dc12102460ba292cc3010cc21e1a926c3052499495e42487e791f21f9a412c8f9104949561a283470a35494e2178482a4a30d0c2f3924f80aa0de20c8c19105fa0ba23e3c7c7112a120a926c1f704a1492e2df83628d2b23d440246938d26161c34a484f8f8a213a40dc8d91035206647e8818a49310d42375247908e491647e87f08ff322cc3fc48fb91fa23ea3e1c7c30fd9490e29182f101ed490629f8309020548fe1e483f0a47b48ec75d84131db148ee20d84211d3d) (ReplayFast.packedGroup 6 0x4642eb833b1ef21c448a8825904be4e841e7834f10b6214c45488f51172217c2bd866725e94e86331877d25a51c462eb833b266e11f4432871125d722a4475467b8b6205849c444a98b6205842ef93888897047c0ae410b82160d0c2f0844b0e7212a48d6867b22fa05a48c5876d0ed2468c8d586b925d64e760138447268e1b2c3ddc7bb10b5238e47a88e28e6b035c8a844a98bc20d0c0b08763231605a48be811f02ba1c8c1be444b821617848d38161089619148cb8027095219ec8be80430e6a05a48c58161269d1cd68d685d902320ce48d1823f0e6a18942bf85b323561cfc35c934710b622a445c880d11d615ec0a587090c6206ec3c4868f23511cd68d691a30d6219e48d487430f16078c6128d588cf7042c22593a0895305848d184a922fa05a48c580d922a2099c9a744a98bc2058408f84a902b919162f083af0b6a18a2254d1a304ca4db2225d3970217469c8cf833b09521ce408585c70bc617742ef917d235246b408c81690c62462c3b68769234646ac23a878b0d724c72085c739008a058408591a301c6462c3b187690cf646b48d5917d0bae4da423a86b910c2219447b88a911ba23ac36586cd0e1a1104223844b040e092c8cb910722a200dc39a410b808a0cec0b087610eda46b48c585d702d245f408f815b26c206ec9ca91a906da18c408544a9a33e01148d381610ce6462c33d917d0c8a4d3c2ee91a90bb6046411f84a910ca22a44069375829630960e190c884531ae48d583b308c230949538229256512a62ee91a909524bd29b9c469045e1bca322c161234e19ec8be85db0c8a468c9a79363808a08fc06c80df22a2441c1338337235a0afc9b48475045e21948d588a90e7e1ae4475870c8c8b4d3c8d393830cf645f42ed8119008a0cec11f8645235a4dcc2bf85b50b66465c8d586b926c6216c45488b9101a15ec0a5863126e94d8e19d9363234d4dd68d481bb0d621a429b9d1a70cf645f432291ad0bb60464022833b0c4a18a435883b30cf246a48cb878b0c624dd442d8853115223d445c885f26e615ec1b7908b0dee0f7c57a8af11d7e16641e483f4a6eb469c31483b3232e4e0c19d93628c8b4e0c2ed8119008a0cec1339151211619142da919707be0d3c42988f50f66217c1b780ab26624322322c6250c521a6435883b32352465c31883df0c894dce2c086b70c4a15ec35893748cf7011419d811f0bc64a940ae915104ca46b499b886111ee215433d88d581b2468a33dc33b27060344883938f26c6465c2da937a8ce7467c022833b02c205a48be811f0bc6056c9b09395037646a431885d306da042e43288a911aa1a7433d4085a34a021433985e1272e468c9d9939d23161d8c8d6937322fa046402185d90b3a1f34454880d0292051c06c80df047e06ec8a8910724fa042408587952192070c130d1a90d6609829b9c5e126e54ece9ce93b1a3164ebe35985e10b62062431252fb8bb24bea9d4c6350cc51d361d786228e0309940ae4673810a46948cf874d22fa19cc38091a326fe1d8c9b653398c6a1a42380c04527061d843b68063235a462c3e68245115220349c94673a33e4ce42ed8119008a0cec03192e50f961f3c3e688f7108a22a445a8867101a0dbc9c9814703764ea48d687010af618bc33991a927571ab42ee8690a753176c08c814703760cec9d4474d810a46942f193ab0e9a462c3b692a526e2468a3a6d39b0bc6047c3a6919f008a4e0c3b0876700c646b48d587cf0bae1ae49b5c84511da4eb49b58708a75b1e243c591a90d5a4a129d5d1a5010a178c9d3c5b127454e263598624a6f70d049bd53878d764e223a6d19f0e9a462c9c3917d2672176c08c8045274e051c0dd87390676018c97287cb0f9e1f2447b884511ea22d443392e3235a4ea62ef93810b1e1adc2bd867323521ab434853a7808a0cec4078805108a23d443387c906de018c26093a5a706468a9c3c0450676047c2f192a5030245440ae8265235a4cdc3a1885f234623d43e493868e9b1ce4022875723464e0c03187cf0f9a1f2442288a911ea219c40693a522fa176c97191ad0bbe1d349c0536b847e4daa9d2c5b10e72178c9d1c6b302fe18929b2c73304ea4542042d1a5234e02149d1917d008616743e588f710aa07441d79364a7474e5c9d0d1a30bc24e749b9918aa73f1f9c3f953998bc20d0c1bd8733075e1aec8cb939923554e769cb939b81c6468a975d1970e1f0ebc1bc470ba5d621522bac70f0aea1c2a9ccc027268d4d968cb833926c94e5e2f0936786860ec41bc4c258d6e1ae48d587670b661bca042d1a7234a467c61291a5008a4e0c03187cd11522034042823f272645f49b38045234a4e0c03187cd11522034042823f272645f49729395a6c212a48d4537b806e4dea9c4c6f3088211849c453938232176c0a453918bc64a923a6c6bb0e9a46aa9c7c44108c64e261a89196810b02149c4917ca71b23e49c5c8ad0ac54e262f1811f26d50216022938300c61f34454880d0f9e2114433833b0232176c04291ad266e05248a8823f27114e0e00f802700464e0a9c4d1ad0bb6046419d87cb0f9e1f3447b8845115222d4433880d06de05240a384730e0206ec064857b0c5e18c48d485dd0d2e4dde19585570f2902162ed8119008a1d840429151270e1f349bb88a9047e20340a4538780c6034400f80272707)) (q (ReplayFast.packedGroup 6 0x4e044035389a34a06ec0e191a90bba1ac431e86908217176c08c833b220e4e240a58807101e23dc422885510ce4d9c8d485dd0d6218942cd85b5232e042c1a853898376070c8d485dd0d6218940f985b305fa08ea2b9d1a3233e4da49b391ad2352177c3588572a5d702d41b7405983ae0162085c5b50b66042c8cb41d7a036014c8a881d711a94b9620392e526cd075e864805322a24e140c085e3233e00f4008876d01a2441c9a8938903ae46ac19d823f04ca46b42eb93370d724baa0ebcf7905760af40ac821d044e0c6c0dd82e903ae46a4203936710c6239c3eb93938102019c84553898302178c23980b508fa02c48d682650e661cc40ac85810c4a1a1c8d492cb080e2d729c2d18b233e406c9cd918b007a000c9bf805322fa0374883816927060cec03187cb270323dc42a936f25994dfe39a918aa6eb16c431a86ad0cc54dbe45a938ea6cf174c20386d2a6cb163c3484085810a406a9b1c11f24d94d3e391827ca69b1eec36853458e46129a97dc34106c54bae43288a911d61cec38652e581024cac43152a58bbe1892472c243029122d6231846526de465a3a6c49704ce03223a1c22f08ca1bca387c26705791bde113821d05d119ee96587308ce7046497d45758f1615d2333c7431df915ce312862b0b6a0eda254c58b0b1a0072138c33b04964cdc9c9934d10c909862da874c821711348d54085a34a02142b5856f0b36042c1308739095246b413891a70dee462c3b68769116a468c8d5917d0b56010c8cb85730bc217748cf91a926d211d43c586728ae71acc02181610c4e0ebc472919e84e309c413044a98cce098608581610b3609842f086450c4a465c35985a7234d0986254810b04c245f40b4918b02c2467c387867b0bba46a40b081692316010c9a785730ad608fc612814b268a203a387d1ad0086166c2b7856b234e16942d391ab232e1c3c2c4872f23464da423a8865115223ac952823f269d4a968d187430e191cbe1a083b308c21bcc95382ff25651c3e31286290d620ecc8d491a30f161d0c9b484750ce7219497587068953042c130917d02d2462c0b0859b0ad6177c25486250c52469c35885a50b4e46ac8cb86bb07660ebc8d1919f26c64c84397855325720af2130c10b02c2166c2f186250c5209848c592a522a219cc8cb85a70cf6469a339c3b311a9098607191a30d660ec433991a6821715cc2b7856b02161ce438791a725ca46b49b2917d00864d9c8c5876d0ed24dfc8d583430bc216742d587cf0f9a465c42288a9075e23b4406837b028e11cc0dd87070f121e2c1305367808609140a4880511ea1f2403180e327494d960859365116a462a9b2c5e326ca467c9b3939aa6df16ac8d5536b87da146a9b2d39b008a178c08f92e5235a1c3c8d3810b0e7215bc2b5938300c64dac3e752e58cce042a971c7130b311c3e08582718b4a46ac3b3876926dd06d60229368821715cc2b5810b0e1e09c48d681b522fa010c2ce87cd115220340a48245276109c62b5810b0e1e4e5c8d18573036a45f4021859d0f961f3447b88a910aa20340a4823f275e4e648c5849f0e6906d638785e1036909ae135827105d11c3e08585730ad6467c022870f0bc617742ef917d235246b49bf938325ca018c3e687c9115223d440692e32726051c122866f231606243598c588e1f467c387937f235a0114085859b2706018c3e688a9101a06d48be9393048a4d920dac1b502151c3e8cf810b0b361c3c9b2d18b03124e22969c6ad26711c3e9cd80450216166c9c180630f9e1f3442288a910ce20340da917d27021aec8d585ab232e1acc96f41b58b364e8a085d1a70b4e465c1a0810b0bc21c3a085d1a70b4e465c2d291ab0b3615ac8cf80450216178c2ef917d235a4dfc9c183b308c24dec03191070f9223d497180931d05042e02291a70b4e465c2d291ab0ae215ac08591a30b3a1f3c422886726d246b435d85710ad61f3c3e688451152219c406836f270211cc23b936522f9042e02293830766118403187cf108a219c1b7847309d902168d2808502c2042c2d881b50e72199c8d686f723161db43b491a323561ae4359939d232e4b4c8cf85e1075e189a969c10b036a199c8d686f7231622d48be85d900861da48d586b90eda468c39c936908ea4b4c43285dd115246a4475878b0e0d4b4e08581b50cce1bdc8c588b522fa46b42ec80430ed246ac35c876d23461ce4472d36908ea219445488eb275a1c1a45ac76d270a468a37bc667235a16c40b0816922fa047c2f1815d0d6608fc31390c9007e4e6c9b091a90ba21ce41d88767233e46ac19d939506da1e2c35c886525d61c22333c7610ec64dba0dac10b0b6205840da85e1271106d608584a9235a05848cf80450bae19ec2c485870bc617748be91a902d2462c0da91a326d22194454880d269e046411f9374836b05840b4918b269e1acc31583b3232e4e0c08c91ad0bae011419d85b11ef208fc33381bb0642052c403880f11ee211442a8867069e4cdc1e791510cc609640da92d28ccf08fc08c91a9235a175c19d86790f16199c8d586b90e761c246ac8f0511ca19a447b88b50af5199e11f81190bae011419d86672766216c42988a911ea203442f814b25ea0dbc33786f71e094ece7bc834f06a20f3c22086630de61df40d681fb045e0ba4883825f274303448a84667847e) (q (ReplayFast.packedGroup 6 0xdf402a8701235a172c3a48673267645f42f7837a8e0301642f5872f116e4cec2e485cf23521c048be467b823205221bec7cd115220343e78845118e057c1a1805922a222dc33d917d00ae17bc1be837b235a172c99d467b8232173c472437d86fa057a138c059270e16e435291a682bf406c02c919f067617340228735233e057c47641cf85fe0ba20afc70922fa0464482919f02be09c48a881cf235a406c02280590b9a0cec2f987cf0f9a21144548867118e20341b687070c1205240a391ab0d3208fc0dd866f0ed619ec06491a90aa21a4c19587948e1324148cf815f04e245440e791ad203601140be80530e1124160e7885fa49e46b233dc4ef09d611841dc4271839e46b48cf815f2036011419d805904e24cdc23e917d10ca05f445488c50e0e46ac3b58741189d073e8cf815f2036011402c85cd0eca073c13387310f1219ec2f284650e664c842c786b72356167c98688bf117a230447b88f511ce237440289090e0245f408c814703761a4434c87b10d9a0cb4946470183a6241233dc15f0e9a1d94133867a848b04649b381c326f1073e8cf815f0eca406c02280590b9a0cec2f99151048a45f438080d1220e073c1dc86452356167c98688bd11ea201442f92eb26451c068cf815f22a21d9480d80590be6034488381cf0e020ee2232d35500b109163b28f79023e05f413285ed0e66056436081cd06660af20afd01b008a01648c5815f22fa4df48a88465092e11cc8d68749048a4dca232c15f22fa462c80d804511da1f3423288a9235a203433948eda03601142ce4465823201642e6833b0f9e1f3442288a910ce231c406836d0292051c11f81bb08ca124430491a70d321d4633791a90bca4ce2232c7510bca46a4337846482bf406c02280590b9a0cec39a815f2316406c0228059271245440299383235a1d24384d385023e01642e6833b10ce231c476836d26f64c34304815b02ae15bc2f4823f26fe1c229c4d18b26fb035c80d473588e64df41b7415f80b217cc0c5918b2036011439a815f270b21143e7859ca70701642f68275120a1d440e9937b2352219445488c52539057e029811f00b2173419d8867118e23b41b6937b120a46b43a4930d092218242b791a72706057c2f4869f23514e0e34c823f029e1c2499c937f8cd646a2482c053023e09d44824735a3161cd480d537b83a643249b391a88ea3016439c87510e661aec8d553738b9e04640a4880f108a4a6e46388ed25354dc64689370a6af1d4c02c531d8b3e1d3c9865295a5a2181c8cb859f235608bc94a48d1823e23421bec5eb06860df2982c05506f549de23184eca34b010c8d2811f22f90df602b837c913311fc282889911e62292927c74100b14696021804122fa4544468c26324d922de3aa805890734e3444742298452441a383c59f0e7a4c32380d3570c8b1aec2df93728c6317b4380446580b21d5430442298046018a0eac05724ed074602c85cb075a465c19c837f08ca4dbc8d5885b0e7a22a4462933a839f01641c9833b09da110423188b508ca465c8d5874b004e0d44930930c836b1f3c982860480b306d402c837f234a17841a18839203607448d281d52036073c08c81d1234a06d42f0834300b20dfc11481612666191431586292356465c2cd85b10d620ce41ce91a72352468c2ea8631263e46b435c878b0e761c1c98e4229a34a06d42f0834300b20dfc41c88b7039e07448d281b500b2092c8d6822923460e748cb81890c8922de0e7804303a246940da85e100b20dfc45b93330c8a18ac31491ab232e166c2d88339073a469c8d181cf023246940da85e1068601641bf86b123524c7c2ea8631235a052435c880f0af6211445d48b7a34a06240e84839a49e4542397c34300aa127c1bd470788e60dd2114d1a5036a17841a1822900b1073e8d281b50bc20d0c02c837f039e45f233bc53108dd0de6234836283a3462c80d81b503a2015439a422986fe4c7a0e8c1b500b20dfc0e891a4839f015c1bc41b5a33e01648d28229036a1db40e745a58b5611343684229a33e01640da81cf00b208a48cb8387203508a68d2805906fe062431586b123521acc8d386310ba61a6419d83410b6a18a42c485e30bbe1cbc8be91ad235604643c582290b4a1cec98e857b06d222dc33b826191ce23420dad19f00b206d40e7c1cf234506d680d919f00b246941c39197036a09822b9c46109d906d62da81b484c3462c10ec0dd220d075e31481ef0c45073e1c8901a836b118c9bd408591fa20e41694059a34a021402c805522a2406c0da81cf03ab1db446a41cf836a406c02a915100ae45f400988d50bc20ec40c4862b266a1ac48d591a9263e46b4125873b0f16379433c8e96836b406c02a937e821717841304059a34a02149c2919f1ef2406c0eb917d0bb6016439c876d0ec61da48d191ad235606d423a86b910ca22a4475870d0e0e08fc3c4878b235217740c486b101be441c19b82b7043a089c08581d5039e0ba2085c68f03e618f431a81b880b34694042919f03ae45f42ed901b270a00f402c90c90312042c8d1857301be219488388a9066e23ac15f82bd0e1e08bc11f91ad235611d435c873f0e194e062c386248217469480d9383010a4e140eb917d233e176c02c81892192046419d803d00063de419b82bf057a07ec11f825f0216089c17493890296) (ReplayFast.packedGroup 6 0x4a8493e81570bd203f40dd91a92192101c041415da03601640328175231609c4883919f0b9a0cec1c9807f08e60dbc43088f711ba21540b6917d02c201749b7833704ca46b4927815d001e000c9a880a12356081c2cf86b90d99057680d805900ca05b48be919f0b9a0cec1c9807f08e60dbc43188e70fae219445488eb21920d440dd81d302ba46a21a8d01b00b201940ba918b02c205b48be833704ca46b4927811f02b6055c2f4823f0aea46a2138d01b00b2467c2e6833b072601fc239836f10c6239c3eb806502da45f408f817523160584138915104c6014c95081570bd206ec8d490c902bb101c9c9407f80b2406c8cf839300ca05b48be811f02ea462c0b0807f04c6014c0ae81570bd24dec8d490c910c6101c47387d700b2406c032816d22fa0584029811f02ea462c1318157219206ec06480fd010501fe80d915111aa016480d806502da45f403f8003001e45441389107233e0e4c19d81752316058402e833704ca46b499b886111ee21549b7809c84cb09943b282bc8147047c13285ed02b101fe8a8901b11aa016480d806502da45f47bc816102ea462c1389107233e0cec1c9821d235a4cdc43088f710aa01749b785f308fa1ed41a883b9006e028c0e685e92352218c47387d7211643242038067150e0004053807e839b047c0ae815b04ae0732051c22701450d4652484e9022243248458b7f014e4cc2138c0d12035087608f863080cb406c02c806506fe0e7c1c983a7232e467c8d18341043a00f4021804122fa45442f79328843b406c02c8065073e465c1a083a723460e4c8cf837f043a09c4231803706c6166c2c2857d0b7616fc8d391ab06ea11cc2498495235a45442e5837d0e7a1ae438688e911a6202c46193230c0645f434d817d00ae4d7c8d44271843a406c02c8065073e465c1a083a723460e4c8cf837f04e2125402a857306f645f42e385eb0bce46b48d48351101e2114463834f2356167c39e869f0c050d461a0805506f6179c8d481190b8e30940a34271a0364e8488342298bd64c7a10ed01b00b201941cf919706820e9c8d18393233e0dfc10e8463006e0d8c2be938922a21254982421da316087480d415f91f2223a032d01b045245f40218059045245f42e783510686057c03291a320364d5c232910706da454424c849d07de465c1bc827087df01649688379918a22a43e6859c84530d4411480652346406c0be937086a308a40af847300ca468c80d80590be6467c1de833b0b9a01141b7886110ca23dc4548855118a4c7406f91ab220e0d4498692d10b36465c1a0803706f10d4606f910700b21ce43a391ad0c8a465c2d08027099a0d42138c03700b23de430384910b36167c8d391ab08d20d941f7936a82bf01948d1901b00b208a4138843f02be46b42e586b701121af402a8573252645f411f8119008605244078845118e4a5235ec6b700b2057c8d685cb087e09c411480652346406c2f9919f077a01149b4847510ca293c7448c1f11520ac4462929325a2181c98e8003232e166c1bc91aa8d6f406c03291a301be441a2b9c17d11a1057e21f82710452406c1338465220e4a4c01e805500a6467c8be815f0b39119603291a301be406a21fc36d22a10f3692b832e86db01948d180d9203509c60329357234508a603291a326da406a046c6bd0a36023421f415f823201642e6833b0f9e1f3442288a910ce231c406836d092218240a391a70d3206ec3a84065a03601640af806508e6124c24a91ad22a2010406b918b04e20df49c2822886fb08fc125917d02fa4d8a138c05900ca057c249934a8453172c94d406582be406c1be8065008646940be917c80cb0df40af901b00b201948a883cd08ca09c48d685cb0ae608a2334c1190386051a2b9c05500b24a4c11f826322fa04640a4880f108a231c303933b0b3e22d48d5876b09d909c6232815f00ca454402a837d203601642f5826726424a8494991ab22fa441c2cf85cf0046181c930827088cb01649a5873900ca45441be874d04ce1cc423292ca879b057c032915100aa0df41a1901b00b21f2c3e787cd0e0223dc42288a922fa2154463880d0232173c0a4823f2526032c8838007004609c48d6924f0c0e4cec2cd859f0b4246ac9ad919684e30154949910700b217ac3979321075a46ac8cb859f089a074619c835080cb0df40af805903a245f42e78065235a4cf44078845118e09c4303933b0b3e16848d59197069f1dac2b9427190be01960e8917d20360df40af876501a2441c1388065232e0eb493b406581a2441c2f580590b9e04641a18f79067216840138607117e22f447b88f510aa1ed4402834f271e4c8c1e784eb047e02a42b385650e6600042c786bf00ca0f32138c5eb00b2173c38383ad232e0ce42d0802704e2181445e88f5100a4c8c3a5823f26a509c63b280590b9e0464138885b115222e44068147264608fc39984650d6e46a4334857a84e31d9402c874b235608bc1384707868601649ac837a83a3406c1be815f06863de408f80570bde05f41bd926d02b60eb4068826504ae07348cb9107235a009c0e88227013d1c063e78845118e0df40af834300b2047c02b85ef02fa0dec936815b075a09940e99197235a46a42d085cb0d3e18121bed01b267e462c1be859d20350df680d933f02be0d0c02c87cf0f9a211445488c7101a)))) (q (q (ReplayFast.packedGroup 6 0x4d5e2978784a6ab17b40ac535385f61e129a8c50909494d2e0c6814103914d260c6807d03954d061798127053a086a99fc5bd027146b62dc91ad0cc54cee2c49348a66f20740e553338b7a04da998c71d0f2920763fc881ca65f05040e34217824e068c1678216a65b124c1bd5329831a069a991c3c307cd4c8621784b309054c7e3728782a63b04fc37a827c8d7f18c435f52c78a5e0c042a783250f0a1e543cb8651258d4b9e18092e6a62f1b8c97a53158a220fda987c34907e54c162dd92fa8f8b08643e28892a5eb0c04976c52f0f054bae1e183e0a5d320cc3fa52e78a5e4a9a96fc5e902b14b1e2f292b0a5871f3c44952bd8a9201f408352af8282093a206c3c308194a9e32c8784a5474a2c20648438ef21c140fb8842847b17ac11e52a1812203da421c8430f194a6e1b48484a52b02d4128529385e61494038809701f5497e92f85dd0c4d4a3e3a687ea913b2274481528d8b8204da941c7e70fb54a062358361806e0d8293bd263043549b60388b22a4bb16dc09b5259998201c474e524f80aa0dda926c5db028d073e37981fb039d228e2a78794889b113445151ad8b1e1bca8d5c58926c9008e011839d1211462e2e1918a830f00d40c351a980a6098c22551a7912e11fa447c3ad111d46962e1803906c906d62e68393004a168c0da51a38b1e15fc379519f8042018a8cbc021007e018a8c5c03925f5123e01085c90d4206d60da80628913123c244851a910f118c248407f8b921a841ff807e845700dc4434187830e16dc115813aa2a308448a8517d8b5e4b6a7bcc5d500423de28a8c5ad025d21962d78864a20f0f2431f50c98bc2189a845c1fb04f5406e2f083af26653de60e1806325da051a314c5e10eda0ec43144c258bde056a03fc07f0da519ee96d92610c09013602682430cf51af644886bc96ff07ec190827a950f141c2524a498ffe22fc302490988920742482c5c302710fee2e7816d028d0fd61fa850b07f52116422883a91fb1b5c2cc48f981fa0452383c6b9268e1c34383885891ef1f3c07c485f805a0f6c42f469b902a1a6a42fc427110a220c93792d910bd23d62f6815a91e7080421b48ed914a1b4a475d2e70da511a6234836491d31c0421348e7a4c2180246ec4d111b92396375846a91bb12ec77c48d98ab2045246ac5dd0b621ab4312480187b22002469c8010c12109a465c57525ce1092464c6b125b9231e2d985df0eb61892461c5510ad122ee296856891730c9417448b78ed60af245ac52f0efd22ce117846a91531adc3f248518d52158421488510ad5229e1e7842a914b4b9c213483b805a20ea451c5ab03a122864508b7f015e377a450c0b501622d62447c46325f5222616a82808c17143c2b446098e02215a303c607118d15ae305856b0c11221e234924a90ef155c08648758a9e15a2438cf750a3521b6190925c90cb0f6c96d485fa5b615ac3694845a4c2211242dc74b1d2521562e686d290a3222446248458b421812420c5e706f520fe9738428907b16c4311483b87b62002417c7770d761dd2408c8110ae90d862dd8360904f1774942482188020ffc868408181024cb40a3481f8d42070c2018d369023219c1388146901f074c2f4815a901717bc1bd408da4aa02322e9c5cf265d04c608b8130848b174c1224711809e1c42402c73d26291fee08f92828fdf0d049a047438ed61d0a3f6c33b266d1f8e19693168fc3045c95143eba57a0faa3ebc5b525bd04be08b812e8fab0a14926414b8232052a0a2c11902890dbe19d836e828f04640a3478d8ef21e321b8c33b06e11f4642887fa8f9f21443f747cd90a21f8a3dec8b310ed1ee645987e08c8b21143224607908a181a3dac8450fa91ece42287ce8c6322a43184751915221923a6c8d910e91d2646c886c8e6b2364408473191e6209a34fc8f90d3d19c647c86708e5f23e4438463391fa18ca35bc8fd0d6d1c2647e882e8e0f234c474470191ce221a366c8f70fa1000647a80008c672324319457b917615ea35fc8b90af5141645385048d7b229428246b79142141234fc8a30a090b4e41e82d28d3720fc169467190760b4a0fcc81f03f1191641081f880031ecc00046318f720002303c7bd000116a62f3823c8b3b012c9b3413d823a04f2096c5a9025915d602892f4893b153c98744998a924b0a248c341255d11961a092a6833304840cc415b823e056a0acc11f02b104ee08e813a826f047409b4139823a04e20abc11f02ad0d7e1a0835e86cb0d041b2437b86860dea102c12304090436076810c86c30d041b0435d86820d72041c053010510fe2f5872e87df014c9c8437d864a4b1a1bcc05711950dd61a0928e86db14d492c415d803a162c0ad41498b9e04640ae814886c7088c174435180ce0202199c5e724f509d63f682d311662102138c845101d099612b82e8844f4ba430241cd8bca18d42cc415da5d2181a041c11f04ea4a0203fc6710c0901963db886080b3016480d806502c205d48c5807f008a46948cf407f80b2406c032816d22fa05d48c5816100fe23448a888d520360164032817523163de40b0816d22fa01fc02b85ef039a0ccc4689151068603448838227013e0afc26c84e506f501fe02c901b00ca05b48be811f02ea462c0b0919f067617341c9807f08e60dbc43188e70fae09c4883815d234603648a8826300a6) (ReplayFast.packedGroup 6 0x1040b085190a1a1db431583b307e511f67c781651efd054602c81651f1101060b0803b000632cc0a88f470b6201020a8c2db0a1a0cdc0f9878302a222da01dc16105b61434795803b036608b43c1434f83e20702020c6b30eda4e04799403b9e56058416d850d00761acc3b6862b0c4a0ecc2c48f7d095100ee0b08f47101e0874020815b02ae12a47a38263047e05840e280ed066e04540e081f303360d3c15f820700760dfc1dc803701324f7c7da92611eea167406888611e4e3d6c7a587ff25c10266289851709560b843cc8f191e3a3c7c7918f0d1e2e1a8423e878b1df500ee2898517095613b404c803a869f3d1c131823f09ce0ab4271809f00770d3c01d404182c23d1c16d850d03c201040a993db057901067a38161089608fc8d481e303b606ec407821d023e03bc07892a5068215cc00e8037069e0dfc1ab880527be3ed47ba926100824b9403380d11e4d201678c8f071e3a3c7c35083fb24b10d3e289851709560d3c99f8f191e3a3c8478f8f231e2e0e2c350878b10094cfe9ef8fb51eea4984203933f01a23d6a99fc173072601643508e76a54b078c0ed8f2b0a3214349528f2507e6198a952c1e303b63cac16d850d25ae198c2c78f7d8f061d0c01d4f2b82c215f42bf85bb0b6216f496b8f4702b6078c0ed8f2a9e8f3df47a38f1c8f771eec2d252619e8a05cc79c50c98bd2074c99c4fb59ed205cc7af4f759f6205cc7ba4f439e863ed27decfbd02de05a47b84fbd9f0605947b94f8d9f3a05cc7b94f3f82ea3cfa7becfbd1f1a05947be4fbd82da05cc7b84fb59f3a05b47c14f479e22059c7874f4382ea05a47c64f4182e205d47874f3f9e3a05bc7be4f3b8d66178c9e849f181de03c44f689f100393cd63b192a49e671acc2d886629e631acc2d890c89e570b6c28686630b721e0a792c0ef01e216442c9801c9a4b17943484cb383664cfa652c4610de5318e07780f1023e015c00e4081838617542018080984b0b6c2868784977b03b41cc92db10ae1c0446c842a91d3152c08246098c124b6a300c60124c220ea445c16700b1220e289848f85c21e5a1fdd3dd080610047da41c18d5e0b8428987970d66146432086990a1a145c0f581e31e4a07047848f431e8e3d141d285c907f63cec0e293dd1e82329402286d310c601c447443fb8b920e94021816d1a4a123c4228f390b3632cc79f41c18d5e0b8428987970d661a6407681c11106100c2008f1f1f863ed401f83a5038a3e3c0b691970f9209fc34a88c507f615ac03e8b0f0f3e2bfa441cf191f723edc2038fad038a3e240b681c3177a01c432b8bd8838b015c61241c18d5e0b8428987970d6619041418c6311063c647dc8fb7038607140e08f8901463ef43c58c41198a391c0b98f2a91071abc359869901da220c78f8fc3074a222c46c842891170e94442888b24de1ecc41d91971f5605cc2dd8f7f196700e409c48838d5e1acc17085130f2e318c0e188831f1a028c6598fc491070a0c35782e10a261e5c63181c1038a070c4418f1101463c8c659c78b198a01c432b8ea09107190434c85190a26143428b80ed007e0e946928ca500e2109c65988830caa4b5c96c859d05ee068c08a88130ad221241978e2106ae0eb409c8870994b144c2868c97198a32943cf87a5198632fc27385689e5f21241974cb3996638bc795c2f7065e4f840d14d25874a168c0b9848e98c7318c03886571a493c9617085130f2e0a0c7838f251e5e3ccc798840327c61e2c79a80a31e5605b40e18bdaa7c7331469d8e4705ee4ca40e2832f27c3205442645738a26145c02b85ef0ae649e493d83ad043a12929efcf7f02e63f0a9eec5190a26143428b8f431e8e0ffc7a053db8ed61e0a9ecc011002617749e453d79e2e0e2c78c53d587ae1ada9e9c8ab0ac5060631a85e905c20b942d8818111aa4bbc38b827aa7a316c43134a498b4629229d5c635275511367d593cf1f3e11341168fc6a79f3dfc7cf81871eb93dae1f78f6aa79b1b5c3614181823e06049e453cb9ee6038c7bd53c98b620b9428b863511aa16643b487630d854f1e36b8782a75b1da40c086248fa71f4c039417b85b60b942f1817b0c4a49749d6844b0dca00d41568236a78b1e542ee868ca77f0b849df53c39e2e0e1478a4fa7a7860e7c1d28fa6a7873c641cb8f14a7831d0479141b5808a06d29dfc7950d194ef601b9310a77718d497753b986820d0c1dd48b381de143428b809d1166026a9dbc6e30f0512a607780f109514ed61ff86a310bd4ece07780ed018d4ec678a80391e1d4ebe1319326a75b03bc07893ac8c3f187c1dc53ad827204742c1801c820302c408042498f1a09240e452cf8a660bfc967422d845a04da9d2c07101f14e8e32686550b314e86209852100e203e4947938ea73b16ec2dc846aa737155439180c109494e66419884aa72f18ec28d53958a464a829c9c0bb017e00729c8c53d0ef2148c34f538f8a424c8a9c6c6530c9616629c4c6df0dde16629c3c5390a7a39629c2c5890afa1bca0d5c7c1113506960d582c503494e0e905905b070e486a9bfc381073240d29bec42f096a114a9bdc2ef265146d681091b502da460a1e8c50107a211429bcc32926e71c6c9b8c5530f294dbe32b83f0a6db10bc35b536b829a09f29b3c68726b54d9637a8794a6bf153c9adc3290f2d4d6603e86750395)) (q (ReplayFast.packedGroup 6 0x3dfc0b780d91ed63e7a0a5c5e3101e074c00980530302056204cc5b10d66178c3128cb30366000c09b936108960ab47e080e31f3d020e0b080831966000c0bd40838b62058435980310132020c79a803b029605bc9e540998cca05843598f3b06fe00c401d85190a260b8428685170f3202647bd8f391f0200fc0a884a110e23ca423a840700ce3b34768866d25c9054628985e30a2e03b41a1805724f2318c25293af2795026617085130cca1e6435985e3006200ec28b80ed02de05441a1805724f2318c25293af1f463cf47cc84030131054601d80ef0a26145c07684a102a2014c0634151807600c40b785130a1a03b40a583370ad204520a5cf6101b23e6a018c6b30b62058417285170062047c79d85e31e120dfc0a58f3507de4eb47918f0d0d86011c0a8823f26c6112c0ac8f1700264f640dd85d70fda166478f88630c5e1e2c20382610cf905460b086b30b62052c79a8f230062178c9d68f210d720b84289879507de3c3401d8517094a3cec1bf8f1b02a2015c9ec8f171e3e1e2c388414b82c200c479d8f0900763c6c28c851305c2143428b814b1e1a014c04193611e461e6478f815109420ebc78a8f1908063c1c1f983db0f163a820a8cf090bc649e478b847526c23c7c78b84070f163b420a5c03b1e26036c78d403180763c6c0188f0d02960354785414b80623c34788803b1e361acc2d881610a260b841728517030e010479a84a505023c8c2ec824b08f238340a589f127b23c7c3cc8e110cd637da0a5c1610d6616c479a8f2300763c6c00f80371e2a05441a78e0f25fa08bc15d40319e220584018814b0082061e01a8cb2829700ec78d86b30b62058407785130a2e03b479a81871e463c3c2ec8271047e052c78a88b302a200cc00180c708e612842f08625069f1ce43b487071e41052e11f81610b623cd479185d9030e3c3c78d80ef006e052c04e809b1e424bf422082070b5a1ae436888db11c60ab4386810b08ea3c5a138c5130a2e03b493e80c900aa1282018cf1100761acc0b082db0a1a00c413380410f06052e0b085b11e6a3c8c2ec8f1b0a260b8428b8769203618ac46a8f1709420dfc78f879900a211d478c936907fe3b444338ecf1d9a19b413886fb0295099e01c8cb280633c2c01d8f1b0d66143428b846d1e2a1124018826701c23c4a133cf1b0b62058428982e10a2e3cd43b48f230c4a23542f08f1f0f323c5c25084750f163b92018c15100763c6c785844900621acc2d881611e4216ac9a3885911be087479a8f2325fa1ae4365421d82c20b6c1728041046e06cc92e415180763c6c0b0837f07063cc478b4023984a00ec0b080ef01da05441a781250b7a32cc0d98035045a000c00f8137040e008c10e93b11e3a3c6c7858f210b420e6c484874f10b2237c06a85a51e1a1ae479182670189087610e83b301be3d6a1d9c16d01be3d3210ecfbf02da3e2a011cc25069e16f40b081b3026e081c0a8822d007632cc01c803500060ecc10e847709463da47b18f491ece3dbc7b687470b42008c22486b92699128e06c80d11eb111de78d8f0b01aa3c321a7c1510076058428985171e8e0ecc1a78f0d1e3a3c6c7848477043a203c79184a51e3e11e419b81c11e321a842018ecc88ef05447a3834f1e3a058401d8f1b07663c34289851700ae3c5c9eb84a308ee3c5c7848f19077a100473a44298d5e43221a7c161007605447a383b31f6a0d3c06c8fbe876703bc289851701da014c041826311a21284067434f807605cc7bd8f4702a20ecc1a780df1e950d3e1a08f7b023e03bc0788037003a014c1a743b382e63dec7a380df1e963dec07688b3275e0d3e06c8f5e82a305441a78f3f1f190d3e7898f411e3905460b08125196606cc01a803908520584001880f003e0d3a01dc1610a320b6c28682e5007605442de8cb3036600d401c813707e608dc2b983b3085115ce3598f330ece4e02214cf431e3a3c440b58f12876705440b08cb30072007c00180350366049401d880f02f60d3e1a7842907663e640ba8fb688533e7c0ba8fc2876710a420183b288533d140ba8f3c87670ecc7ce80dd1eb50ece28c850d07e605d43508f2d1f2649641ed85a103e22ef21a7c01f1e324ec47848f071e3e0f6c2018f1d0d423e9c469417b836616f4359817a82a300ec0b082db0a260b84172804102a23c647878f091e263d0478e85b10d663cec2f183b10c4a3c5c3b08767080243243cc8f23046a3c8478f878b0422369a0a8c1610076010428982e102a23e3479e8f990b621acc79d85e3076218947ca8761219210047d1879901323e7a0a8c1610076010428c851305c2143428b816f1e7e01642d886b31e76178c1d8862510e21d8486488210f323e047bf80998f161a8c76d40419f7a3c3c78881631e2500ee0b0834f02c200ec0018cb3007a144c170804103ce02642d8862927b21db479a87990c5618941bf83b30bc6054478c8f1f1e2e3c1c9da8f1482a3054423e86a307f6390c76d879f1db1026602081e703b6058401d8003196603b47a3805700a6028c8648115013215649ef92611eea101c45b838d0b3a218c38086a3085101060b0803b000632cc02083cf0ae63d1c02b90c9100a4f7c9308f75114a22de02c81731f6d2296203838d0b3a218c38086a3084d201678c8f091e3a3c7c78b93d707f6167435088a48ae7) (q (ReplayFast.packedGroup 6 0x51e0258f0880631004784401f803e013478b80290b0e15f42e380411e3a008c61286d310c249bc3ff81190cc60f3c0188f15276200dc1ab835b0b4604bc78580971ce5013601481470bce3c7c17085130bd61e6479185ef1e220b9c17280551e12076478682810386092c02641478052179c78f85eb1e4617bc78885c700823c7401184a90306020c78d87471e12070c02481470d2a22f496893b10b463c643508602830f12a40769326830700a42f382e10a2617ac3cc8f230bde0b9478682811e123c441258f1f05ce0b840e181d9009b3424682866b19f900a60208f1d009a00a47d3403b830608b2014c04d06fe010478e80ef01e200a42d1859f1e1e3c84948935d1e320e8478d4029809a0dfc0208f1d00523c8478c838b07423c5c78d935d24f500a6026834900763c7c0208f1d004600a400193b102a21ffc45f8f1906fe17241c583a10d423c5c78d860306f61cf413040298d8a01341bf8c251e0e0d040208f1d00763c7c2e4802305b60b949eb93051e320e843508f1b08c63c2c01481870366099c09e821d830608da0c3cf0b18c63c4436280ef05b60b940788f0f0476084c4ec812f003a1ff401e8695047901360208f1d00763c7c2e48023184a3c643508227028a3c842cf8605117e23043ff8701030e3c541a085bb009a3c3c12281511e4a198c1e7821d084d09c60208f1d0b92008c11e42458d42172430288bd0d2a000c01e807f1e2e318c788823d8cd23c22026c0411e3a008c35085c90c0a22f434a8c2501de03c41339291030605e401e8f131e2201fc0268f1700aa3c320c3c0411e3a008c35085c9030d08762018f08828b010478e8f1f0b923c643508023028a3c540c3c8451e0d05160a280411e3a3c7c2e48f190d42089c0c3821c844f010478e8023184a06cc08c8a491e1d0876230822b1d02024c785418786823c6478f80ef01e20eb478b83ff1526061c1e78357003a00f44764187a4b23c1a0a2cf1f00823c7478c86a10046144c2868f1b0ad215840a288bf11821ffc380811919b2229c75a80711e0d06061a983be82a3007c01b812f0297084c78541458ea64a72041c495276500ee01d8c250c6a052a01dcc250c6a010478e82db0a26143401d8083068605141d68f1b1e3215a4354856115a64ac20a2c0830076010478e8f150b420efc2498f1906fe008c61290c9267249e478881bb007a173c3548227028d020e01d837f184a3c5c99c8181010504660208f1d004630940cd81b31e0e3c3c01587e08107008c0dd81d3043a3c4201dc083184a18d40208f1d1e3205443548119028a295c529803b1e41046678c80411e3a1aa40a8808300463e9c9eb83a1087e3c6c7838f0d1e12124c03380471082000c02b935d111e3c447908f0b0232173c2cf874b0052021c3018ae70c0d054678c808300823c7461285bb0b723e9c79081458d52216a041cc250c6a020c04cc68d0e3608f2041c73901063c5c612863500823c740118f152786168498688bd030e432478840838682309431a80411e3a0b6c28693d71e321aa452992b0808330942d886b301063c5c0a285dd02a201041bf86230ec23c6c1c48f188083091461286b3028a177431a80831e2e0264788805100464be4020424581063c5c0c0cf0908023c620a8c1450bba309431a86b30297144c9df41459e3e020c78b80991e22176c0288c250d6616c401182e70a260b8478481d9038609142038bdb249a0dfc0c28189101a1d441b881450296188c69c85df1e461e6437c8d3a82971d9c3ad8f1b08ea3c8a0a2cf131e1e0b6c1728f21046a0844674409981063c5c612802305b6144c170850d02fe052c2f193a71e123c7c203879718821e2c791875b0f05020e61286b30046020c0bf814b1e123c7c78c84030d4630f2041cf110bc2309435985b100463c6404c8f090092100c1388f1f037618d4346815101063c3c1d88f1b028a0ebc40381811e29051661286b30b62008c0a381450bb23c8c9558f0d04863c4c0c48f3481333c647888c250d660b9c1708f0901323c7c0ec81c30d4634da04ccf0900923c642f08c250d6616c401185130a1a18d499c868d0376020c1d88f1b069e051c0a285d91e464aac2b48f0d0ac2090c61d81891e25020e2f0862324f6020c04c434f9e12202499583511e0d06061ca818082a306140a84181806649bc3ff917d03020f3c0cd8f3284e3100c9698f1e84c3124c791421d80a201020c3c5db00a21a5497c8146830300cc2d792d482f703bc078894b129a00720acc4071f59026600992f68107144c17092c08083176c408403b8d761662018c5a125b5008e61281610a32144c170850d0a2e00ec01185b10d6600c40418159013219943cc817b0082061c0c087690c4a1784250826102ca21c410e8f8084c30b8428986650f323e447c2821d88ea1e2c33341879f1605947bd417b82c205ec0c0c2db0a1a1e0a0bdc5b10366099c359817b0b0e4b5c331417b8b6206cc09b86b30dca18920acc0830d6616c40b085df1e6a1894020875b196600d410e40998d66144c17080990c6a4f120a8c5dd0c6a16c416d82e5023a32cc0d98035001604dc9e49389046d026604180310b6200ec0b08f8f08fa3f047e4816502d232cc0d982671f3e4f3c00f81371f5608b4103839d1f8e113435c873f0f75020e0418161029600ec7e080310132) (ReplayFast.packedGroup 6 0x9d20d2c7eb102a06924f8c8150341253605280e692130a9456e474f92121f343a749098f9a3c0a482c55724a923b637e88e3885e05462a2815091bf4a0c07548d18a4e234246dc1652121234e29382f111a3024c07b48bd9cba22f472d48bfa6ee4b2c2ab85e50ea11f863f08c15054e397245ec79b1cbd22de049937c8d1b162c2c8868c9167002c00d809c914f0bf4377865f0f0122962f18624911f1e6c5d9488b90ca1fd236dc43b0e2a1b6c0ff4877885e0542438c385209d219e0fd827690cb1f7407448639fbe3f8c0b88fea90bf024c42c485b8c4a4b742ef879290b34b0c9be48518e121f92422d2df26aa1e4a420c7090fb116ae19485aa90231c749bb480f896a494a406c723018209ea405c0af04a1202626984cb1dd1201e2a592c4900b4d541bc815700a6129a3ffc2a1051a301a3fdc1d304f118ce2ab832b0c651fb639687988fc30a941508c548c930bfc3a546478cb204622b6c6490ada191a3e6c79f0f463bfa3dec2c5065d193632691068b571a2c34485aa8f771c7498d8782809b4b2c33f804c8ef72ecc3d48bb08ea34954958474f8f523c023a5c65725651d1e0a682788e8718843bb4711814a09da1d8c50907611c361ef91da8e0f141c98a46a1832a0ba209ac2fd026a1ba411a424f8e1220640a0828b0d4106fe16781bf049d1b4e24b84ea8da34dec365c8150fd51a8695782cf038d1a16029815a8d0312d4774467d8a924b12334c2a5051a38521f8c53107e1199e1a983f48c8b211c92284991da518ce3fd8053021918be05a80e685c70b8c16c82348c0f382c0588b6283ff07fc36145f7846a08dc01a81388baf2b4c56b85988ba707fc36d92ac8b9327dc14589628b570bf40c8925b03fe16622d2c49906264cda2cfc3c31c811136395844c8b3b000c93c83bc8aeb0f241e581988ae70c241828b628a2f0c1c28b456ba5d200ba28bc3051a0513de05b80fe894716042be873288fb222c8e54479a48e0cba23bc015019511d63e6889e88db0b3c0e443f186a60fc2234d3771a4a4b2a231c68b0b311136393859888971a248834449908e0cba220c183169d0fbe19182e887a302dc1d9c54502050ec628a83f0875b1c5c390859886e31ef440b436b8d021a142cc43578702217a040c04901010d4627b83d0869f0bdc9d042e780923de20a3c539028d09c6209938e82031514080426785ea4a820dac17303690986015886484ab1dec31941f9823607e2129c11b0c89091617b822682330bfc08c403b8b8200ea120c03322f90146028924c84530d0c114423d809e1fb2014c5bf005100e601c8904845b0bec9ab405780ae202a09ec0390279073618f92b9039a1e52113c5292749087629483cd274907460a69308819b153c0664187815e49020c1c6872595054695b8102829715140588102828f12bc92941458786149428241198dca1e02078c661256503be19486870f25020e2a487950f220c0c33292a3020901fe38c92e2809b0cac2ab92cb0f2a1a0c9714041865621da01ec2cf060a0cbc12081c6806316e49dd402f84aa0b241294029806e11a200fc0ef01e2010478e8f1900520dfc7d383a11e36007c2d1859f1e1e3c849ae9290803f010478e8c25003e00a41bf8fa71e320e2c78b83a11e3600bc78385bb072e1abc78f85c90d32008c16d82e50c0622fc3ff811900623c8401e8f0f2762099c09e888f043900f60a8802b025e223c0a54031803e010478e8c2500520dfc7d38f1907423c6c2dd84610cae0d72017c74b0e823c84791935d0bd64cb2014c0411e3a309400f86af1e3e172434c8023044e00a439c87530eaa1d2c3a08f1b1e263c8479185b900761aec78787430b463c2c302802f117e49bc3ff812f040e1bcc220846103a23c52014c0411e3a309400f80290b42168c78a8f0f03de099a014c02300823c7400f86990ad622f434a8c251e321abc78f82e10a261e5c28680311e461e2c0148f11267a00f47868f1700aa020c78d85690ac207bc62b4029984a007c3578f1f00623c8c3c580290046010478e86990ad622f496c8f1905c2144c3cb804d1e2e015c784840324f649e46208edd02fa137c3ba404d984a007c357807f1e3d00c6014802300823c7400f86990ad622f496c8c250d5e3c7c0188f11009a3c5c03fc59d1e110136612801f1e321abc78f80411e3a008c02b8f09080649e424988511e3500c601180411e3a007c34c856b117a1a5461286af1e3e00c4138403d80a201fa014c02300823c7400f86990ad622f496c8c251e321abc78f80291e4617b42f58f111e2e0ffc2ba40298046010478e8c25003e3c643578f1f0b16091434c856b117a4b642e482e10a261e5c07780ed0f1600a401e85ef1e2e0ffc1b5804f188211cc786814f019d00f6788803180923c22014c58b048a15ac45e869500fe3c5c2f78f1102924cf411f81871e19007e0208f1d004600a42e3804d1e2e007c01e93d7028e051498688bd25b23c6401886d2828b051c02680411e3a309400f93d7007a00a42be85a10b46167c78a8f0f1e4206cc133803b02f23c4c7888f19028a179435485d31e45051e02680411e3a4f5c014857d0b8e051c2d1859f0bee3c3c790822700761d547894147809a010478e801f27ae00a42c580231e32091478f85e52781007e78c804d1e2e010478e838b028e00a42548031003d))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc0b291c8a7cf0bdc07b53e585fe1e1a9f1c2dd05aa08d29f0c4e507790d561dc834106aa16629efc39f24110fbe07683eea7b319647a153d785e203e2248ce2b0f3a38b21bac37506ba12442df8238a7a316cc2db8234a79f131c25d8e48a797024c0734a6b8a42147c535421d85ee08729e4d3c90972131477253c99dfa12bc77853c785fe4e243c353c5813a3c529e1c6530cae0d929e0c3d114354efe1228b16a76f07ec1928276a76b0c4c5ea470d8e1a47ca8e7ce39048a32828e0d219244e0e4c82c517b8b760d7280fc7f1020522e60fd88b882e3407c8c0917b02ce05cc0b85181a03e05d40b58170a2f740540b6917aa03f407c8c0816302de05c28c0d1c102ca40ea80fd18f230205a480f51afa35e473c0b381732055473e80e816d22fd46be8d7906102ca473a9d9d24525894ec668c8bd50bfe342a9d7c4d1098e393a9d6c4bb09a2131c77153a78a7211fa23bc4bb09a2395a006c00d08ed4e967c2939f07a1438618990e09e570cac7954f9d8a663e720d2c0710c860694122531d8a96491447d881902061e340e480a526394e8618583091769089e0388643044d3ce6189814a84db03b4136810c88db201c3fb881b0cda05042368f38a73300e499983f4a71f0a6c6295381a4ee3e129bdc533257e1e0a7bec0971efa3e1279cc317015e3ce29b4c4cd01ce1f643ed87090fce094416188d0a67f13040588f1f029543b63638f78a1c71b143c14f399e72201a870d2450e12021407f81bd04993cf60938d788b7316c42dc87708c0f3cf4303480b861e202a3a9d0ed21c61d4c87050ed8eae43b2136c26d05d13ede195881126e6032a136c26d267d3e367db92e31af13e261828f8890c7218c0ba8f8ca6c7430c871817310c54d8609180190022031c14053578cbe1b843c0534da51a4ccc3bf4f2b81da496c795485b863e0bec42d85b30b621e0299fc08b267d4d1e6d584b51b654cfe3608204a67b07dc7bdc30f1ef54cde0938c56908714cc2354209831a210a0d0c209034203ea998c6c50efd4cb60b3905aa657150c21781451c813cd61888f34a61b1b147bc53098aaa4d0a981cc53024e336297ed24502954be694693330f014bde39180c6a5d307dc7bc52e585f64322971c32d1f6e0a946de52e1833a085296ec6c50edd4b5e04a937c9f231e3437a8f90a5a7201c37d880b8fea20cc40552d1831a0bcc338480b83ee0a1c40541d185620742960c82504314ade1438218a55f03749be420d902619c410681a2a54b0c049e352a1850a11e294ec30105d14a5615882789f130a147c45291837a02127bcc2f51ef23e12941c7a91aa149f6328865f089922fe19580ed24b622fc3c2502d8e3640b2930d39f04cd49661438250917f194445f5257898218ba929c2f5104620ac04287c309f2099a7ccc09105ea492410a84f91f3149369318266a4930bd40488f7d04cd10f621e86c2a4830c4479a8705016a4c0a8d4c5430a8e3b2a0c0c62109ca060279ac5431e6906fe0df878c9f171bd47c540f1860203c28bed2571f09432629993b69f230b3c0fa8f909ef3025c7bc50918cd634d2816c4d9268540964088f9ea027195c3bf47d58e0a1f527e4c3050616385a7e3c0b101cd3f0e7d6807e9f831e8c75c4fbf9c2e1e7c70a4fbd8f5238527d6c5351f592f6e5ed8dba9f6f0a6414f8e5c9f6b0bec3c14fad8cba3eae370877e8fdb0c943f648fd8a6a4acc3c1864f0cba23f27d3c0970d8e08627cfc7a919b53e76371877e97b71ea46de46cb8f4636fa34dc32317b5082e68a8f211aa50686107820b0d360682104c2f30411089e99486cb044d3e6639882d29f2b126465f4f1b9e361fa27c9c2851c2d210e186866d0a86210a104c7e50fd6021440a82089f2309e409f81c884130b3c10481a08f731ee44154f8f86120cba36cc2010db210da7c6c16f21993e2e36287729f131f549cc832e8dcf1b9c3bb4f8585ea149c04b80f687a30c3c1e84f819ba2384c7bfc7a31c2d3df63f4873104293dee05b854504a24ba40814f79a4c6086236ac54b02051b3e9cf82448adf1b542b786ce9eeb0bbc0d144638d12118a7b7c0bd00813db63d18f029ed71e7c70b4f69800602727b1c2ff0bee1e1a7adc03704653d669668f14806b08dc01a82349e9717dc3c04f458a960c5c0814f4385fe1bc4299878691d30c5c4744f418f9e227a334cf410cd23742404c8091cfe13347474f418cd20a5472e47ff8ffe37441488c149e7f0c141974f3d816a02bc5d44f3b8b1e161c3994f39a5d2093278ac2331e2a04e279ac7050f19135e21a84d71e6714c41a9846a9e6302f405c801c9e5b0bfc98f4edf899a3b7a795c5352566193c45f4f29814a01020e3c141038d3c9624c8e409e471bf494a4f218f46353a78fc7f51e371f74073480d8646203278cca6f14e6007278bc32526613c5611985c1046d0fbe0fd83ee9e270634569488f911e2ed2788ccdd0f36336a43bc545096a21da787ce131e130df477945f7846a16f42fb45758aea0ba2783c6cb034d39d626c92489c2315540864df78e3a09ea684c61b0eed22f63a788bc98c71e7c6a84c258a4e024c266845897b71554060810c977b0c3418a8e1695a719bc2d24a938dfa10bc25980b70905294e36581a0838f20740e34a498b7216cc35a4171a04a404c0b8902c8c9b19fc3264275831a) (ReplayFast.packedGroup 6 0x160c005859503f60c648ec81cf04663c540d7866120f6448c1ef8a72a4274ddc08a519b811e466c04891fb13ad48262ab853324a9480e29a8f2c846f1b9417f82369bef07ec1928df6a3f70d041a386f10a6611c28eec1f705121bf47bd4661868a0d043309266a3b307ec1548236a38f07ec154831904ed46c651f807112e9466e0498aaca3330d141a083f2a32b024ca015191882628428c3c383124e280a421c34306820edc4215177861208728a8c34506824dba851c52927fd42862898568a11b2a8c508879f1539249e1a18341076d210e1c188430226280a421c38320de297c185879f14b614bc0c888430ad2270c523854d0aa2293c493852727fd42262978568a0df14bc43a506d8a5e411e2a6856895df411c51687a515dd411e3d6904690871b8c1a083471085411e3d08a3a87070e0c8234a97952e2a8c3d18a10a08f0d0c1a0906d208e41441c09058a0db0d0c1a0906d071a0e64901506d86860d0490483872431408630d83b4870740841a18341070521c61cf887087070e0c821838920890e0e1ca8383209d40861ce9020a0c718841dd461f86860d0430f50578fd222442284a7794ee29942108a9694ef104c20d8a7694f729ec2098a9ca097153c92a502186860d041d18391240140662a788ba91cf1794357933884cb20ec1cb88e684bb097413250178afa161c331460581262fc22dac5a30c09169e2d385b49ccf108420d8e669e7b107421184171d39269e545893700fa269a789c7850a5e0452746c52f1f6939fe38f84a0984713842b4460183d600e22e6c5cd0b421802025c04b08020d5a610c3dd084d2156025840110a916d601685b49007186c9dc4801a4d6158a34ec69d0cde19d474a469d9cf619b473b4619804e2002304cde5051a38aa2dbcd230cd6347a2dac3df25b5020603380808b371254927456f9d1a39dc2098e6c88570f642d386090855111e43c87cf048910fe18482ed03ee0cbc87088468423024c78d88d0837701f4789419185fe14bc98f412f863e1e5204cc0af258a0a1c78f405785fa0644350869080a3308430c80570b6a16c430a85b70c2e15fc3b1875b0bbe1d840978211087e411c8cc9213242e1a74012921522a202643fe92030d2a1a440dd81d300a2471a21fc7610bbe1d8c2bf86170c2a16c42da80570c3204bc10884470d4e41641c39219087e035c8b84447a0c60e1c911843f01ae45da108d1fb23ba40e434e838723fa02648f4412f9842186402b85b50b6218542db86170afe166c3b1875b0bbe1ce4097856f10060e0c2238c230422504404c90189847405c34e80992045111e82b869d013241ba108c033088e0844a0391509007177c3ad87630b3615fc30b85b70c2a16d402b8619184216c439c812f0ade1a9c822456f87220e74071869d23b202648f1412f825e0e7407191e0825f40f483690212096111c10880330ade200c0974c218c32015ca0285b50b6216dc3b1875b0ec204647ce93571f5a1dfc2978c211cfe3cf43d69089052e308a844cd9700e20d2c32190a29e7b3cf43d68daa9e7b0a5c09391910c861eb47524e7f9cfe1eb46644e7f9cfe1eb465a4e7f9cfe0a5c3d68c7a9cff0d2c20f91da984330846378c99193a3254261834b242e47741089198984330846ba8e311b13049c0d24c219842190c6b88e35024e108c02c4c2198420d2c6b88e35024e130c8d84c21a426466c2618f3c8c33015ca0286190b6216dc30b8c21181604649ab8fad1ade324c70f812700e2190c8464c2180ae18642d886170eb636243bf852f0f5a30826c4c7610eb61d8c30b85b70b6216d402b8d890f5a0a5c7ce93570efe14bc73f8cab1847049c6114d898f5a046445a8d88984746548c384472319015ea0286190b6a16c430a85b70c2e1d8c3ad876102323e749ab87811f5a1dfc29780571cb638dc6bd8c9f1c52305c726834b024e130c8cc405780ae308c6c58cad1cda0a5c09380712111015e02b8c47179630c462984c300e20d2c850405780ae0a5c1458dbb1ad21c74981c7a51b85015e02b83052826505ca0a9303098636b2a0bd195230e111c665821d1d4d504e8ee918d2826049c665834b196d504e6d6834b1b31015e02b91dd231a504c38e94170f4a4c0e9818dbaa82f3af41a58eeea82738141a58df080af015c70284c31c25015e3918057282650546da84b71b75505609393030986332a02bc2d505ae10fc02b8276a2fb45f41975413a30e0e0c8c45411a07a1a7481f540f82c640a280cd033070640d280bd01707064062a06c1e10331502e28a850b08d55026295860b08d54e3e9c78dbaa387470c810903d02c640ba8e1d1c302de05a48c151c3a32205948e14f69801e3da2a03c8030add50163ad85b10ba1500e07a940190fe158a2e8c2fb0f01119e2e884669073147c29c883926f94ffe133939f02954ff637293e4a7f7195c7ce4fc39f3a4ddc3278fc2a7f30bec3a553f786521e4a883c64f220d2b4e03e8ad2a7eb0bd407b5395862e041a9b1c6f90909218e43193629527151454947cd8f4a1f329abc30126ad13de18784f6a35314f48d4444b832e112a21ec2f52729080e101843c842f0bcc10b53f3a08e0e5c8304aa99552293c2578a46a7e317ac39b4aa9896e130c554415d823e05729f7c53d0a7e14e45d743658b7e0d929f6c30902954fae01482e2a7d3)) (q (ReplayFast.packedGroup 6 0x7b40f88626802716442c1801303e2198a009c13b124e48ac1a1921d068248341c285830036004c005801703c207b40ae813908fa255a09dc383124e1a3432086b5027625521c1c641124e044c1dd858b0b0607c431185d10ece296c1c18aa892ab25d451f864314ad249e1a183410772249c0f885910b06198c2c585d10ece07b431243fb87160e9482141598d1a0d0c1fd93dd02b23ee2346c9550776210c2b285670d1a495416d86af0f09266e217809306a21ada401c4ad0706200c2638a4692e7148c07c8a351416280c256893b144e285c4de91950c8e01c44b949919322299420e8a429323104c20b8a3e92d741e41ed90f892ab25ac3d28ab90d1a03e435781f103de07ac0f18a35141625544b9899b023245440c689bd0fd601c417b812713e125ae55c868d01f22a0457a8ae901f2160c00581f103de07ac51a896b0272264408c8059024e278a8b6c47927d92bd6357868c95d3104c5514ae39546278c29d8a2695af131c8ca4a3595ae28ec3ce8a3495af1e943d58af495733c54346cab90d1a2b5c2978ae305b61e1256bcae915ae1a328a8c3450682499c4b9824514152ae655c91350b22160c8cc8662a26b16442c190218a6a198a574c5910b1607843484ae38a5e412a56bc3bb066a2a7255cc5910b16076c348422785ee089a52fc643069d296e42183bb0706297c19a8a5a95531e8452b4a9d953a28b43d38a34953b1eb43d58ae894b7210c1dd838314ae1e9c52d4a7b81ba43fa19ac33506564dcc19a8811066a0cac2ab801b0026032c0864a7781220262527c4bb11cb106c3b0c523144d16563f987e708790d1e158936a866b23640f0831f01f2006c0099373018e293c2c5927f0b221a443c987970a0e0d1c2ca82050a26164400b833503ce5034174434781f2160c00d800b06820d1c15981ed03ce466409c8a7714f608e404e88e50ec213940b8813b12ad29ee1a183410eba1d6c1c183b702e2255a527c5910b161c7498c82af04fa074c34849c3a8023e1209dc343068204ec9c18385120b0e4c822413b86860d049008871243503e6482813b06860d0456b89c3149e0e0c78a902105e203e2527c9c3120a2b5c2ac834306822b8c2744a1f865a045246fc8d10126237a4e1c9051277006c0058341068e14cc371913481f32aa42918a4f1486291c51f85390826158c45687e701f23e148d886471385248625d87f127d9241609d832d0ab2045407689050a3a3c5429987ab14f62a7455c853b11630bc4263856310fe234230fc7e711a113be1959372827707c409d89210656155c08684ef146a006c0098fb689df13bc39c91870ab2187c9bb46d38f8222c42b1461f8da60102277c0ed241104ee277813b0ab24b3c8c384ad22a2141c2a98f2d09d513be2908f15141504ee8c3893b143e26f42c1800b095a4544283855309de187c4aa813b00b2049c83d8972a2a3284429d893b26ce266c528c7f1093113be2ac84ee943f03f45088a0322a2294450f8a17137a03f400d80130016031c0508095016243f2501c34306820e0c8108a02a2a303f41a1801b0026139426c8a03018e287c1b480b122d93c660b28058958b025404c4a278ac621fc21e47f18fe2158a4ebc31327fd24ee78a893a930b02d410849638522049c0fb9248927707c445949098122039a459d1911415198624c83c300fa104c95143bb8cc2289c1dd828312120a644b189d7259e22ca1ddcac50cc2289c49d800b0036005c00983bb1e2a3c64891821d130944d6967809b08e1448e18086590f012b163308a271276466c178800b0036005c00983bb1e2a3c6429480f70fce21241978661144e0a0c48486e5158a258a83dc301254d24ee49d83baa0c70c1c1974f158a6a4542659cf852586114a571c61b07712b76265806101d52b5e9b9832b14a30d0c00d8013068e0df42a9871b018a12aa4d5d3ed01623c7a49dc30706160c244d58ae3030624ea4fbc18d0b4b01f42d245c9882a4c8a1ddcad70cc2289c00d800b0f522b742e483bb158a4b3c04e45c995ae198451387a915ba1e8c5718a51158a1b9417f85c90f7627da562c01b0016026a2e4c661144e2b5c2e483050f522b74178919b1e5a1474556c3cd01ed172611f8ad70f522b742c88583050a17244eb81191e5a14d40f2866294a319845138ad70f462b8c3d48add0cc2289c8cd801b0026258c08a832b10223edc9b989f721ee02d45624963851a0a644fb89d703f608da1ddc661144e0bc414183bb055a27dc182832f10921f9c46891fb15590eee2ca85830b1616442eb86610776258c3b28a5124262b8a528c6610f46289a4b1c34306820e0c8318a508777160c2c5834306820eec3b683b70c4d0eee2ca85830b1616442eb919b06860d044b1912f226a0eec6598a51070e40021ddc34306820e0c1dd8a5092c716542c1858b0b22175c4b18343068217f452883bb19671984513828305e212b427284df155a0adc56282110f4602c4571881112752a3e32c93528cc316542c1858b0b2207c42eb81e1135619844eb919b0036002c54786910cde07b40f3896302762614093809b221d198633081ed12c5198633082b3259e058400d800b013a1b9408c8cb3047129ce18f93728cc34b3c00d800b013a0cdc56e82a702c2466c00d80130cc227dc087893b018a02bc87b4661a3363d3c1a0911905f2) (q (ReplayFast.packedGroup 6 0x44440088019018a247449b90f7063614f412581bf122125ee17a809103ee08647bc88231426491418e8807125d196e18182f50f46112418182f503ee02141e682f50122099c7c280f30a3a14a40ce90c90f0a299c4bd865b155d32ce2a9902c95eb1c6c8944243850e0a344dc4213850e1bac148828d129e07b44dc420f8012004400c80ed0dd6026c57a80c51966083c48a80af1ec23d2406e8f0c841f006400880ed15ea031408f811d041e3e0c7b98f611e9e092c1098fa31f421d7406a8f9a841f047c08e8d1d041e3d7c1218f709a3b3d341218f489967006400880ed15ea031400486eb013626d40488f4f1e92035c7854af585c203b408f80110032048c57a46eb80120064091811d046a08cc375809c9897153c9b34bf98a7e152c2a48ed695eb09dc97b827895df07dc92c4ae98e321c4c30c8f9c95c70a1499e4abf8c962afc3cb85070a221e1416c863e957f0b5416f87850a1618fa55cc44d0cf12ace3948a1695530a149744aa3882a103254ec2ed052e0cba0a6c14d252d2a5e54b900b22be037487e4a97952e3ff406b911c952f034c068903691db12cc4764a858fe62a063f388d293c7278c3f24a6b832e441a521c30b060e386c5218d0488f311e424c4a6589920d2c292845894b7249c3ca4a578d8e114a523c7290e4a04b2521c10f1ba604447098a430f564ddc706871b1c31290e1948dfb0a82290c70981110a9e2d943ca80b106124fb437a87f510ee49a47028a03095a138424283691bc5290e29187ab1c32290c21e88d31ad24b3c7024a43897637ec2a089f90fca1f9c92288ad27da158c5b2841326ee4b2c6f887131f5a118a51fc299142128ee9be8261029528d626682a5042128b623793bd08d5285e2a9879094230c24505cf1f0205280e295887493e30bfc3c149e3a48a12624dec54f0a5e1e5449387969323149c04b8cb290ef02c443b426191221fd20dbc39904c106be0d781b705d125d629594090ad2143c9de846e92e7153c34949578f06141c286879524b601fa4aac6e51e9524ee18092a526ae1e14328812c924f17943c2863502e923f638e80cc918b18d42f3812c91670fd409e8058910b139c30d876e90ab43247ce82d705aa4ab43c986830c31210e2178539090120fe29f901f0ac520ee2df87868017002c7e1480380164f1a3e9c00b26f51f2e005927c8e17002c79846cd801623f2231c00b08c516ae00585aa809b002c026444d8016113203fc00b00fd1afe00593ba8063002c018436b80160daa1d6c00b0759073600581cc8c4f002c9c9461980164e322e7c00b274516d600593888b33002c96343eb80164bfa1abc00b25dd09fe00592be844b002c1f5417580164ac2096c00b0b310076005801c808b07bc0f181eb0d3248a402292350d6648cc0968357236600e490a906521560e5c0b6817523a247f40e280a30076489491c92370e7a1732096d065246648a487790ab074a465c3e587c904fe49bc96c88c51076215490a9225007207148d991d10b9e16d2022d22903de07ac877804520ca08948d9802521560f74033812c8b4f154c38d8790844b00e490a90ab0732169c3859196825b067c3e9812c808b190491481ef03c607ac30c923320ca01140e291d102ca05a48d991fd24ba00ec11287808c3348a41ab91b300724854832839702da18648e88853038a4b6442a922486af05cc8324045a44a01141c686b3246a1a6431390ef21563084010835707ba019c44292150d9a00e4039819f23651a361c5883f10a9189e31390ef08024892313c3ff0806439a302c8f504f6055a2dbcc7700e2364a130c2610e16467a2d7d2d11091168634e85b71a39162e04980f48b0718ac2ef80510c4d123e247829f05323062247cbe9054a2fe21ddc0910c090d0e1a18c450976310a1a1c4c7096a312a07cd3cf01f1001e003932486830d0471d87ab1d7d0d063ce87a51c710cd679e8e671cd905661e7841d0826399c73b40f99c9612d4729404b898e333a019c16d05cd006e08b85af00661afa009c89110e5002e005893b003604441dd80130b05006e00d804b0776210c2b38565091d012e00983348037002c009801b022a004c27185670aca49540ac908c8037004c42181148017006c1dd858b001603e40098a110f4a2a8a005c01b0776162c29d80131e2a012c2c58f150016141c00d83bb14d603e400985830f4a3cb44018a8108262b8a005c01b077614ec2c580f90026002c28e8f150682160c3d2880315021684209940124850d062c58f1500360eec29d8013009722cc4b9401b9086159c2b2800ba4aa006c005809d0b161a641a1834102b22a140498f371eaa3d4c7ab804b1e4d123e346848e8b171a342c589271086159c2b2848f891e412a493c58b00260eec19ac3350b05162e00d800b124e210c2b38565013a162c4aa85a101261e8c559495580260d0c4aa92551eaa3d5c1ff8a9692ab1a344aa458b8036002c04e80130d1a285c2c5809312ab3d7492a492780262bbc1dd45a181262afa2c8c54f0f2109962d082648b17004c5168a3b0cd628422c1ca9d01f228d223ec3250f2d004e0f38012870b155c95c413b863204ea1c1c2a9252d0d1604780f682bb0bdc468413b8552422a09cc3170295005e18f87928027004c0f8834506820fcc89a83f48027044c1dd89271322249c2c585830026) (ReplayFast.packedGroup 6 0x16342c28597129e175c5114945926628a451187a7146124be4a2892e92d3251408c8968928b25144f649df9e1a257a4d9ca0712de3f0c4cb8951137209140c6812714a525a64d98ad90f4a25a453e898d13be2b7e14b821c95b3257c4e982971301175e56f87a30bad24ce49985930b1a16142cb85d70f522b627d1c0a11ffa2b947d18af09ffb28a44a88a371f47008c7d18f0a94df25244ac894b0da225424c0c981043a29ba368c0710da20912785c1610b1a161408f811d0c4a3c2a7fdc2bf02e13fe6183830912213f0e4b78071140d3ee62a684dd11753ede7db80409f470c9492d4c238a56308a7d0c2fd11713e6e17d86cc847b14d43c34087a5be4d543c84065810e019411e4f898a224b227c1c5330dc63e74329864b0f061dbc16b860d086e04b2373c0510dcd2ba629985b38b6616c43bf41bf837e09ea42acae90dc621527bdc40318513dce2a19362849f0c341274843895e210a476c30f11d90cd60ac83348b17149c2c54871872e21c2375c2ff0dd5084e2998212841f0b6c107438386320e0a6fbc2ad1bed3dc62a5939488db0c5498e420d85e608320d0c2f703410b0e186846c807b0b0c01e420985e608227b0c2ed1f113d7e18792d29e470a547914f5d852a495a7aac283230122fe18088be9ea7154c9548a6b148d3d3e2a98a470f293d363d3879d18b53d2e62c87a118b93d262a98f3d85f60c7c52dca5b25713cde0e2827c9e630c249da4f2f823e4d8251bca370f3628c2793c30925420f4278fc28504393c663588796929f253c51b87a11451236e08f811d1faa236c02c4f158662008c92d4f0d8f4a25a2785c2bd02e13296050852f0b0a165c32b824307ea32943bf49b386160c1c4d94af192ce1ea44b24aeb86420a02050c19101410c76076831c95cb2bac3cf87a315c92bae57587a915e139d608f811d1fde436c0b290d09cdb473478c905e9ccf265c514891d141a288c03e866f083643aa68ec2f10a5203da57ac28d04392b3e9a885688d1b10043464acb861245b255dc09314752ad611d876b04652abe2178990829b0aac0a645a58cca1692552c52b09aa21d24f6c9ed15b125163d58944925f24bc5184a678a7e4b12476c0b711d9292e178821d065e21243f388d3155e1d2c5334a3f85060aac37889e5142627fe057821093db1e7c56f49cf8a6a404a4e5c307043926fe2a684d50ad126d64238849248a1f9c9f688d315962ad41bdc4d506f5264e057895c92f713044d5495d899a08424a7c7ad0f4a2baa4a2c7a515e124ce3d587ad15c924be511879d146d19ee1cb867a863b0c74491c2fb24b524668a3878b228919c62c9858d0f2a19c43c847118e0a3dea36ac70515dd19c6194869086f714ac82341238a9e042629584e30ad10316164832e8143031427184dd09ce04242568671002216341bd858500124bec00c80a10126048a338c9bf14960254089811113fe248c32dc2991355048e091865b22660e64895465b870e0e3489641239ff63fe41c08ffc8213031427184dd021204444974109954a272c25685450162044c5098091147d031606280090032026c32d81090ce2044c5098109061214bc2b4906f0a9a2a949ff81230a52090c53346718ce212d417a88d10fce2124089852f0ad241bc2a68acf14360c5c14c832e8ce314bc0899047012e047c889811d22120bd407e80110032031c87f80b1015e286c4f68299223e237c158816512b9042629781088cb70064004809b018a044432d82f50a5e0244338892f02131b8c08446718a5e411c08f80110032047449980c7096a447c884911321fe237c05a816512320ac4485465b82220a64089891c848f132c46f42438a5e22ec32b9314837f02947a241bda7822792091cabb0f462aba062c1bf037a0a0c08f8123018a1c8c13c880d048e2452062c283136a031417d8242848f06fc0de828305aa0c0c33887e5248a196c08f88fd269e277c05286d4837b273c08881bd139606fc1418915048e19c43f2924507a226d447e813913bd19c60de89cb037e0a0c090812306360ba446989b90632196e06289b4863714bc850424785aa0bac17d89b90612091c125c61f0fe5091e2a2811f02460f440818711136906f60048019013606f20dfc52f001200642b4850f037e272c3719300837f044448a906d139e1514058906f13be0c5c08187f50fba006400880c7023e047425a81bf10ee45648a980e90e0a05944da82b1129d084e3718e74837f273c2978011003215a42a88915018e12d40589160837b14bc37184e30213182c23740c5841e496c06281bd0dd606fc4dc82130032002404d832b13be1de41938993060a0bc408f81092192272c04988d3222243dc85887e5048e4a42062c6eb037a06fc10980190012026c00880c5122a02bc87b8093022a272c271916101be40220dfc20f0662496a0dec121041e048c00c80090dd6026c109809105d2047c88882f503ee00440df831b037a031487b80af016a092c4a28af5126506f6181811f22223d44193832b136642c40de86711e5d0c6e18d831d065628da18dc0110032031487b80af128a0c7c48e41bf8426006400486eb013602447a8811d220a047c8888121041e048c174865b06060bd40fb90c912f61b143c1851d0a5e099c3f2924511f61c240428807037e0c741938997037a42c20dfc303023e)))) (q (q (ReplayFast.packedGroup 6 0x240f7801103e22544015895f0f56259c00c89de805700240f781f1002225440f1894b060e07ac4a4811101423c4c17f8967054a329410e8958802300240f5802b12f2004408f8043037a01cc2b690d90d62100c8eb4043801207ac0f1802b12da25e408f86b30d5e048408e81c30cea263402192cb00fa2432021c00903d600ac4bc86af02420474359811f008605cc86b41c3a06205cc8ea411d823e047402c90c108064612090c0090d5e1acc0f581e3005625b408e81210856070c02c81c7236d04860218009023a06f40b681650d664332021c0110012047c08e8fed1fbe3f8435986af085500ae004802b0d660a8a015c043002200240f8811f023a06f48c181272396044409091c321b21ac401591d7125e100c08c89c6837b004400480730d6215b42c281651fda06f48354585823e04748c190cf037a46e22b6c11f023a472c02c816520b910ae0b3856c8087002402181210547195c00481eb02421abc00881f103c6047c215858502e6059c7e78fe120620a8c8144585885600240f581210d5e00440f881e3023e15b486b91d521260a8c8e4456d82ca41a482d81bd1fd510ae00481210d5e004408e80590856071c8db81bd219910ae00481eb03e2078c08f811d2182461484382a388063f0c4d086d114c1071e08e816d1fbe06f48114121802201ce08f811d236a01cc8e9816520cd01ce0b98167205d010e00481e30d660044021802303e207ac2c2811f0242165c08e91c3050601cc215925b0f0a1e04181852f0a661da449786f31172071c177832f1302211c29f87ab248a0a8a215c07300121ac435981f103d607bc0f182d505d60bfc4d9842b01421d8c3c98968885700240f881ef057d0a8e0828a9900fa26ba039c0090d621acc0f885350e961c1c3bf82d505fe1e5c3b48ca5125d0126093821a808700240f8891d00860a0c151829712821bac48a40438012078c488818d03e224741778ff900221b4419789291092204c0d181270c922452008c00903e2078c2c9858d023e047432080110d6a3d540b886650d2e00ac02180730092247448882f11ff208740c6832f1252211c9598707139e206416a82ff03961e5465289a70ebe1eac4a040738c82047408f80111eaa05c400481e30b26163435a86970056010c33281f1141a26841788ff9031a08741978a61108e4acc38389cf10320b5417f81cb0f2a32944d3875f0f562a62024c641023a047c0088f5502e200240f185930b1a1ad434b802b008619940f8854913ee265c1788ff9043a0cbc4cf884725661c1c4e7924505aa0bfc0828795194a269c3af87ab135d010e00481f103d6078c4b7897912da24341788ff908f100ae00481f103de04449bb804100321c3a008c009023e047435880431cda002435880431cea1a6408f8011005642540b28fda8057019c1ee819f005615b403987b51199004600486b1008639d40f786990b1a161408f8011023a423c8c2902302d200848c98049234249ec314837f075e0114215919c80930124200838d0bb6242a021c0090d621a6408f811d0ce2236c2eb8fdf218241cc02180210baa05a486188e1218e20841c6890b91d63082470c00903de1a642c685850022047493d862906fe0ebc86590c50857158421545d780121ac433888db0c8207ac2c6811f0022242c83a85d707ba067c1ff897721a623841fa490b80121ac433888db0c8207ac0f7816302ca3f8c7e583dd033e25dc4bc853507ea0ffc3bf901b1fc9236e08f811d00b23f9c0b290d48ce300240f581e3023a19c402c88db033e25e44b6807d0cea2434965898c8ce3190400481f1023e047420181bd141a175c84383dd14c24acc38382d505fe1e5c6528a9f0f4a2a2a2ebc00903e228340f189a1060e07ac4bc811f024e067c4e38fcf05fe05bc3a5821d14c10c7617f86f2838f00240f881eb03c628344cb896f13ca063403e8313038e126212dc8bb0a5a4c52107c1f1022906f600481e30806070c4d0417b8dc6135a067d193207e05948e24009819e096c0de8009146e28a2004c009002207840f681e7063a0bec4918f1512b625244b2890b037605ea0dec0cf037a0cdc107892284b70cb457281bd8142175a067c5930b1a253c338869103ba0ca406781bd04b6028400cc01100323edc08a425b9e162bc20dec58d0b0a047c090811d037a24cc312825b15e1033e2c9858d0ce21a4419481dd129e161408f8121023a254406781bd128a189412dc0cd02e23d1c12d82ff057d06f61be871d10223cba067c5930b1a19c43488329129e076c4b781dd12a2004400c8f0b26e63edc48e89e5141a16340088019023a49e450d80cf037a02dc3f987e7048a281c29a8937024e26e49678f2d142623b4518493780b2453c20090b88ce3253c08f8121259619c4283854f0aa6251498c8f2d127a24dc733832903b124de3d6893713e62b044c389d2927b28a456389d913f224f44c3c2ed1e4d19c6965894f0b26161408f811d0ce21e5c16a8303064a27b40f28987031626d44a2875b0f0240843c149b58b1a16142cb80a120de1ccc26d8622930f07944a7858d0b2e0a0c08a80a10a5e41bc3998783057212b41bd8a23136a292c4c34a23923a25bc17b8a3e936b0bc43d4832f136a25024f6c79705aa253c7d192cb0229253e2c9858d03c21a4495c851312470cc449145d78b26) (q (ReplayFast.packedGroup 6 0x29b245dc8bb14f12146428906f118523864b78924918721441e78821121e2384461836106f6251c579891d15a12386461890f10a20f3c410879f06c223844a143618a5615a428786e31f3a50241b0846e9187243c29588511185244e25f84d31599243e088890f0ef20c2c489891b1262152c19f833d0a521adc49187e501aa347248dc82112d2152c48d49698996249248dc2f10a4a1de419f833d0d6e1f944684913923625e4487893d1262152c3bc833f067a14a435b87e5048a4b9c4be490f957a24f441084cb14b921464c08851121e2b44256895112d1243e4c084ad065a0ce419e854f133a4b9c4898111121e14a403882450fd61d341f486411e2622d416a875d0f29244e4ce92e70a9e4d9c4c084ad104213b4088890f1226269c4b6892492270c1c1848912921f25fc4a8890e934f4b3c2948339067a01c412287eb0e9a0f8c2088a8913924ffc49649a1860e256a4cfc765234d267648d84ad1302265e564898d8222254449f498189aa12b448d897909aa13744288981095a24f24c0cabd156e0df415289eb060a4b9c10e897c92ef0d748bd85bf0efd1af635e845090a321443cf8977130213743bc833f067a14a412287e502221adc2a189349303138c256891b12f24b9c088890e92f324f455849778222250a428c779095a152c3cf885112ee138c26a8951159925de2568ab712a213745534851867e0cf429286b7111a21424b7c99d081629024b6c4ad104224f44a88a4509aa29324a8c54510064ad49f6492988124a2c962491b9252246c4a849698222251a48dc11112352596088892492371ea44a1819111fa245c48d830512cd24a63d487a3061224a4579819112ce2782494c5290f520c24494896512d225b40c882ff110a26c24b6c821067e26544e089dd065223f49b988a3136e274437a80af097e05424b4c30912cf14a44ad49658612102c4ad8a9b032227224adc2f105320f34133440b80fa102a494c821083e1054520492785c20b6c2c2488586521612410c929110a249c410895182221e8c4a34929822225448374885822224a42a78927104224fc6118931110a250c4ad893512bf12cc49e495b89b641ba442c8210a9e308c4988527124e0ce419f88d3127a024c3f484b5112224d44428456925320844948111125924a64938821067e0cf4088893f128e4b9c3bc8547121e1e7c4a18959125224aa4acc4e7048525464108927095a13844a7c93d1261252e3a5893e92933cb448b833f0cae4fec3bf89310d8a26424a2c93d156d25063638990927b0ce419f893b8a4e024c82b88d2926f1d9444b8480924f044c49349338e9a0fa2493c821121b044448f48b9911a113a410c92711722084837890c924f2084837892688170cec19e854908160412493c309117214bc41089270296411c5684927917214bc41087f30fce234c55e8569259e3e244f08a7f0122347245cc8b90a4e2084089852f0ad21534493831712661fd493489370a960cfc19d8a6d141229a4058891d0f46121c53c8a750dea18a249bc8210a5e15a47c48821022628543d18243156124ce49b893291732084089852f0ad21534493854b062e1de419f833d0a0a1f4449988b9126f052c7c48aa691731de419f833d0a9614143e886b70fca0c5c29785690a9a052c45c4933829629b2497c1131439249e41088e18a5e15a42a6854b062e1de419c833f067a14a449386b712463cb417f92cf111a02c43c18aa711c22b32494c52911520912493c54b062e1de419f833d0a521adc49187e50162099c4e84923867e0cf428287d1020524762a293ed09821fd49348802922b0cfc19e854509821a7c44b880292231cb49a148858d8a1c6c442490d822628e246dc33f067602dc240889f0fa20f42462c6f5019920862568339067e23140af88db0a4e2082485c303029523863628c2491b7136c27088c502be236c25685451006227c3e893ed016228540398f451579236e553852710a123363d18ac8918b138426d84ad112e231427988030a4e2a9a462c4e109b623142a485451511231644b84ad067e0cf44018aa710a2223444986b70f9e1de456880731173234c50e4855864a1612428c4ad06720cfc410c09308a1200e19f833b016212023f7c2f925e5115622a84f508b11f8e17f86e50f751f4e3f1848e8f97137482347b584ce21445774765867a0cfc34f476389ea13cc37c847e8ea3193c015470f8a5e1dac3b2878305aa228a385c287051a35f230cc31f05f614d430c416382c640e40b2918c82c7058c0b4901c8dd745fc0b791be8d9b00dc813469782222e12338c09101263612004c0091f3518a60048f828c4f002442a46198012296a2edc0091e79175e0048f488bab00247a745cf80123d4a2dac0091571166600488c48b2f002452345938012249a2c6c0091275161600489bc80170024005456d8012200a1aac00906a9118e00487d2889b00243e5442b80121c2a1d6c0090d990dae0048462809b002402642a38012113213fc0090ea101fe004807e844b00241b541cd80120eb20e3c009039906f6004862682eb002430c412d8012173a090c0090b69047e0048598823b00243f740a1801209fa039c0090449010e004817480570024096401d8012007200cc2d70efa1b0a008c67513ed002600c8641001207bc0f8801103c607ac32b8a6e8033) (ReplayFast.packedGroup 6 0x1a0c497427f8f2e220c16a827f0a3618dc3c2422187521cb44fa871b15b61ca419c833d13a62aac29389df0442165c14489d505fe229c090859313061e0429a82f70c8229c403883e911ee21e2144c52705ea07dc3638289012e1f144de422187522aac29389f515b608844ea837183ee0a248764221875219fc34489a9151a2b5431e86350f1e0ce419e82ff0b261e04959850d14e20ba420a81b913060bdc038864307c60dc499441b9844206e24efc3a913a62aac1d485532572289439689f50e362b6c39287290f521e5c56a82d502ea2afc3c085970d8a1bbc55489d493a71c94394853313a605d43bf80a113b319fc55f49d38752154c4018a250e3624bc56d49c78cbe1e1a4b0c329014a0c241d49373158602dc4fa871d1bee0d1c4ea8a9d12c127063378313269126f619c833f012e115a207d28b081d26e605b83d1256a121a300c60102e126d637a812e928b1e944a249b3898e28524d7c4c709762a9a4d3ca89095e2a0a4d2c4bb1511267e2cb85d5142e0ca42f38690933b28cc2628a14932f0d4ca0583f2931b131c2688ab69303131c25d8abd14e62a9a4bcc4bb126925be1959373151125b624c899892d325a456684c5154d25a625c84af156d259649a84af1261254e50e84af142925263ce87a115cd251e19c833f0a3e11424a2c7a1145524de2a38a8c925f1ea456a492986d626c454d841b1185248e3418ab2923719944408a0e922714ec20986d2921b2a54477c33b067a22a629d8408913f154c30c489b8d06169a44cc4131185220619d833d08361022258c4b10f5a1eac573482186720cfc19e851f0d791b4e19d833d0da61022128c74b15cd00f601e8250900714cc2ed47498aae18622f9caed0f4e2bca258ca330f4e28aa23fc41b141d11e61d48939082624b21d5c8950dea4e9a017c141005d0ea608983a880270ce419f833d00250ea61d483ab08f228744108a0109620ce419f8527012611444468893248a1f3c23f8a3902ba03dc4b882c10a5e22fc0a5891e88ff0cfc19e87790a861ada1d4c479022624341d58479022628742a285f31472208450084bf1006226c44f87490fa2052c962831313ce266447e8c4b146628ac1d48a0e83570cfc19d833d0a8210240d5847e90d30cfc19d899e8c2319d43c645f3822617cc23c8a33142a24341d58479143a150c19e833f0ef2184450485290d3e1fcc09c4611875611e450e85431042280419d833d0222247c18b93fb1456283c3358419081222043e8814a8be711e4434889902262854504890d0a860cfc19d86f908f2208450084bd08fe22544779269120214ac18b878d0f3619949678a2b13761d2c32b82d90efe1ad488386c50be602843ac8611053a254a44cc3ab08f224ba434c52902260eac23c88211402287425e8779067e0cec19e85430df222621d5c1130755004e29283e3002611421d5c869075611e426a8a15104228042568339067e149c049845111261f3c0ae897125ce03c4515841f141121a623c8a0f08f2243423c85490756135450a84dd146612b44108a010a9a230c4cc88691456312c9738a3912e21de4435c33f067a149c454815c90d3152419d833d075221a4922887b258a10244f386650cd61fb451c43ab88f20cec19e8113075628e44358111123e283c2a488c313320df49af89e70cca24a2487d28b0811230e189840a90d7044c23c83ab147221ac80c8a0890d7044c23c88211402104450743ab88f220840898a01067e0cf43bc88c314120eac20f8a2b0222247c294854b0d6e1f9412292e712e10eae0898479118628243bc882114020ce419f833b067a044448f85290a961a7c35b886b0fca09144b881e512a601841d584cb09a6285451988cd8a561f2a461c52d208d22ee1e4802a90a30cfc19d89368993248c081447991761ea4410885108f228f429688bb14aa132425688c309aa293448e896491870cfc522865725661dfc17f86c513222702264c8bb08f220844288a3d20321e7c52e4479822211e445d8851067e24ac264879f128e40643a589cf095a0b6417f849d0d8a193448b86830142264449844c988f222ec3d4893e88f311e445d84d312a224f4544837b150511e623c84d3117511e626488bb127a11e446187a9132d230e264893d08f2230a1d4c339067617e420c83a8918722ec1bd87a9156111e6178854911760cec19e88c31292312c4668479154a268c24c807d0fee1f042078665093a1d2a466c91d117511e618489a5054a11e2461c79f1175132645d88c3099224f2461c8511176230c534852b10ea1e7c53f48c3895a214453484d5119922ee45d84ad1186208452c81111286243c1bd894491772144461882114b204444a1890f0a9a22ea487cacd12262542461c1111236243c43a88c2921f2144295852d121e24f4534491b895a13742718925129d230e4618111104229744b484cb097e246a4b4c947127a25264a8891b957a0dec56848cd92a229b2461c8510222230c466892b12a224f4536837b14d12336461852d123623343e5892592a224f455348cd9236230c1bd895127f6233248dc52d118604447dc89350f4625244c648c390a2230c487c8210a5614b451e84cb14d1230e2569047095a1e2442888211186090c48d890e92474ad424042258dae089248dc4bf119a2b42487ca550f462972461ca3d097e))) (q (ReplayFast.packedGroup 6 0x15dc23380c50a460cfc19d85710ac61bd44558017025e21ec44a86650a1e141c44084810b8602944f4892526a63ed4157803104f915e62bb8467018a148c50e891f08fe15e446d856313ce22ac98c887b123515e650e84bb018915de23380c50a460ce419e93770dea043c50e847f0ae2254c2998f9d001622fc3208a0912e2111e22383e088ff11fc0624571818a148c19f833b10024e9a233c4670189121e53984ef123d01460d580c500a2119e29c853f0a7625bc48f8a73126901462438933047e06ac028857708ce0b340d58a730c4e238450a44678e7206ac3c48933090e08fc02887b1120e233c06285c30ae2119c48f92e51132259449883ab122d15c650e85710fe64b9444c87e7126d119e062857911b60f4449c85610fee230c3e0846711dd170e0628a0f151224b446d92e5134d15de0628523067e0cf428287d10aee29cc9b9891f141e0ca44b64577818a148c19e833f0a0a1f442b883d1018a148c4bc80b510a115c6962893480a31e2439c84ef26ee060c026863300a2243c2b88577021e28722bbc0c50a461d9443e92cb0cca4ddc37a88690ac223bc4d24571867215dc2b8833b0f6249d44608fa51f66170c3018f8702ce3dda487d2ab0081121e49981ab018a148c19f833b067a28ac5398ac90a72243c37a80b5090e225c97287e70d3e2ac416388d09273031429c833f067626e2487c0c5035628ac5398ac90a7224cc19d833d26ee005c49f866511b60f4454a8561121d24ce0d58932926f2a9c7c289d09267031449989e713f629cc972889913de27ac4db84af0755103e24c807d081d24ce38e931b06fa031419f87e3125e2b2451589db1f6a4b943628ab1095e2642497c71d1e2e143c492931b26321a0c33f81751f5600aa492c201279906ae06287ad0f4a06aa48ec71f0ee523869b9832905aa13bc38d80c50a4622643a5891d07563e14256856109861fa447088910c364b744de491d818a272448b8995138a104c20548f7954e0eac4e848999e5a046417f86e50a12141c329864b12ae01fc16e86c30f221a0c0ba47c58e963eb432b82d505b21c1c326807f0f290eae0628f85012e1fa444889468753263c0388879048906ae1d487c503560eac062852306720cf457685331f3a4b3c9fd907b0c82278453f898f087a01c443cc9330fd50eae062833f0676189c9678ac913b612ec4a8843d127e1f941d5937683570ea40628abd156226bc5538925129e4ddc965804d0dea19945418fad0356104c53447c5818a1f149b984ef05aa0ca48648ab11262268c3a58a83113229a23e2cabd15da176e7ce84d908eb18a4329864b07d31c7c38a802a87530314263893c8443023c10940c58bb60ea43e28adb08ea28940628ae10ef20ce419f833d0f462b541108a710a521adc3f2886f111a21e44ea81190c8e19044c1807107d121e629483a910f2260c83d91230a661b144de8aaa90f314a41d48339067a01c494983e9155621ae3208f9c84430ea40628ae108ea28943d18ad50bb61f1456d8779067e0cf49fd85350cae2aac796877f0a4e275436286b704411f161d48475144a03143cf8ae088eb0ea40628ae10ef20cfc19e8a8d0a8e11d453885290a0a1f440878939093207844d4447587524fe456a83a9018a2b8423a8aab25ca1e6c56d45db8752031449b8ae088eb0ea40628ae10ef2043c49c854b10d6176a110c88d137903161d480c51556088456184b508e91e3e043817088eb0ea423a8a25018a2aac2938339067e024c22888930f9e05742edc1e7130511d61d48221158611d449c85db123a2b6a2edc3a908ea24e41848221158615140628aab0bb627d43f189d5151a3e143f287e7248a2124081849912c226a22edc3a904422b0c23a89390a8a031455584b511b511d61d4847515b620449bb89f50e261c64182878f14e2176c026817526ae04644c18f1f13a9176e1d48a8d259619949bb8ad5082a176a3c7c3a908ea2b6c40889f525964ddc0628aab0a6a3eb4796807f13aa18d49988aa88bb70ea41108ac3151a1bd40628aab096a06aa23ac3a9018a2aac110895f158510de80b9338818b0ea40628adb0c4e2b549728a2521920c044c182d50dc60b5c95685331e5a27547ce8221158610dc49c8309130e27d438e9319151a06ec4d483e306d629c42dc8283043910de1d480c515b64b9451290c90602260c2998f2d13aa002c4088a7113ea0c1478f40c5875214cc06286c5086e24e4195855707523ed451287a9117e1dfc3cb8ad51306190432b868714e21b444d44437875208845618533018a1b147da891d14490f8e29987830efe0b5c32e864f054616d421b836a818b0ea4299822115860cfc19d8a8d0a82031451285db0aae4b3c49c89d501621304048829f090211d407340c587520a9454692cf13aa0bc41d4822115862474260809112720f8c4118847018a08621f1c541067e0cec44a8f2909010b864de88930f9e3e12144c43b03fd0886110855307521e5450b937705aa0c7c1948939144a26a41f182890c6a19fc9598ad5151a0b8453843e387524ddc49c87830a6a29c43c083a90c821b444c1912315aa2a34170c41511850a261d482e1155608842a98795063e28941be89f5142e1b1455489d50dca04841448ada85c30ea411085530f2a0c7c51282e105aa285c86484350a662b6c9cb84630513) (q (ReplayFast.packedGroup 6 0x4ce46928057023207ec79d40518aa610d4299877f0f0a1bb416a82db0baa4e5c3cb4043860203c41ae917b0b7e1e02018c7230275004e0628523067a0cfc01881ab00262bcc29e87790d6e223411c87cf00a2118c9fc8a79067209144c58a8f224614cc3628ab7131a113a009c1ab0086199402882fb002600c40628523063e04bc57382510d0619fc53c82e10baa2a6c4b48912825f014418f81ab0086004c01880c50676250c29f89290b12163c17085d5156e25a4566812f11b63ed44fe82a326350cee02881ab0086199401880c50a46155c3a4880314f2111c21083f1153506ae062879d0086199402885230356118c9fc8a7f07524d4c299840f12262a820d5c051021e06ac028831f018a1e9c021866505f6004c0188523127e252c341867f12560b842ea892d08f225a41f841ab80a20c7c06287a700861994009833b0baa19fc3448a95035626b219dc0c50a7e1e9c021866500a200c4291833b15924fe4341867f14da0b84544841312d21b4a19dc0c50a46245406284b9059a02c4062853f067e0cec26440438026014401880c507c2010c231831f070a005c2ea85b50dea0eac3d3893f159224e44fd43ab92862b3449c89fc8087014401880c527f20eac95c8507151e4d4c320804314f22a6c1a7898a808701441d5801707c20bec95c8507008617ac2ef93530c822a3c37a853700260c7c2ea93f9018a148c19d844d097221a47d98755066e3e5a226c0c512fe29b41a78a88875701449fc80c5089a1e7453f83a90ba24d4c3628533081e0eaa226c03115e608e43e7805127f200c453c824503d2262a1d5c1e907550ea6062852306720cf4320865907510f860288031018a0f8423192b9002e141c2a98f3b26a61134320864f08ce1e9c53c8a9b14be262a233c0c514ea2a541a7898888c7118c01885f30189118e018894901890f862c3858f00a203149fc8175157e17449a986c50a1614cc31f8195088e0eac29e83e0888f00c44c680c4881f03143ce84c515790f8601880c50a460ce419f833d07561de43ce86b711722ada1d5c0c50a460ce419f8a7f157a263c22792c3048906ae062853b06760cf42074013818a004c26881aa85c30bec23141ab818a004c2b0857f0afa0144018852306720cf417d8463156e04bc2e886410cbe19744c5844714f104be06285230d8a048417089dc8027004c0d5857f0afa0144062852305f6194c097846326a61b14090850707c21e741d58abd25722a0c33283f18a761b4a1d5c0c50f3a01442918339067e0cec19e844f111a21ec1d589e12572272433288a887c300c41f88ab6802715fc2be805100620bec23183e1156e004c2e8812107e30eac4ee40138afe15f402882fb08c600c41f08ab70356197c32e898b14f201c4049801287c301440d580c50a460ce419e879d0f4e2bb41f884671f6a1744283864125720f84332886f10f62432233c57f0afa014417d8463018a1e9c55881210756276a0d5c46700a200c406282fb08fe2b9c21081ab14f111fe233847f018a1e9c54a447f818a106c20983f108cf07c402843f180a229d417d81ab8a6a19743c2412f8ca61742028c031018a12c4028812f14661e7451c8a0f0a7606ac3cb92cb0f262afc2a9891f0dea287425c85711272104c4f38a09054629244e741ab825e00c406284b114661e7451c8a0f0d0619fc0d585330142102c83d89cf0c8225c41a78a08835700c406284b1025e19945078a15133a031429d852307561b4c4dd841305fe1d2c504412f806203142588523067e0cec19e87ab0f4a2bcc54d853b025e15840d586650d0e10244d8887d11861a7c1f88942881714cc050877e87e34ddc06285610676243c7d741ab818a04bc2b080310f5612c43d28af315364b2c4a188c303c626c2097c0c500621eac02887a515e62a6c29d8523025e1b4c33287970f26154c37a8571159904be01880c50f56014425887a515e62a6c19f8413082e29e452c874b139e195c16c82ff0d8a19344ee8991156e0fc405085110d061e5a028c031018a12c434c82d500a21eac3d28af304a20cac1948a79128626c40978413153504be01880c50f56230c54d405185aa00c406284b114661e7451c832b0652247c4cc80c50e9628240288413141d01464618a0e80630144018812f0fd21f3c448823925ca2af40628981035508e60628523067e0cf43bc853d0a0904be02892e500620314291812f157a1e8455893f914d209144be864704ce2732097c051006203142918339067a3e1409789e102320acc79686e50c8214d453f8245131e19649ab865115da10841f08873112206ac25684af0ee60fa456841ab818a024c4a3412f818a131c062853d0ef208e2028c03103560314291833f067a28e43bc853d128a1adc3f28051081628544a9812e881714cc9fd907b141209144b8412f84720312028c0c50a460cf419f86b70fca04bc50a80510473024c410412f818a148c96782131376023c9fa405193660312018c1ab00a200c45399373090e0c0c194847f1332102c5074031818a01440d58579063e00c49728aa7025e23dc796811905661b942e985070a6a071c2de8a6d26ae08e4210897f011e01c4009412f83560144062812f0af100c60d58051018a12ec018412fa5ca26ba018c579018a00c4210841b25ca298c541853507563cb44e440318af2) (ReplayFast.packedGroup 6 0x12b426382750ef20c5423a869b1932373417b834f031a091432087e5023202140fb8d7484eb328c728827190d60d3a099c3c30a7614842b18a27115622b447d887b0fce1cbc1228ca318de0c5433a93910f1a04649678409085a1bd43208c9906ce4bac250834b09be324a035c07709de1484099853b00d609c41a7822700e2190456b8f9d1c9909c664f87a1194504ce72187a11c8d01ae180807709de1a4c864806b098e24f405dc7a11ca101ae27780bb0602432429d85210ac6289c45588ad0fce1cbc035891502631e846bd406b8a421b6c3728f2d023224d4284850b0c824bac138802d00d502ee33786751cc501ae38f887b078614ec0cd85210aaa10241b384ab017601ac7dd922f246204cc35b86b900b21114098407780ee346413a879d1a3509d668c8d0f0a7614842688563115a1f9c1228c61144e3394495807b8f4e345a03bc8af0aaa269c4d48e451cca01dc34d8dd480ef0c543bc8077275e14cc967907b1afa32848e782f503ee09d203bc521062a19d43bc83c30a7628bc23985590ac6289c45588ad1afa23ec43d86b70fce4b3c3c6840d081210b472786f50e0601dc03d83670942162c21984f100de11e41bf836e9353269c45784d10a42263c29d8563115a1f9c122879d03d6328a4d3c93f115f0cac4d389d906fa4ddc2ea87290ca6102c49c88af1c8a372c71e89a586e235ca49cc2ff0dde1e02457c32b13b2175432993770e52102c9d785210a76158c45688af0fce1f7402080a5134a473c13389391af926961be8267048a269464189a9193126961be8939134a26b60498d74934f4ddc9658729267201444d38e450f4e390a4d3d3af06fa148429d8563115a22bc3f387dd008202944d387a71ba639344d4c2952795269e1be91cf1baa4ebc727809301ce0a440f28c18934b039c14a82a703ca2ff223ac4751f39268e3d58ce2933b38dc3d38e38933338dc3d08e3a932b19b4721498f9c8a1e7472346e98db61ba4015498da60e16624c5c0c10081098e2638338814707140518263094d26260578dfa93072edc3d08bba9303355c3ce8d54928b3b744a28ef092ff2ee43d38bba881b14ec206468f8c6a1774356868e92fb13442638ea892f31e746ab49719e9a3d2a4b7c6931a4a4dc24b6ce071b5e350c4b4c30d0f6925962918ad68fdb154c3f64961a34a4faa4afd35502ae4d743b846c38f021b0c3b949518a12141c73f46eb82c615840b7c05902de40dc0b291bc82df05bca07416392a2058c3754953898e3a024a8c1632055185e30b876e929f2c3c3d08b0a929b0fa43ba494b93b2165c0158683142d130e29184c3138525260fb8091256d0e6e1d3839b2089251e44d89d90055020e1e1807d0105251629d8ad6928735ec7308e4d06e2374a49fc93f0f3a1e84730493f9cc61e9c732493d898e393211bc6e5046e00d49664939a24627644918120926f4c9c96649358c1e0462499c34907e924c6777879d1dd924b6182830719f924ae2aa832b0f2a4b2c453867f0b2d15b629a856c92530dac2e7491f8aa63c5a48dc8d11b610db65b78f851685084e26c84350a660c04371821325760db4940491789b210d42a9871b1966285c92884a0922b39447c28d7e922737147c28ef0921b388c7c28d6e920b35c41b88dc891ef19647ce48ef86021b844e348e19b1e025c74248db898e2e8a467c94d008106f646d81bd119e375246dc1bd054a0a646b548cf853e356a385c29517f90fae2848a86837b0a5438540bfa70621c4482920080d702fc0de83eb00d5185e30986170055230e26784c71d09230615f82768e2b0a3414c8d6c8d871c54307443b88761b0a45cc4d1098e3bc2430c51f10c122a626884c71d8d21862908eaa849b0504126436f90c20dba446d12320f61d7c9a848818dea04ba2bcc579189921f666987a719a921ce766886f8f4e3b3a434c7a71759214677087a11dc920862638ee09017202c77c87a11df9202e3d3879d1df520069d68edf1de91ff6853878b21511f460a98aea8f83193c0e647bd839a1dca3dbc7a319ad1ec633289f68ecb1ea47584713a48a1126176829908910e1614682991ac903fe18090c8807b0c1c057803d01fe1fdc92286f51036211c1c287908d0f1e6c72b40ef8d0e2afc9b3850701de1c6438986d302ea3eaa3a4d35700fd1b4e03f93f68c9b4d5c2c692a506d61c649fb463f837638fa319c7a31df918c604a80e68c1f197c328802a8c071e8c77b45f38be61eb43d28efa8be739543d08e588bd739543d58ef88b8719bc55144578d8a115a2bdc4991c7d0ea618583a887c30c1c1f0433f867e32f22bcc7a118a115de178832e870b19941c2403d86120a3405780ff0fee1fd4922881b1066211c01e45718c3a1dc2264c7a3175d12c61858309175d019600087fc8027004c032401b8026006a000c0130001121e009857a88ff004c318447980261eda233c309060e2cda231c4e71a11113e04880931b5111362738874888f1b149a0440f8c1e05542f843f189ce38921f0c3051a010eae150829917e50ea61838d4c870b1ef40e5433f9872049c6cf433d99ae1e84669433b8a923b2a19cc0af107d0b8632086d085b7152411c426986021612128c4c7144d08e6337807d09324a2c55141ab8a7a104c1e1849900fa19d4951412f90164b12062c2690116014c06540578bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269c3ce87a1004a043c5db81ab1db126a614880e6934f07c401249a58d8a17424cbc26718e5263675f837d1be525b60878b9092a7043c5c7494b821e2e4a4a4c10f1731251e29d853d173925166ff87a11bf5244639182af1e6e4d12454c4ad128a22a42a98910928b134476e493d8bd21a1249bc24518bd24ae37282b30ee52496267895292430914646491b898e3bba48bc29f121124161228b269163091459148af964e089c5dc489b848a330241ccb330cd62cfa3f7cbb909323b6a379d1ef20b2035c06e9171126e44e2111c553063e1e5439285d70a1a4ae42f2880314e60bec4b793390afe18f42e886f305d2088c10f8a96881f131c2688d43199a089c776437386e6103a3e9c531132d1cbe99d898c8147028c402471b85ea2522374c32d0fa51b5618c87ee8b970c442e5467b8e2e24920a6c321029910fe142843e8b9b12ec41c42c385220b0a2e5c0b50da9157e2a289208abb0e2c2e64445860e0c2459844338f561eb475d4335860e0c2459e4187860e0c2c1848b3e80d70c1c1848b3a807b0c145214025830e01ac01e8335004a15742b087a50f5610cc20b8ea11d3e13bc48b891f11322e1c74c8de9158a3642219ce711cde13bc48b891f11322dec7348dd9158a36020c3c06b007a0cd4012841d082615742b087a50f5639ec73c84ef123e245c44c8b7d1bb639cc5628d82807b061c2e5802500d615742b087a50f561eb401e8ea108663a7a01ec0250f4a01ac2af81870b9619ec26f803d0c36176c43f86e9088a34bc6ce849905da1fcc3f3836e8dd3061c2e58445172500f63d687a5171e34ac75e807d0aa6247c01e8df08cf700943d581870b960d045c88d2d0aa60df403e803d1be507fe4ec81fe888b186c26f85530e361e443b7877506fa226c33f86e90819061e290806b0842104c2e58025030e137c2ae85610f4a10cc5ce8d3b1db6176c30d8ec910fe369c14c8095013228446ff80a50e460fac83d84448867137c38d891f26e60b548648433173237ec762828d015e17560498a10830f01ac20985cb004a15742b087a50f5648f45cd8edd06fa37f414680af030e28443f987e705e2084404882450baa3b1a0ffc2ff111a048428487810ca605d42cb81fe8b97172c012806b0e5e13bc26f867b0abe1e943d68ebd0c3621fc4ad8d9c8e5f172c012806b0abe0d043d592cb26ee48f4696867f0d061c942cb830702ea24e44ad8d9a8cf70c1c1858d2e8b97172c277852100d6108420980250f4a34ec76d81eb0889172e0358413004a172c3d287ab1db9175666193d91b49172e0358413004a1eac03b837d1bfa330c4968af488b3116471784171c3d116620e84131c41009601288d886a3091464b40258baa0d4471d853d1a1a0c54397869900d638bc20b86751c3e148c3ce8e390bb6137c30d8e3110fe131c0498d71013e450421e82f50fca1fa447d873111221e3437a85cb0eea1dbc14186c511be086c22c85a3004a05cc33d488d85fe04843c1435180d61754397841d082614842aa8e471a1e38843bc853d062a263c2ed84df0c3638f4263809310fe35cc04f843d05ea1f943f4889106a21adc216939b1b960a1c0fb8211223e0214052888d031a325a43fc6e50db604643b7871f02e9218620984211c8517562ea88d8909f131c56245d580d613bc195872f13b217541be865300a224e44278e31082638f2427c84f0826241471c484f9c8a26946e5472f80d61c0e3818e370826390a381c41b084238ba35cc84f0a170a64176832e89e34984962403d851a00f2250ce1904c63bb2219c61b0ede1b842194479848a328a23ac2db1c8901ae03588d888671b5c4a3440d83de0ada13ac7ab0f5a35520dcc52104e901ee03d8d18826709141338c6e80d701ac09987a50f561eb40dc8d2f1a7635646ab85210a76176c4588d44837301ac3d687a5026606e41a08ea11d7a14ec2ed8eab10c222c20dcc06b026614843d687ab0f4a103421981b9088b0c1c66286d112b6190408c8da6837309c42ed853b0a420c1c0dc834f00e219044ad8ad7023236c20dcc04b0372333a138c53b0a4233841388366886714841838ce300e2256c4a292cf1b8910363d687ab0f4a094427d853b0ab63b7476d80ff2246191c76486c51322369a128c52104a203fc0f5836686df099c48d436791623bba128cf0520f614cc45c8ef10373158c43f88d2826701ac27781330f561eb41be93771d3e37f476c87290e4a1484146894b02ea014449c81b8826713bc035853b02661eac3d693771d761ca43928523129605d402889391d5209446cd413380d61eac3d693770e4a1ca4290853b09de01dc0998d5518d605d4038805115ae350a099d3770e4a1ca41be852109de0c1c099894b02ea24e402881bd03730ae437a8041014a125c4b684c723dd04ce70c8af519bd01de9bb87250e524b2c19584ef01da0c040f588bf0c1e1e044b785330c7a468c0dc86a080d701ac71785230a7601dc09985db1c62131c2b18a27115a35c43f3864702ba3252099c53b0a4638e42688563144e22b46b887e7068224ac64a92cf02ba38c203bc06b1c6e1e8471d84ef133901ae290807709de01ac687853b0266176c68884c715ae289c0388ce50c8e3182099cd1b0f42345a035c07700d6176c277852103d604cc7238c971c7a14f413ac07115ad04ce27785550266) (ReplayFast.packedGroup 6 0x18e494482e2849b0a44126499d88a20b1c9ea43d782be1f9c25d8521085e024c2c5939107ae11424c6cdad25ca370209ac4bb1f8d00d615686e5026a00d40e6842b2115251669e92e51a95208646e92e5104120162098e3e8d0b3e74314c6290ca6192c0e6461d8eea09ec13c861d0c1a1a12012c80504e200944a29379131a1e943d681e31d7926364028271004a25149bc81e31331262618583051be9260e150829917d925b614c896c92ff099c6b8496d851a357a4a2c3410aa64d9c219c4331339250e5c787a7172124fe3ce87a11d75244620b8ea090c3049c0d1453d84ce05746c9449b84ce366a138c271100a25140128413084225f49bc846b8842104c43087a51db509c649f8025064e3844402894509364de40ed896508d614f413887ad0c861c961a78e4684e3398c1388eda8a7b1e9429e87a10372393224dc3271c22029434d85210f9a4ddc96581db0e4a125c24d836b122225b44bc8943127219041a7897d9c861eac76c49438f9a4ddc37a89430f5600f470c87b51b8125e664f87ab19bd25b6299939d00a118c614386308a370a1c073404f8a7614f47234013809e004a235c55501da10d426c85330dc6146c516846b27fa16ec31b86628de71bcc4bf496592ca328c3d68ce092cb1e943d08c9e92a7254c4d18ca292a71e943ce8ca08097012c3ce87a119bd252e3d08dd692930a6c10c494583c600921f3c41307cd05360a68f62927f201446c4937926e1e943d68bb8926f2dd43d08b78926b0ab45bf492b976e1eac5ba49118f5a1e9c7228a5f194122be6e987ab1c311f362ac893f0f9a1eac3d68f048fdf148445792cf0fde244448cc2451946234c66747ef8f4a1e746508e450fde393a457c521115e103c488c7e7115a158c46dc4131dba1eac72348af8f4a1e746be86611c89123e24788a985364c4a44dcb0d024e2c92402c1e10049200e29f884e8fdf104c0dc46f38f121e744c145d1915622b492287e7258a24822b5c0af061e226a27ec267048a31fa10bc8251026083410b44f184ce0914589440f84ce091464043e788422e62018c30d26950096012803107ce29cc2a9831f06fa1e54394840f1a5a33ec3d38d2b03fe200c67383711a4d103e018802507ce29cc4d3855310060df40f3856b081e13c408784fc89e3148429f84f10ac515ae4d380310826108469b44fd96761e9c59e44f1915622b492287e7258a24da1f3c031004a0f9c69787a103e234aa1f3c3e7006200944d384f11aae108497280c39a8a131c29080c300e2079c63644f18f424b946a0853d03ce31a40dc84131a6d1286122841d28010f9e01889a706730ce43d38978867335543d08d588063148c01843199b361e9c6cc422399961e9c66640c3812625942c584fd09f61fac3f4874d1122030a0accb230f4e2c92061c3e71232114a025cce10f4e338a018c0c3004a00c40258a7306fa07c40ac830d0446009453981f112a61e9c4b642238a7e154c4018a73015e25f410fc83f043e1e9c91d421f815e3aec46d8ea682b337c43d3898c809700c40618025134e3af43d38ebf12964b94755804b1d7a106c750404b8a7e131c2b181e7115a056465c4031809600c401289a7043e104c2108948843f087c3d3822714e6079c2b5421f8632079c2a9880314e6103c2a9831f0f2a1ca42eb850d25720df440182fb12de4ce431e85d105d2087c0878223092e1bca18cc55306fa200c539810f176e2e8c5a8837116c9012e01280310aa64ae433285610a7e0df44d3804b0842079c6fd83191981012e2a992b9100629cc0f386650ac20c4c1be804b0f4e089c2078339191d012e25084d1131220fa018c9a70186009401881e7021e22ba018c0250fde269c06184f1122200c436d92e5095a246c49582270e3e24d40254031862614fc41f8563014a02bc4559245093200c44a244f18fde269c061802525ca027c18984f1055e079c4888a97014a20fc48d8227009513c629f8805098e38242788db0900b14fc40284211b8629dc70d48058a7e20fc3b080af1ad91fbe4d3802501861fbc087897e8fdf269c061802503ce0c4c3f789a5259e22e440281ed1152244620984211db522a6154883f014a471c09d8a971ed223d2402c53f100a244496287a70fe63bbc0ac8ce08fdf0c4c29f80fd04ce1f94922849902064b1405289af0fde22a43b049af9c361e9c70e47ef88421fba4d2cdc30f4e371248cc6411349201629f8c911c1220140dc49119c3a0c6467148db852a226e0498a0a900b104c6ff47fd848a01c478346cf88265002330c4130ec115ae0878b248ac314fc33043198d9e4b120d5c2f711bd030e06183150f3a1e8401289a71d764b9475381e7196e06340d58df112a64b947538807037f05643f941ab8ef20c640878723055e2e3c17b81bf02b905663f3815c818700940f689af02b2137c01289a7021e1e2434992e50f42030c209856117323b1461e809303561bd43918dfb1362050414880af0ad506ae972892b013e2462061c7890d264b94061880503562c2c46d8b9916ca19d40a091d0835714f40d589b11d8a491426393d281870bec39182af122224ac3ba81e701864be494f87fd02de01c45e541bf8fca021492281f5037d05663d08025135e4b944d389250a7a05642b188ad0fce043c0f3889a936306ac4038dfa913722c40d5889a935f)) (q (ReplayFast.packedGroup 6 0xcb429080251dfa14e425d88db0ac61d844568dc50fce4b3c4698ef087af0a8414c81ef17f50f4e3d687a50f560942163c28d04d50b06923826b85de418a111c2991211083e146898482670b1c012826b041e108429082c10a7212ec2b188ab115a1f9c0af8133048a1a849678c98841f09ac163820f0a42009472a8c9f0a7212ec111426b858e030c107802507a610843d087a7060214841eb832b117e14cc9e783e50a72158c3b088ab115a1f9c0af86a11c9e0bf413543e59cae0bf41f243d78a421c949c385f30f9a158c86488ab115a1b0472843d386020b1c061820f004a395429c84bb07a60cac1eb82fd1af61166381876087af395445f85331c9a10bc9659377065603b473089411af6076c02b43d3897614e429087cd1cc643243bc8e4d085e024c1eb88ad0ac611642c583db07a61af2111c2450fce22b411146bb8fca22540a345d1912a203a22cc7e508b21fa2278cdc10f3a269223bc34f1d990b1e08780c284471c0c2b140c38186083c2ac822302290b0664d8a5f1c7d09ae6be80ff1ae9088e01281e7044609ac2108521058214e425d8563115622b43f3815f09e2091435089ba85832c7c52f8b9484d7202c5d5422383ce148429f86bb097602c411184210ac620fc45682c1061e1f9c13592e510e609144688c8684d71e9c290824509fa234441042238d7614fc0f385d10826088c43982c70fe61f9c490830f25ca11dc1228f2d1996141c4da8876844700940f386bb0ba2104c05884bb0a7e156440292cf09d609ac16387f30fce24841228cdf11da088a135d2cf05f60aa44ab900d0276471c8428f6722c2037413583db21fe25848b34805900a11dc3f29245029607840f683131aaa0a9c5f145d1816212ec29f85210ac620fc2e882c110e614842b188ad0fce11e4468824510434b3c11146bb804a079c18f88210842214497288730d763cb415981190ba607840f68507038e21142de816f178e089c5ef46bb8a421aea439c2fb1e2e1eec98c85070dc24ea49a948518f4e335452f8872904314fc2908cd3104209143f388ad133a158a405c3e7097614e429085630ec222ac4568b510fce057c96789b8900b104c23b87e90fba04d40488da28d771aec2638e011b52165453346bb8a7e158c3b088ab1aca491453344798a42158c45687e70ec2091463e44778842104c29082671b450b1e9628dfa81870094107872527de0b1c23b80c3084211e45dc8e6319c209143f2924502960c4c0f08d5688f31084290877908f224dc37988b125ca1f943f48459174511e6210852102721fcc3f384790d764b9496781328d7710843f3824507ae332a23cc79d100a1f32061c5210d76158c45588ad248a1f9c23c890505f6052c189880b21920784061480b848a012a35dc521101624dc37992e50d75202e0588317107d11de9f785f310160cf417d90c910a226740dc42c7841e0b1c0f38936858f0094107872508ee1084163830103ce1f3473190c9027239341eb87f29083024478d480582721fcc18b852107ae4ffc77692cf13191c9625d84c70be6202c972885088ef4fbc29082c708ee24dc37992e50d762e9c2b188ab115a1b063f3815f0d411aee29087a117460f5c9c544778a4202c42b1883f115a0b0418983170fce0c0423b90c903ce2344728447783b60ce2163c1e70be5083e10782c7021e4ddc37a92cb0cfe060c290802508ee204444c86270e924f3c360447783d60094163820f021e11dc9bb86f525961a0c33f81830a421aec399800d05fe1b061f285390d82343c6b987251b951aee23b85210e4e0a8c0ba840b12720f9429c86bb0d83104c2b188ad0fce04ca35dcd731c8a38f4217894087cb38fc29d83e4801b4b2c33f818326ee0cac07686bb0d82448c00682e88fdf02d40588b568e4b02d44b4466189ca1dba28dc41314a10f966bb86611c7d0b4605a8705101d0b1e3f781eb004a083c087938707ca0b1c08c92cf0ae2190416844599122266a168c2d10e4a328a168c4bb0a421de41688897115a158c2098459048a1f943f48891133638f222ccc8319321c1405a814685a31f9c1eb824519310b1e1f2802503d61fbc107810f270e12ec29081330fca1fa43f387dd115a158c20982c705a235fc6eb80910a350b463848dcb0b9635ca163c4bb0a4204cc3f388ad0ac61fa444887eb102a1f940f78459085e024c4cd84510ef20b4416383d907b6328c6bf8c1b024e06a222cc4131c7a18a422c43e5804a07ac3f7820f021e326c1f281190c820d3c71f43e5804a07ac3f7820f021e326c12287e7115a1fac3a68071270e201429085590ac612b426780f91c4a1b8c7ce861b0c521ddc32082b707ca0d2493245f7824e0a6c882457185fe1b9408c82ad03f6194c32585f7039a15c2314cf9d09ca18a2318c8410c611fbe107802503d626f429c84bb021e1fba107c559041d26f60878e590f3a395a433c2ab10cd26ee9678b1c93731a845d149b78dae1e44341802a93670cb446c400d8332003402043839a4a1a442f48382933b104c4ce495785f2032400381fb055207b47ac424d861a093217ec2fd0dca04649ab865112ad26762108ecc8a3702d428d46a1885e23442c580931339064e17782ed190100d60fd832301da4a740c982fd0d4200d24d8c4131da1269e1568f6293470bb40938f75059e0852171c3ef055a) (q (ReplayFast.packedGroup 6 0xa8c066449b83ee1c4222ccf85052e0f32207c07114a609121f0c307050a07dc2d7826a834314a403881a104390f1e4f18244873b14a43218071048a4a3c2e4405786564b2c9bb80ed114e16ac03b80568633482c913839d20b50bf602c905f02e648b2128c84704d5051e02e80ef004a02741288433070a12ec2918319081e0cac9bb86f5028e1eb41788df1016a0a3424d82111b324b3c75341478a4612ec6e480b5093635c496782fd1c6232540a38f4102b90c662198f170a6e20441c284bb0fc60f1c3d68b8f063236621e3c4591ae10e1671987ad1d5d0c6625d852327fe1d84184870284a3027402e80ef004a103c96586830632094417f8899001909469bb86f50a460f1c313838504a21f9444a8041014a0f8425d81470936364a1f0ce331bda3d846ca43c78a46087c25d83c7016a13ec6cd87ab1ae10f1e6e487ab1be50c66012840f00ba4ddc37a92cb0cfe1a0c291809d01de20441f08727043e0c640ba84bb0fca1fa420588950fba0f1c794814701ce38c41528ea88937099c3f487dd09f6088c6e4440f813a236218cc97f0f56126a10fce330f563ac20e3c0b108f100369bb800d0e65027602e80ef004a043c04e92e50a4607c410f83190976109c0f6840f063e07b49728f2d02320acc2e98507038e16c42de81e10f2a021c0b886f518022c0c615830f11c5103e213853b09f62d1c1e887f30fce079c128431997163a8c29f84c71bda14f414881ed1859087e0f38872813b009408780ef03e2148c2ad85390976250c058809d081e0c64967856b061e087a2b5cdf30f4e37c2207c4fb08f20a7c6f9409d804a03bc0f8855b00ba043c4a180b10976148c18f855903da103c18c92cf055213ac0f381e112ae422c8e39161201a23d406e800f0006027487f440f8162275c23c81e1081d156e75887a71d5d14f65c58ded0ad63a8a29dcd5f180213f614d847889f70a1c23cc84104cd11ae27a87c6884f02d40588b5a8843276444681df8afa077a207cd2d054e2f621f0c9d925964ddc34183d78e4e0a8c0ba8938878f02440498d9283bf1a0c2da405d81de01740ef8ebd078e1eb471d43d385ea0a1c10843c781de077c02e8ebd0f4e3afc9728eab004a3acc0878b9303ce32e40f0815d1a5e1f9418992fc83bf017407781df0f4a26620efc10f03bd0d9e37282e3023106be7a186f10c7208d40d79288869f14cc3788f6283bf0bec02e80ef03be24fc3d090c903ce2e3c7538cb703d306fc09c41df81de00943d08eae83730c3c37e815080bb148c02e832d01de00943d283411d6612ec17881b91b3a191c96785711d56083c6fa41b9853210f43f487e7112221240dc8cb904d634bc0ef8c35024e4924164895a8373448c47b86c525ae3aaa099c6470ae1017629181b90a7204cc077805d021e38ec1a08647259e15c464a8e311b92057405a870501d717443f2405d837212ec29c813301de043c71d83411ae21d846b8897f0fca1c242e58dc90fd2224439887dd01220bd43bc8a050d3207a41808c9503de303414d812701ce03ac10d80ab016601740308e1f0c5238c421786c90d6e114496d885310ae000438083c7084d07a66b8897f0fca1c242e58dc906461fa444887dd0122432471892d70d8a1e0c0f78507181a0a6c07380a5021906e609980ef004a043c71941338a4603bc1a781e9026606e425d80ef0162191c967857103e238c46e4842f1c760c3c382815083d303bc0f4834f83e22daa0f4c0ef026606e40f481f11c7507a618b813927fe1fcc6b887e703d24b94128c53d132d06e607781f1068104ce01280ef03e238ca077c025026603bc0dc87ad0f561484128832b26ee1bd41a7836707a6204496782fd07ae12ec29c85210fca1f9c44a88ad0ac6104c7628dfb016a203a1ebc8d3048a332a1e9c4bb0a721eb43d592cf1dda234c3f388ad247a158a1b3c4bb0a720d9c40884bb0ab20f4c20e841307ae0f821f2c95b1ad10f861788da31d8a37ec14c898487af4b2c9bb80ff1f3a4dd431a807f0b7615bc27283be87a70bc425d85390ec211e46b480ff051a02d41088dac86cf370491e8760869f009409980ef037209449bb86f506561eb43d58ef91022383401e828d069e0bf410e8cd2869f14846da8f290f6909464d9813283730cb42f98539065a1eb43d285210372370c967846b06cd06e619684bb0a7211ac3b040ef84a204cc01281b9125e22640778627069e14e425d83850a420f4c209892d12b631d457a8d6087a7158c3b088ad0fce4f5c46985b6870b276483d912326ae1d2428389b6869f226431380ef125e0f84227838505e20f3468e41b993b21eac4d992cb26ee060c34181b90a7212ec0f5834f05fe04843c0865302ea0a8c006434f8a420d3c2b184131986369469c829913950d3e45687e709f906e6965868313b23b3c0f5853b082633541a781b90c82102c771425183d60f4c209802502660f9412884bb0f4a10843f487e70fba21241eb92cf0ae23b246ff8093051a18ba1ebccc507ae09ac0f18d3a87a704cc3d2802507ca094425d85210a72158c45687e707a60cb420792cf1231103e290840e8843091466243d3804a04cc1f282510a720f4a128c7a513621e941288cd71da214ec1a781b90c823e7477242518f4a1eb43d5912304a223dc32386c509f6156c77289911b710f9609987a50f56) (ReplayFast.packedGroup 6 0x3b9c0fa8f9d252a19044d18c528793023410b8bb11a9e336401e8eb5102223dc77f82a504d6262c77984c110961f746dd8f290445085e0468cd91a9e085c3218f00868f142c11bc4571b75085e0468cd91a9e063410b8eff054a191413542178b4a3b4a046c08d046e023410b803d196a0eb47cf4217811a08dc04683471916319c183803d196a0bc410b828d065e21243f388d31992002c7cf4217811a0d1c6458c67007a32d41788b210792085c63d43c98a6a3cb47cf4217860e0a1410b832e868f023411b8c6707920d1c63d43c9860e142c42392451f2a409459043478fc63e7a10bc711108d0236178803d042e02347e083470a6a115a1a3c5351f920f243c3408d943e023410b82f1007a0d1c47b83ad08be0c147de445f875a173a1a3c2f11bde0c1414686ef068e0cba046c21705e200f40468fc10a6a115c28b85c9079321243658299012206740fb8f7e811b117c50f88f708be14d450f855701da180c277800b26ee4b2c7d685e500fe4ce41e4877f011a0102301c21705e2145c2e7c32d0cd20cbc42487a91c2a21cc6de445f842e145c178803d1bde34a414686ef04d60d1e42487e711a64b3c7524217943e00f4380853508be0d1c22b82f1143e00f4380845f068e14d43658299104202440ee82170f0e0b2c164830b18ae049c92482150a4e20a448c88150b9e3e7210bc6cb01220a6442487e7104a234c48c86e3042e0b2418593370429085e365809110921f9c469891904ce13e442587dd05321a6c301819d059e07d43d18905064604340e88c57042e190438348218f523db21a3c53526ee4b2c395872705461a2401583470efd117e50f803d0e0214d422f8821060e1e1c42487e71212234c96789198f463baa484c45f143e00f438085350d960a6441083070f0e21243f388471032063419182f111a602444ad819d09f207d43d18ed71dd619bc0e4813f0e9e3eb47ce86410c9e085c0e6929518ad24160528223095a12fc3e98e9088bf287c01e870105e2117c47bc2ff1e55117e408845f060e4a0a22fc81125c6155c29a80ed065e21243f388d30f524ddc9658ee907f30a8c692877f0792117c1fc48e383f6269a380cfc110221c02439c09103ee0672377cd9712da37bc156c0910a1607dc377414d855a0532377c19d10911b265c686c91a5106860d08b4e8dbf04f499983f88d170c2c6a945cf8c823dd22e4cfc9065e1e8c2e4444b88960f8c20586ed0d1616d22b6c2a326ed00761fa83f706b60f2c00e414d8dca07ec0e6814c88af3cb43a742898a6a193c91f877f0692115a106c20d0c9e197449485970dbe0a22106c53527ca112c2b686ef0d16173a0cec8250fce03dc0798215043213e40cf819d041913de03e866f09ee2074985433b8a8a0cea369cbe1037630ea1d6c3291f5a1b4c1d682d710e60dac535802a90e71b5c95646d38b0e1a2c36948579c2a0f4477a436790a20f441b348539a7e06ec76148519a8e06ec76542a38c9e19741514841854a25ea410c7a31aa51e1e285874f0f463cb46df45d196c6181c5d480e71eba12d45d990c917410d9e68181bb1bf10d1e2df83f4858f35440dd8ed4834333bc0dd8da0824b19742b6403d8ba2049466c81a1007a3c0418582c715ea384a163c1250ba233641e781a1007a3c0418589671b760bfc1b3403d9022384c01e8af48343336412287e710921f94922832d17620c240a58ef3058e3c040d088071e8a384c0528723126a0d1c6dd8adf18a50b1e48f93791c260b1c6a7464380223b4a092c5d1024a14a411b82f1143e204427793771916334437a8305051a02d43da8c7b259e3324171c4b5042108de3d18cdc824b208409287a31f922bd470b41af908e13fc9d94125824a0c8c07688210ba20f3c32182ff03f60fbc37282ad05c606bc3c382370a0e0432321c64305de1e8c6df85290ffa0b2c4ad41259042174442082ff03f61b941568235024a0692420d3a10f46259c6df48218ba2208432182ef073a1ff4165821d051a37e241bc14b101d208640887e30c520c24294839d12b636822e8c8210ba2384c1828cd9065a19a410e48218e9e20841be85d119b23bfc5d88ef305de0a9426085290082029423c82110b6d17463d485d090430cb447c45938b261e52407ce0b0cfa3b2a317c62f1dfd202e4239245029620163d48f088f8f385c5548eea8f3338545548ee88e6723b46644441888236fa392c79f19b90b8617081188e2349147ca456f89663322210c9d908160284329856f02e90b06160849883ff248c0ff43d793b2108498d872b07ad1c063d48eb68d9306ec74d42219f0a4fd41108e4a8d870e7472046a19a2a116616d8e4085270bc422c41a18f1222f418587790f4633646a7818d0da2068432086a0805f1bf414980b7152620dc01746c185ea3e9a2ccc41525d5129e48e86c287d7129c1f585990f09170e03e85c28d7b0c9494b908b127a1e62350c1191b75169640893190b4a2ec2326c3290c9a141c9ad87950d121d22317ced505b63542314cb21073a2e5a2e9c5d3044e0e7469a45d3997e0b6c63345d199b60e7476a45c99f2636fa2decc8b044e340a2ddc8ed23ba16de77392cf1b7516be2598e4a8b5712cc773458b80e232722b7c2a311e512ce21784b3128115ae2a0936c8a7b0bfc2c2428b8a5611ba127c24f108e0c1c145832e8a77)))) (q (q (ReplayFast.packedGroup 6 0xf46bc80f3033a06843618e35075a397c3bc82f30d36394c0ee8e4123523054093939900b2106471382090dc60692104cd790122392c04f88d10a4e10bc85787cf07fa14120d2c4e50fa506860ce803d1af20bcc0798d15031a089c71a85350342374414381f7061a21cc92988ff0e361b140d28e5f0ef219b410480851ca61f94110815d09e6392c3c684d9086a1bd45169308834b14d49bb8fad0efe193c03f41a1833a068415881f2834300f4079819d1022397c68a82370d2607cc4088e5f044e38d434d8e410ef235e417981a11ca639040d281811c4e10641b4905f243e035c9279174834b35e40488e4b013e234429390b7227e1f941fe856a834335e40489125013e06048fa84191c4d067601e8d791cba0a7c0ce82bf182a049c2fd81a51c6a4e640d08e40833b07740ce42a9812213047ae86fd0a8213ec10cc46b0fb1067645e803d1af203cc68a82a90122063472e829f05e60acc6e881f7061a0dc4929819d1c9608643ed86c51eba394c26b8e2709a6233a159c0f30aae00f46bc85351cba03b434d8e530966392c9bb83f925950aa601e82271c69085e2948cb483731b1c04b8f8524c64d020d0d0c300b2463c20184010c56464c8c488d5075e0fd2079c03d01e6068464e8b2103723c440f0803d193a0aa46458cdd18ce0b0c10b42a9856607ec20341b9807a32740f08c7b007a32746338f1125ca332465f84990fe61f9c7c241a1822a07840d08b39055206e47968535044e2e32154c0f303422ed459c866d022a2d3c0dc92e517420254349809f066e07b4892829b161106e60d080f3111d068608a81e1034203cc1548115058e4b94796853503720d1c216c80706cf1fcc10ac7e706cd06e66a982271d71068608a81e103410266962812f01321fcc39f845e8343085408a80f303da0cdc0dc92e503410d1e2de8dee855304540f08115068e07ec1548407042a1e6c9678d511dd20634336846d0fca0572203c2fb03da25521b3c15d048a3a9210ac0f304290d1e08a81e1068d0d4e1228c2e868f04540798215058e4b940f682af0343027c0d08693046e1b4c048829b22490b1e07981b9042908de3369090842b354c0dd8ed683731e6c16340f3807a03cc0dc8c9d16420c7c9678cc901260854645830f015e08dc668855326e61e5466d86f5052a4da211bc0af061e151425a8a0b0522085e0f68bc8842b4b3c59087e305520df40f68cdb09d633444ab8bc9098202c41539160837303cc17f821503724b3c10b8ba102ba024c3f487dd046e154c30c8346846f2d8c2e8829103da2c2210bc1b9046e154c30c8216869f02bc14a895c846f03cc10a81b9259e07841b381bf10a506e610a80f3007a2dcc6e8830f015e08dc68a834f1c6a14d41d6820d1cba19a4720833b106e394c3fa84c111da1bf499f92690372392c0478485085a1bc41b4847106a6389a1a7c03d0d8508de01e8b730376390210ac0f305fe07ec08a82a906fa07b41a7895703c24edc09d88f5001e000c9e240b9807a02e2079c03d046e14d40798c9d164231ec30c8fb50a6e32fc36282151916120c962421581220bd429a8fb50d8a175c66881ed17920a6c10a8c67075a0f8c2b78cda842b126456987f3059e4b02079c237007a101c0798d7903c20682079c535022a0bec2eb8fb50d8a03cc5b18091050e1c6c3dc85d081e714d47da86c526a619042eb8215075a13e40798e150906215a079c0f308ad13e64078e0b09071fcc22fc8250e35115e6fc91dd1d9508560f68214880f08dc29a803d080e35e45a785d705ee07b40d08db317ea0eb41f180b11b7a36ac9a382a70421101e11b853505e604549a98fb503da190436284071612024414d8127043620a441588150f86068c0ae818d17420f8c59c44078a6a3ed436293530c8207b42eb81e1042b024417988510da60a6c093821b104620a4922881502960b2c0d140f38a920a7c04882f30162130499f847901ce0b2427a87d90fb61f7c92288950fce209446b810109061204079821504321004203819f0e7a1aaa225c1dd182908de01e8237193a32d459081e10ba50f2605884c108f108de11b83478c522e3211bc03d0172085e0f085d30d9102e63618e34811b1a8471a403d807a023475a8cd90172085c29a82371c260b4e14682ac842f023405c8f010616085c01e8eb50a6a33643cf8eff03ba0d1c42487e7102620940ae8ee70dc6238c7738c5305423bfc66c8dbb051f024443589a2817b19044d140b9842e023466c803d1d6a14d405c8e13051e02f45d88041014a0b4c47b8dba85a70c1417781f701224ddc37a8aef0f6a20c441984f90fce209416992e101e50ab618282ef055902f67698549075a3bfc19485bb1de6154c1068795110236ea05cc08d007a3ad410b83ad1dfe3364177853507922ec434d8041054a3bcc05280bd017213041088ee70ada00721f1c44b07c6193c32e86dd06d616d21e4c309011a00f475a8217075a3bfc66c82ef054a202c19742498a8e19d43bc88fb103209240424217811a085c7098cd91a9e0c1c177803d1d6a14d4147826b10921f9c439815d0b6d0a3e142828f1b763cb477f4217811a33646a7803d1d6a14d410b8bb106460f247698f010a8e19d43bc818d060e0bbc1a3884710921d3c22b88fb10321f9c40988251b761e340e482990dea04fc0ae8091010a) (ReplayFast.packedGroup 6 0x3ee14781a103060bfc864819d062203ec57a8e4a81f701c417b819d0622060c796851d012603ec3f28895053a0bdc038803d03063cb428e809301f61fa43ee81190ca6192c37282d10db60fa40ba860d0ee21dbc14182b509be08747138add18290b4657a8e52853b150c168419d807a060c08c86410ae23744368819c851f00f40d081831e5a147417f90c9113215c475c8eeb1c2e01c417b809301f61f94922828f021e397c7e48af4851f22642b88e17176a2fe4962421989821a020d0c03d03e2060c01e81a10432397471a800d259e392c266828f1ba219a41a982f701260844052818305ee0a743f288fb007a003472f8e5d0df60c4470883271a2a39042a3861086a7397c72e8dd10df6392c29287791ca6150c05a842f2642225c2cf869e851f060c9678e4b007a003472f82f701260a743e7828f068f1a6c729428f8ef24caa006c3d70019086610c830b051e19a41a3821d1d6d0d1e3cf8218851f08640d0879f1d6e091434d87cf03064b3c77487791dea150c21781451da908660c181a1007a0a3c0068fc90431003617f92cb03fe1a0c006428f830600f41eb8eb91e06091415287e7109209ac1a941a183422dcc71a803d048a1f941a3828e86cf0c5c37c88768343060c01e81a10cd20d9c3c48fbf0f3e4b3c2168bb286cf15cc17792cf06ce2ecc5da8ba103fe181c4ae436786ce3c0c70b89931dd50d9e0ff8367106d06860d0803d075e078c63143af807a060c1eb835284333c0c75c82a50439068601e818307ae08647818bb5054a06821adc65713b21d2c20582d50d061e4c2ef86b486a7078c6a94347a48a3c92191c2f70ff90b1e32b89cf0e960ace9c282d502390a3e0f18d1484331e7c1598bb2842b195c4e7811d8e0e0fd408e8794830700f40f8818284130bdc1a74183841200f40c18c9d18f6322c18282150432176c31393fb19a2337465a8705016a0a3a10ccc9d191631ec66d81150e4a086465f8cd1055302d41544215830631ec64e820919160c14664852712b5060e104803d030635e46b3828d060a085416393fb043a365a163c305051a0bbc6d583cd02b908566bc8d671b7a0b1c6d581150f3e03f46b3830505de36fc220821519de190432b86d10ddd0b1e14682ef12ba057405787e70f3e2124220826b19dd0a3e29487b48307060c104803d03c637440fb8287007a34540c6830d1f32049c0f78c1483070454104803d0532060c147862727f60ab47e4821d1bdd0a3e01e820905320ab414742c38b9602d425a8630851f0a647018f850fce2124135819d83c6340a0c1c2b9033a0b4c0c1421993b24ddc02886530b2d060e14c8e150432060c7df42198a2e08746f78657042a3daa0cec299013e02447a8819d07c2078c6a883711a7d067670a8e0321da06e40f7819c842b27649bb92cb0bca102a104c03d03e200f40f182151af2024464e8209182a049c68a829b031a0bcc01e840f1c6a14d432b821927f61dfc72586c52701086610a8c9d1af2082460a8d15007a39740dc81151c96085c72f869b0431085e4ec81df08410856104803d058624bc10a8c6719ba0c5410b4215822a0b0c10482c7007a24bc10a8dbf19de0c2c135821d1092365c3f393fb02ba36aa10ac03d125e0854285826b0d150856178803d109220940af82150a6a195c9fd877f01221b1410d83f5024e1a6c1a48c450686115210ac849104a204c3f38353051e0854424421798f60c8c4ad93fb042d0b1e150829917e90b0e10487e10586045410482bf0fc20b1a191cc7b18ce2f241a38cc8858f0c8c01e82c718ae354c66e8dbf024e0c1c048821d1d724e6432b870707ea44149de810c858f0c8c4ec93770aae077c4878f1908420b1c6a88dbd18aa3ba41a3c30705250b1e1be89d903be108427586990ea60ef440491f923de1a348f4429d8b1614a407d42199af20c54729829d0a861be42608e410cea1e3447f89010fce49a412282670ec638d41b486570cce389a073c09101ce086423c42c3822a0c8c01e830b0f3e36f466d895b043a149c75b8ee90cae1c1c94c83f507960d6c215810c8567004476a429d9af216bc729420983de00f20d0c2c11dad02e618a9358807b00f405c8e5b19b20684780810f1762190c0f08d4e834302e466c803d1cb60bdc0d08c5304123bfc9728a731dce3bcc087829d096a2ec43f180b11c260a44108429d817200f472d82091dfe29cc77992e51dce068466c82f7021e4e3c25a8bb101620842104c0b90342314c66c803d1cb60bdc10492cf1dce043c1538bb112ba02bc0588f0e841302e401e8e5b03c2353c76981a118a636ec14e831f19b2043c0488bb113ee0c4c332933f250e3bca0d0c0b9007a07b472d419d97ea07dc6034197861e13da079c4bd253502e601e80f30172043c64e40b981e6043c05c414d9aa6385c0a08c5681730674079803d05ee0824193814d017214d40d08e11014a065a0d0c5351ba20bdc72980b5032f3cb472e8669259e2574725414d81e6082401e819d03420bfc1f781970d8638d429a92710cba053445e4209807a06740d08d15044e38d429a8f2d11790686079819d05fe3cac05c419d81e6043c079803d1af206740d083270d8638d429a83ad1cbe08246e8828703ee390433592411ca638441598e4b0a4e258c22542b38dc6136411bc4351459088626583d28413)) (q (ReplayFast.packedGroup 6 0x4c40e1804d04920a3c15a84ef10223cac0058d771ab64ddc1758d75016a1bd435d88d0849301340e18249056b03bc6b84249823a04c608781c3009a35fc098810f00ba03c40e1804d00ba35fc18a8c6f031a09843a586570a6a4fec1758d730efe148c6ba86c511a21f943f482491122356c45b869b1aed0a766bd87a11afd0a3e6be87a71af509b64d287a109e109866bf879d1af9093626f894c838709340e140578836015a126c8f7028d03ae07588d0848f0e0c31e86d484731c2c60c4221880a210a10cc6751329083e3378e4683870bfc08781c304420172105c2ff01e2480c3a5804a80af024c2e6404d80ae083c10c820f00ae08e402b8147065a156410584ef0099082e10780570415083e3d5820e842b1eb4981420f828e091c195830700ae1eb479582eb023a37042919373001620446da8dad07ca12ec107411da5964ddc2f2832b13b20852026c32b25960134408824d0d0619fc2c086150caa4ddc02081ef25560adc1aa811d09d21dda126c04d0caa0d641fa424780ba0bc4291830700ae1eb43d28dc31b8a4fec1b781ef0fce2fec42482a1065d015e1238147049a015c17f832d044109360a3832d049a0bfc110424d801a0bfc372878125963cac21b400d91320032123c32d0476070c3e6423b85fe1d2c0a342398f5633ca110cf2b0e961f3210cc7ad19e1084e367824484171e9467a41fd8e2e1b620e1d20300b90686796819d8a6a051a096c72b0e4e04b40a2419b86264af20cac2f30a52103c0c7c2cf2491060e184829282db016499988b2829b05b4860414587ea4a641ac88ba820f1c9c2838511025a0fda04dc0dd013503ee16b888881bb03741cd831881bb0e541d083a32091032e0c482be8153416c8e0838f209d026e9f99058811b16741b2403d827a07540c54035807a03c401a407780ee022604480e101c6400a044d14501ba419203bd1fd224a037c81f405b81124bc201ac03d03b601dc087803d00b6026c323807700ae082c04680350ffe4b3c7c080fb0152032c796851d0a0e04643728301036608ec0fa82dd021a02947c08bbd049a20c441a88330fce206c42585771cbe396c725866d0126072416280f68197023401e805b0136191c03b803500ae1ffc9678f8101f602a47b48157011e3cb428e811901da06b40d980cb0dee0c0c0838e351cbe396c0a2866d1a2905169678e4b1cbe04643288f2d0a0e142445386e50c8e051472986db07d2183c0c184df1c4e01841a5814d0d9a4b320c1c76f0bc225420a6c4a509561db439781c32309051614e889d1e69041e1788aac81f703ec05440cb807a016c04d811903660234323807700ae02a401a92cf1ed2055c3ff8f811e5a141c3728301046a4f8c0fe810d25e2032c253817109be1254347816f01f646ec8e2937f0b4103ee0a681411e423452054cc1518a61e8c62b40578c8e015a04dc03d03d6016c01e807700ae22f2046c1e5007901de01e81e70229019628685130b26220a02dc03d03ce016a02fc0030135016e01e81db007a07ac03b808d1ba238d40838d1501f6397c6bc828703ee396c33692411ca61de4294809105ea0c3401e924901ee1f943f487cf010a1cc40c7871b0b5a016c26f80ff013e392c3498e41228a151c221814480b728840cd8e2700b6084c725405b85ea0a1c123822100be018402d80a900ca4b5207dce5b007a060c07d4107811a01dc68a8e351ba2396c2948e5d1af2024417a81f7061a0a1c07b83710fca1fa472587090e6214cc3cd8f230e36397c72986c5086a045402080a5145a12b423c40fb88b22dca03bc08d007a01dc0f58d67051a145c01e82f1065e21243f388d11b5603fc5ed4077807a07ac03b808d0a2e00f447c8107030603ec3d189671d69060e180832b0aae4ddc3a4819504d9041e4b38b8c80ef0a64046803d0572041c891907b0d8a14cc03b87990f3e1f1a083c08d05720a6401e88f90e9e1dec45f853300ef00f404f8091022a01dc275911f04322002046c03d03d6041c04681831cb634546bc8e3516e614a4048866d062a1de49fa87e511f621ec720854707861054204878d0d6e11ec1a34183820e0c2c3d18eb512ce36ea046c08d020e0c5c3d18dbb1a9e3b4c3898498820f060c083819d1cbe20445b9419d807a0c0407d90c91022247c3dd8ba1171a2d3c59c8ba90d8a149418392d70d72224a07dceb91b7e03ec6a94107830600f4180819d1cbe34546bc8e352192247c3dd83131c96394c19d8e410d8a1494058807d25ae0984083419d807a0c0418481a12192247c0ce93ed0fe649143f3884705e223442858daa8343354c7808ed705b63ae20c1cf8d0342060c72f8e5d1af238d45b983470a52130479484788307060c0d0803d0e9e1ea44028dbb176222fc29985aa83430684046c08d1cb506860d0862f1d6d0686184874f0f52201475a90a31b750676765833b1a8e3bcc11c8eac83073adc6de8d5101f70c1c4b3403d807a060c17f874b007a07c407d818305fe00f464e819d0dca04642b888992192192c3298c8b05e23374664828d11a61f9444a829d19a21b6c1f481750c1a21fc3b884ad09be0ad446f8cab00c22f220cec0fb193a336c01e81830e4a336c1eb81ff001a4b3c6458cd10e662c8207dc03d03e200f40d0818305fe432444c857101f638d46f78ea513120bbc469828d0799) (q (ReplayFast.packedGroup 6 0x195c0f1877f0d6a1b143328413155e32046d3804d001a27dc5aa44139b6226846a243478976148c29c83470a6a195c0f1877f0d8a104c20b8aaf1b4e013400680a716a9105e6d88ec9082e1d82209ce85155e363a1a3c347096e12bc742434783d614e41a38413083a2442209ce71082639ea1a3c5230ac622b43f3924311c20d1c6ce844b19010d1e2618347199d115e08e845f08ae051c221c6570886199c248445f88ae11669fd814688af11cc2ac852301f207ac0a385350e96195c175877f03de1b1422980f70fd21cc44488457073635d222bcaaf18220a6c10d81271931114e04889ac8887110c20b898e888714cc83d81ef0885112e29184a0888709844a98443024e016409b93330afa15fc205444398361e7460c44419ca21e74727411d8ab2051c08e8114886f02d427d44358e96195c32482b3139d0f464c38deb078e33fa128c3d1050a4e949228d3104a232ea216c5230a72158c41f88ab115a02dc92287e7093233ec0268cff2526317a215c3ff1085108e5f387a117c510865fd87a117ed105628f8a3a881f03bc5c744098a42146a1f0ce4f0f4e393205dc0bb1c990a761f0829c87f3252c6e94383843e0e0c59d435186a20fe47214407882e106c68f43f9882e38a2107c219041d0fbe68d807d1c8d0fa618783091ba90f960af8a648677189c19d43e1a4061f3200ec53100390f4e17a8f7c81e7150407943cb86122b7a1d7c2f7081d0d8e9fd8360861b0ac41b142d1861a0b421cdc527116d037625680dc872b1f3445e435586120d520efc58703bd01961038064805b081c01640ef879e03ba1c7c1610c0109fe13f879086c3138c1b04383843e20e2126c2fb00123eb4959864f0c2609321b7c30f1ad50d2e727834b1c550d9625784b91dd90a5e14b89a286c70ca438e874686ab0c5c1898d1a86a731f420d8c7486a3108c20d8e20869b15ec68943478fce09143d28eaa868b0d44717433ba59611a431a8f9c8673405c41e42f98a3215d2166c7b3090d0b165d184af175509d620d8e4684e323b46e942638a7e251a118c23106c505a60b48e4c8387070c2ac8115040e0784032425388c20fd2092c57d0afe0492123c30f04c509062728f3284170e3491041a98c26497c2f181d88343024c76241699c7a19ac728413b85ee148c07b40c38b0215f439b40658342019203aca7b2019019601680c308e6003403a82f9259e09d4032805d0a6a4acc078864f111a255c8e385ed02750196032814680eb0034016804d018606a4967827502d201741e7802d097601d4026416988e6156496784eb019206a40a392cf0a6a3ed429186c509760c4c0a587f302be0cdc18f80b122c207b485e8845201a01f48ac8169255e30da0d4c14703524fe403286f28353051c96793f90de611cc2ac84eb09764fe429a80f10c32144419b81a883f31e9c5b241a9863e07b442283f30072058c08dcb0d0f4e2c2a032c31f05f214d40329353048e0a8c00b410587824c3a061c00d11b1020e077843280f324ac3d687a716ed00b601681f1010500b604181e7001a020c01683cf065a030a016c00d009a020c03c8105005a06842ad402da59e0be4901853525663ed432086c510fa148c2ac88010a7e046c7708ecd014e00b208dc1bb10dd041608280ef171504165d5920310d101e603c83cf04e101e604182c503e201e2053c53f0932105c3f84079809a00941668079259e1344263920311721e847764079a59e480c03ac3130a7e0be429a820b26a61e0c291818d05ee1904362811b0126057401687e50fd21f9c9228891115a12640828103258a1154229856300ea01e4053834d0a0610c4211808503f22a4423f411b823606ec498411b9d8a1e84764402d85ee0634189809302ba1f943f587e9248a2054448810502064b1422a845300ea01e405385030862021412981f90236217423f8241005a06a2166c89f0049087e10f86750cde2ee210fc21f17390b161628083001a07c401285350bae1bca10fc66d1731020e16680ef001a020c1668339043e0cec44c87a51d650cee0618e32843f0b340778339059a087a19cc2cd00490b460c6932e84c7147c13142cd8c92020e0d08082858b480c0124083809a003404185eb049f1eb43d38e5681071f342a9837d058a24ac16887ab1c320b3421982f10f561f344be923d00fa0f1c04189790dea07941278c5885a34b3c7268e610a3e1314166853f12fa1c0c52842cd8f9a0bfc29a80f12566193c4be8979111a1ec455942c58f5a1e9c5bb82c508ea10ca162c0f119420ad60dd8e44844308845c084171731088620d842316f904c65ba841b16d90136110804d056a33cc098800d16524b9467593f919e21e8467a8a7319da0404674422182620cb4026800d0186339a080c42f0162131c28f853f0836158c41f88ab115a0b3492288950d3e088408042b5826201343d38cf104eb4fe40a34131809a33943d687a50f5633c467a8cf300af1f140a3404d834201340f88339259e051c29180f10a6a175c7da86c502621e9c6a18d4b00ae34e2098cd4118d2352442f815c80f70bdc1a2404d847609d403d400d809a04c400682b5021e339215ac2c5021e0ad2162c10f240601ea15ac0ef1a19003608782b5026201340068ce4856b043c098804d19ca346c02e92030f3a3462098c10f026109260778d988263) (ReplayFast.packedGroup 6 0x394414392e881db002c016805701da1d2c0f593fb139e0bac0f786c5089e04043d283a91b720416291895a820335dc64d8c13087a0a6c093927681db015c02e40bb81de38ca018ccf71006344200ccdcb100638f2005c5590476002c00c803103c20e52018c00b03c2006411d80310f5a02ec05ec29d00b902ee00c80310f5a1e8429c81308063006411d800b0386017401880f1097610f404880ed12ca1fac3f488150fba1cc405d8f9d2192190416b80bd0f4a0a641118e1b134602940e88c5a817b006411d80bb21920b6416a805d1f3a193c37181c3006214e425d876101da3eb400583f9039a23cc01581dd06a206a433040bb847600640e18031087a1fa439887eb102a01740788965012212ec29a800b01761e9414c8eef155e1b140ee877f017a316a05dc23b0386027c00c8031087a1f9402e80f112ca14e425d8761012214d4291800b1cc602ec3bc842f0d6e0f040ee8e430dbe305c1fe8127215d00c610a8d7a8033002c00c8031020a1e9c09a810f03862d4c6d285230976051c08080b1083636bc41f83e306dd04d608287a70f5a00c400c81c31af9041600581e10062006411d81c3014f35ec3d58dc08033002c0f08031001608ec29c84bb00321eb43d381048033020c078897901da22bc1f1801880cb077462c401992fa0ca429c836500ca10cc29a80a7155e1b143bf87830cba0a8c33c879506d6143c00c40a787c21eac77640658a46084a018c00b075a051a005c23b0016019401880a704da148c0ac87a70f4204d46ac4159806208ec053806504da002c2918981026b275c08786f2814f00c4032800b04761ce417d92e5014e013400681e702b21e846d88b55028e024c189813482b3370c4c68b5103d231f209ac53521c61052053c00b25ca0bec01880a70f42043c29181470a6a1e0c36282e1174e275c6a240a780164b9417d80650476148c08781470a6a1e0c36282e1058a275c6a0403180ca002c11d8031014e0bec0878135009a051c07892b30546005c33281590f4e31fc6d281bb16a505661f38b50826b002c053810f03da148c09a87a702b212ec4eb80b109fa2f920acc7a70a7212ec3b0841b173504d611d800b014e11cc08781ed0a46237409a89d7016213f45f14135881e2edc585843d012203c429a87e902b23ed43988446814f00c40058065047620440f382af26323c5c38e91ab0a0e029c02682fb03da4d4c97c85b90d7e4eac0b88afb17de2fdc0dd8bbe814f00c478b850704764c648d5871d00160abc2ac881103ce019423982fb25ca07b49a98fb525f216e435f93ab0d8a05c41a18523155e2f744eb8b0480630194005823b006204d4026800d028e03c430c8511014e1e9c6b58b5318fe065c6d240a78976148c6e08b511ad2368c47680a71b5a4b246c541358062002c11d810f0a4610f404880ed0fd21f740ce89d7026a0a7c683419d83f22d9a018c06504760674026800d006235a45a084bb062602c4291883f08363582018c19d001a0134005806504764b940f6814701e2002438c80170cca0d041a982f70492299c3f987f70fce206c468803117e109265a8841b16910676005819d049203b459584bb0162148c27e81ed17a509260ce823b0a7203b429184bb13ae1d845b2841b16b903b629180ec833b043c00540f99c321e744d7400b8a72019400587ad0f4203e46bf8131897609d43b040f980161eb43d380650a7203e425d8d7d020b1d8420d8e4481f3002c3d68065047603e40828539009a293c6874105820a03c40a34105820a2d0c6b981bb18dd041625d85230a721d844eb813081f3002c11d8473003b4ddc38c92cb0f5a01942ac814706764ce429a80f9013e114c3bf875d0eb6450c35291408017019411d801d0f4a148c082800b1aae268410a41058a461eac0328d5513423702005c52300ca002c40893190cca02dc124804d16a2368c2af80f113ee0d4a05bc52300d6256a005c0b711b2002c0a340b7820a051c07880b704a10416006937725961c6408282e10d8a4ce40ce877e820b148c70280ed897610da00ec065047614e42ac8d7b1a2e12ec0a3843d0a461d844eb87e90f9e10dc5ba88911ba600741ca8e631f5a1de40768e4d0dc63e743278351039a1394479861681db14d4048842f08a20414282401d81da14d411d88110aae4ddc9658f6f1cc21cac15184b30efe0f84050801d08724e5a1f3cda307a327dc63e42e1895e2aba162c47317460b145578b5084a32cec682804d274a350205bc06b0a460b8490183d1016e37ec1288da2816f12643f987f50fce49a41f38d6918fa36b405b89f7095e10ac41f43e79f0a261c70243d185e201ac5b28ba316a20a148be42e180d614e423983e707a210246d18cc105c23a72204c53909321fd4934844b095e10242168df1196e02dc21589f68897332c1e38ea687a30f441288dfa87a312643f987e71f0a0f4466543e78a460b145c783e7280222c220ec1bb1b950d1e2e1928b033508ee0f8823a868312ec29185390ec2158c02688ab248a206479c8b13168200c457d423b8476047422b87a50f560d1c6e283410a6641ec20bc953087a0a643f3884904d6078c6ac434188ae04743d283470a461eac6e2853908e63bc49e48913155e1f9c36288ad0ac6273c3d288db06810d1e22c84570f4a047425d852303d60d1c30d81470a6a))))) (q (q (q (ReplayFast.packedGroup 6 0xdf46b480a7258901ee06e807b06f636d203dc0dd0a56028c6bd83090a8a02c40a587f30fea1f9c93481191b861e7c08a8dc118fa09146cc85691b46143c7c48d8b06d212fc24086e309ea01ec33b411990ea037208ac79f01fe3702004c0090d19043e00488ca821b0024212410580121eba080c0091bc103e60048ba081df002471340dd801236ea060c00919b102f60048eb48177002474840b780123a3a053c5491b45028e00481131b7502867708ee50f46392204ec4b511bd026e14f80e6810715241a340799f1215a202ec0c902820a448ab80af016a2dc202bc2f1079a234a028cc0d181e0b6c57f404f8a5e1632026c3291145012e1848baa806b002401a40418cae1c1a016c09b01ba00b418c8399242100b61d293de802f086400b402591a2358a00ec0a111e5006e3d18ba280334f6c13e40179a2e19ac687400d8156006a005c28505da3cfa004c00b003200240e1801d001a09b40a386190aa6005a006c01903da003200bcdb50f4e36da006c009003a00344b8805d01e20a6c025804d0a46258c020400d803a002400c800b021e078400b811b013a10f430c87e50aa649140068024802f0064004801d10b60bec103802d03ce4be40f0831f002e21140b8402d840e00240058283003a0aec026897106fa00b2026c01905f6002400b805d01e214d4025878305ea10f404881270d8a49da00bc01906fa027421e809101e214d43f480171f6a1cc4362804e808326bc3d080f8805b313c3d38c4c804b00240058d4b0f4e352200bc009001621f2006c4991871002600c81ed00f20064020802500a2007400b800b03ce0784016800d009a108417d92e5001214d412692f90f06015c051876710c61a4c041807d0492087c17e40a38e3e1dd42f181628107369c3d08da280f30cdc00c4057924a1e8446140518032043c17d8041004a14d43c180090e3e081c0788fad026e007400b81e106620cdc12680510846253c291809127ea1f94922849918821e8461e405184c61b142c4820700a212b43b381710a461d84110805700f2101c69b87a11a7501e617a831301224fd43f287e9248a1cc408180a504f607d44a4405782ae257c00783f3040a0be2028c7750bc61baa020c0170032002c00e82fb25ca070c020805d0a6a113c3c1843d0d8a1fa439880f103da0cf42bc804f85e6049c14d821a808336d43d08db8802f00640058a73028e007417d81ed021e0eb49018619001203c495992f90a6e1c6432080170bba17a40208db518f201345a681bb1b3d010639c8041128a352469984c711c901069728041055e1dd42568171189a239461c40418ab2013c0208cc7163e213c644404f98860d0c5838ac5180901060c682f5024e068c40b87c3087900760f880198ab200640208395003a1e943d5804f0c9203c420b8dc4809f00743d280410032002c3d580251df900760278041003215641ca801d0c92110a027c041003215641ca801d0c92098421e87e9112202444e786c50cae11049d7893308a9010600c800b023a01043d687ab1df2015c0278051014d013e020811d0f5a006402b80f112f2002c3d58ef906fa0b4c457404180320474005804f0082015c1478051841a00b2020c00b00320474027837d008201e429f80510f4e134453b88ae80a314fc6ea85952589010600c811d00ae081c005804f06fa4ddc15c81bd0106014404f93af0122447c24b804081071974327859680af006408e8082809f093c72a403183c60d3200ec00b0145006602b8019009e00740e18214803b006402b804f053200c407889650a6a0bb43d287ad003a10f43f3884904d6355c05b8f8f126d02de21e87e90e62148c1038555064e1a6c0868e1b014a1c6c27d86c5095a08dc48d404f80321eb400e805700164de42d384ef005a1994027804d16a2368c2b08d9901e20f42027c01d09de4de400c87ad00ae02da018c0250039006602b8031003202f2018c019003a015c0059379005a35ec6b9937305aa43246ba84ef1686247c6ad841b048d00662ac8115003a006402b805d0a4610f43f388ad009e1f94078896500621a6c1fc896303ba305a027c04f0f42391c20d8563099e131c716817b1ca100c61798e631a2e1de418a818d010a07dc34d83f88033081c00e9379123e13bc9b982d52192009429a87830d8a148c22993f50fca1fa49228731017600c424c801881771c6c5ab401d80ae002c05d801d0f5a36d401681192406076c320838508ee334a05dc00b00ae17cc00e87ad01de0e141d680c11a91007600580570be6395405d83ad01e2344c71f8c9b0cde00744fb8b708177002c05d40ed95be049c16583ae8147009405d405783c6015c076802501461e94080804d0bb6273c14c8d4503de1b147bc8be705920a4a080c057001600b407681eb01461e940c98101001a2d542ed85230826369c4f188d08203028c060c3070209028e0768101004a15643a589cf03de045416b87230182203407d876b0145040607680250202013467b85db139e07dc143930d1a210406005802d01da07ac09a81011686356c63785db14ce114c9cf813a820304d402b800b005a03b401281eb0bb6273c362810102622d5c64180111b9504d6005802d01da00940f5800d0bb6273c04f81ef0d8a4a3415b813119062ff404885f68263148c22993f50fd21cc438d41019bae) (ReplayFast.packedGroup 6 0xd3202ec05d06f62dc202ecb7708e60174124c79b16f10176596854f023e021c5ab82bd00b907b611d81b101e200d408881e503b6079c178830104a207b412482a100ae2b2c1268b8921921ea45c8424d84a20bc41508acb00ae0c04294895b049a2d2c86487a916a509360c892cf049d0926128824905e22b2c9f687f30fce09b41308d1d03224c5c1dd41ed84a207b4124824d185a098c136c983054a0644619426380ae0dec615424d84a20934131805717ba0b6c61b42638a5e09840c887cb0755098615287a303ea047c62e424d8a52256c967837b17e50926581852912b62bec0c887a9161907b612882f1054207b402b832f10921f9c131826104920dec126426381223474130cb8b06f62e22128c30304d2061a126c2a1049a064412887a916790946150830700ae093e3d48ba4849b2d2c594830700ad092629482a108ce015c4ad8b9f259e2d320f6c2a106020bc41848f8f00ae21243f382490a5234744ad808f049a093c22787a303da3b92127c3090a52256c86492cf0f5236da126c37b0602093467587a31a8a07b68378269023e0b740f6424d85b61534297856909ba1ea4763424985e20a847c78847248a0c2402b830104920dec69384991d31092675190c90ec9078618381e084770c0407881eb017a00d408881e503b6079c1248c1716ea345c18985290a5e1e0c362823b1c9a1bc41bd807b27fe395211dc3130a52024c51d8e550a9a15a426e84db047639841f28e28849303c40f580bd0a5200d408881e503b601ac4ad807b03224b3c1248057054a0a8462c42499dda311c153813a848f0a8402b423d86f63b3211dc7db0fe63ce472a837b09ba136c72682291c52024c56e4239a3fe47c41ee909a83671a4c03b41b1836206cc01a811103ce3c4a11bcc0d15fe2f5416d8c0e84530a841538e60844303244508074843f30dc61c8c0f085e24ea0b9c13b002d043e82a9031021e417a0a6c14d1fd6435c0b290cc829b05347f081671fbd05360b9814c843310a42f486910c760fda10ac20f07164182053c03f080223ac053421380b24fa49969028841f02a410583a10712414a105c3a50746082a054c0a923820e9c1c8921a814f0e34053413b80d60bc41978847109249143f388d31746350424c8ec4821f1004087408382763a4a00bc083002e398a106c1f50471067615e8fa1057d02fe0ce80bf10e20fea103c2a1054e0a446ea4205a3c247cc1ed909c83f3109c0578b8a83ef07dc15082911b9107de606828d180107d615282a1051a30220f6c233156a0af20f4d1f7213e0f6c8f241e186122be20e1c7730b061dda0d7cd1106262dba0d4c2db1c4106968c58f5b02c5068e730834b083e482a0cec0bf033a0e641c09052833b41241c69204832f08a42d485908107005c1078d1a805738a470f8d0b1c42020c5b4401d803a00aa0b1d30506be492c11e40ff97221e7c5c940e1853e4cfa05ec0bd01c2044c71b40e1817a03fc25681631d4e13542718eaf1d760a940ce8b8f01c226aa0b1c0bd11a61f9492281631d5e4fb40d4416385e2058c75e80ff017a137475d811106fa2e3c1a78df082c703fc0ce8b8f032e02f426e84e31d5e3a9c54293ec81ff3a740d18ebd017a058c2958111171e15a405e852b0a1e153475780b127da1fcc3fa8813104a20cc3cf8ebb219203fc3718f9d03220b5c65b897508de190403d8011011e0a643ea89a31a5637c40e88c3082c702f475381a50a9a15447578b8f021a058c03d81911d7506a60888b8e834b422405e41a3817a068c5018ea6834706745c781a51d76068c9bc8d2b11a61f9492284991d3906960ce8b8f03460df46f882f1069d068e05e81a311fa069475381111d5e12d46f8828d016a2e3c2a285d4834b280c05e41a39d5e3aec0b1819d171e0384420419d822202f20cbc79f1d75064e3cf8eee82f7024c420416381e6056617882a5159503ce01a8111174604c43cf80f3177212cc192853d00f5039e07384f308f1055e29789f0828f044401a413b8f521e8c74b41358f521e6c716413185e228d208ac1910069043625a810c818304c459180c1022a064403d41318222030208ac2f5022a12b426e84e319a6332c0588527042213f414c8bcb03da327a08ac13119963e143f29245022a334c9d28139191a23f467041159f0a1f9417a854d026a02940578115191904d69228f4519c223f49bc8c8d18d207dc14392c509fe4382098c13120da334a098c52b026221d4670413181620c5c09c93ff0fea14a43ee8cb70dc64b9464f8223034a12fc656411d996204e4654411b8a9204ba081c54b062e222c081400b815e002c0d7843e823314bc3e5410d853202544d540e181224b3c03d4075821a01d407180e11fe10436804916101be43da079c0b1016a2d9206ecf5701a23d92053c4010219028e35783f480f7037403d811116a101ee0518d7b061203f406e807b095a029c6da85450162052c3f987f50fce1f7493488d31b5a138c2708dc11b161e7c1528dc301d203cc6b480c905721bf48af838d090903ce06e80cd0dea03cc6d140a781ba01ec0518d7b05e20dec26e8dad1b820a944ae879f015e370c1be8d6880f703740518d7b00f636b446987e5248a4fb46da854d014e370c7a288070f3e02946b48dc1022b1c8c56740a7814635ec03d8dad11a61f9492293ed1b6a)) (q (ReplayFast.packedGroup 6 0x60c6ca4033838a01540b8830300322c0c60682f1185a09b4565401980322bdc57f86d115f100661dd85290032038c7a287f30fce4f9c68e8bc0802b00d40808133001204640a3800509ce028c32c81ef014a078c25693330cae07c4329864b039a190449781eb0ce214a409b835500320a0c3b88015038a05c45eb8c0b0da22f0a00cca0b08f2152c2a28db8802b00d408c81470012001c02081e30146194c32581cd0cb21b5c3be81750be2055413780c5018e12a400a4009806a0404099809f01461964099803503de078c329864b039a14bc0028009038a040432b84e722f64ccc08c81f1017e19c40c582f705e2324a004c0fb0031001605181330cb200d40f793330232040429786530c96073411f80410e7215a4287809f0cf605d4306800500060dcc0aa93c30be200b49278008800b028c329864b039a00d429785690a1e19ec0ba860d0ede1df402081e30eea04cc080809f0a2619640f793330232051c11f8739011600cc12b800504b900ce2f8837706fe002600480332282400406c910080670eec8d780df01aa403a004c009077646bc06f80d5200a059c8034009801200cc85980d91fb900ce02380331fe63fd40b385a3029100ce06c8045235e4204173911280133fc487a9079220600cc8564005806a028c29785690a1e19ec0ba860d03c6194c32581cd0eea04cc080809f0cae04640f881470cb21a6416f8199050200142f793c3077a02fc33881eb011a42b487d90fd00124402045c25f04b2031c00ac2e9002a066202ac1c504fa09e402a808b018d038e5fd82991835028e02081e3006a05bc45a87850d6a1da40514041808200d2051c7670eb60b5c16a861c811b22841588137023a02c43f98e25150239f2020c6af008222d43588f9d014604644ac83bf01c60232020c52f116a1b843588f9d014615a408c81910e7216a4020835d03de027c054867103cd028e05186ad0ece22d20c5c4e309ce12b497381910d3204440f5852901ee1f943f492450fba047487d910121e606d4072411d826e228449780b1023a38946c383cb183d04de5808b4516d203b458c40a381461abc45a40a383de1ce40c8811909ce138c37086d703b61d743b580a30a5e1abc3c282d5114608b4973811109ce16a405f813705aa0b5c3b5875d0d8a138c27384ad0692492c9ae80070c0a03ec0b8821f03da062c6088c031886261c58241ed95f62f445df801117f5062e5578c0517be2c1c0058c12814714bc357878505aa0b5c11686c525ce028c09e835d07ee18ec1ab827902e2062c5ff8c1d17d62aa460540a38d5e16a40518671013e07bc0f3c22d25ce1a6409b811103ce07ac0f6907f07b241f20f6c3df07ba44b20f5ce1f1cd236045bd810d1cd5079e89b9149221a44f489881b50aba3f320f2cc29186a2f645e280111605076e3708224839f31c410e8d80836338a46498e21073a387a080c4e30d0903f60d88dc7020204445ac80fd039e378c9738c4b190a33e40ed8dd90f8a010c1608dda83b7040407e81cf1bc6312c67c92e7190a04445ac83c71bb5073e07e810102222d640d88dc720de12b40e78de5032204642718d5d0ce2196c6ef41cf83621ea46e340fd8362371c080811116b203f46f341b18226040207ec0fd0f3e379408081b1032235720d8cb5902021e8c6f18363023237740868dde835f049c0ca41ada49a1c6a054c0a9041e082c10a905083470cfc05880b516b906760fc84271bd905be297803482cb10ec10180c6823f004c0f9410f8c360ed43ba882f27e1038e30d85e70779033e048807a810f0d748bd883a80df378c7148e8100cf0c1402b405d80ba019c8a680d92029019e06d80e3200901768a9918d01ae4072021c8f10c11008e32e8750802707b411d80f1006a04440f281db03ce004c0c8931725ea114c362811900a2010c7c287e5004649145ea8aff1e72304a021c191023201445f4804319c9014671881af16de35d48518e48808706440118f8500ba35c2011c1910fca1fa4021924511220a6c1cd8d770046014202ec1911f0a0db416d8d7280a3137484440438fca1fa492287dd11222b741cd8023211213741f840238a9a0d345b84013860200d40f6823b036203c408881eb03ca076c0f380131a322f541538f13035a197c011879b1a36153c08f819d010e05bc0b886a31192033a009c05d00a20c0429787830d8a068c0098b771c72393c72b83130a522aea009c05d00a20c0478980230cbe06b42978783054e010c1bf8237114a232431288c70b124e142f08591002e033c15e822f039e097c0b28fdb1fde408c0879011200641c482a806f00ce045c009416584a205948ad80d1222d09468aa80d1221d08de2fd8023046e1594128811f033a1e3a128c5fb0d26005c878879b07de2de211bc52f20de15a41de8973002e07148ea91b702ca41a2021c62b09da010c837802d0269068e180852f0f0615342b484db0c56010c0d18e391c62387c2fd82a701260184128903b045e40020d1c62b046e38ac2fe81a2846f18ac2fd823703522da2128c09f057e448211bc061083e416a02ec05d046d09361bd92cf1826275c5f4405d80ba09346868d190a520a9c1bd92cf1a260f24672424d80ba093423a8e38849b017496782a7062609346b88091267e0dec719424d86260b6c6b9852927fe099c3f2924506f6) (q (ReplayFast.packedGroup 6 0x156019804701de015429580750f96010a03ac05500df002407e804700663d7c03a40558066011c077800901fa388c037804304120152037c0470066046407740098012010c023803300ba2da42a5806f1c4a02c437c83670982026c7118075a59e35ba037c047006603bc02e8b690a9a01bc26a8e230a5e01d483d8c9302ba1f9492288e903c6342c03e8e2080eb00cc0238e29008e00240218789026901be0198047211203ba004c047006601745b480ef0322007448687e5248a3d1405281391c4a1c8c26e8008803b00cc023801d01dd01760198047022203ba029c09101c1011e0898034806700cc03b8047028e00d447e8053032203f427184dd0e1e027c338828d0192228487b40478066011c02e8d23028e2e1434c8e7b0d3a27dc03a4053a0de00d2019c047006a014c037808b119a00ca045c053006a048c037c053006a01bc002808b1d0e1374837408b80a601bc0028e81006a23f407e82f1008101be0298047000a3a52029c05d008e010c05180531a463a14183809c80a7028c0218035065a023483784ed06fa0bc407e88f1065e21243f3806f13b207fc0458245058e014a037c32d00dd028e021803501460a94046837b02220bc41978847248a02d4743814b170102d601a92cf054a4b9c1ad821701fa022c15681ce814700d42978047137e00ca04ec2a500ad0236183805d006a0c240888b2e811700d4973811116320bc41a78ca7259e0dec63891dd195101de3d4804280bb00d4045854f00ee0c2402e82ef011a010c9bc88fd021203f41468acb00ae39f2046c7a9006a022c62580771cee152401a808b1896153c02e82ef011a010c9bc88fd02123a1c07e80411d0102360458329006a312c046853d1b1502360458329006a153c3ca86f5189601dc048812f108203f41be8e86811700d40238033065a046402181e3026a3a52043c023028901de02380770d2e00d2041c21d05960c8a03bc035022200d4625805d17022df43d48043075a0e745bd405d808e017403ac013196101760a380350a9e312c19487950dea01740098cad0f52010c0c8937911fa31c46548ae301f9017601a82691631011e3d18047000a1e7c0214047806a0cb43cf8043023206440888e871b162e0400e804680ab010c3cf879b19264b9c714404380863a5c02a805d1c55015608980b6808701540098caf1706010c73780b700ea3a4c6258d21078e39e203ac0431cde0e7473c4043970602dc0218e89022638ac184906f09da4fb4967924508923632021c0b70086044c7154043816e14b42a6832d00ba04441bd85691d2e2e0c74184ad06fa03f402182f113fd01763c4808300ba078c690405d80aa2e0c05b878901064b9c65780111cf1015608880b6809f044402781131c45013e002804f022638a470f8b690352342a027c191009e044c6b7404f8a4e14bc7c287e50fd24914448805525ea23bc180804f254a044c32686c516d238b40d692d71e8a03f471280a50e42054c26e83eb10d9015608980050361014e6c08f851cd101463d1807a803b064400284e320de046401980511f3a1b8c271906f023200cc0298e25028e2da400e831727fe0a0c14385290ee603f470f86e70f81007608c81911f3a1b8c271906f0066014c71290c916d20c5c9ff849b0a5203f470f8fad0c9e25d40e6801d01f6178c3b740538232432417580050532014c743811115962e02029c4e320de04643d1803280a301ec3d18d6e808f0434740403380663a2c05d852f0322363c04882f5008e3a1425a852711a22abc21b87eb0fd21f9c36280fd102a1f7439888491d1a4bd445a87831c5a32c432082d70532088c1358297014a348c0e88c26808f02ec0c88d8f05ea4b94716829915961a5a020c0b5051a0b8a019ce8b1d2e00cc71680bb00821a5a022c85911a10106420817b01223a149678d8e8067044c05d40198a12182a004c54d159d0016002803525ce064408881190192002408981ef056e090c019813d008a01d40208018808b00cc0048005006a090c0c8811303de0adc04f802908c60d8a020c05d000a00d408c92e70322010454b807500ee06740d184110806228430d88628067002400280350486064408981ef056e41bc08c811101924b9c0878363013e2a5c03a8221033a00b4208925d03460172004c005006a0644297800927b60bec2064009800a00d427184e70232044406492e7032214bc02287850e961e0c043876703e2078c0f79333008e00cc0b88379017e07ac33888a10011011e01a8191013d00ce01a81ef03e2044406483bb006606740fb90f6808b001401a84e309ce12b408c811101924b9c0c8804105d60bec24e809f008e1ad432b917b0efa078c0f7877126aa4ccc0b88033033a07dc0224047806a1d9c35988b480670eec004801980322bf405a8b06803302c40578c04802b0a446ad400992d643f2002c0a30ca6192c0e680350a5e051c00280090c1a1d9c3b681750f06080416a827904f6014c0b24009814600d40808657000a139c8bd84ad026619640f79333023207c40a3852f0ca6192c0e68641125e078c00480a5002a02fc019828327b60bac022804700a20d5400c806101d2040c3ed87e71229014657f8b7116de018404e4047830e0cbc00c884b00c22192022c047030e0cbc02288490c3e2e22023c21100a101165658c2d1d46) (ReplayFast.packedGroup 6 0x249c83781eb16a60a641698b6708fa07b400d84e101a605240ee8335016a08745c8414996ee2d4c14c8b0d057e05240b541ed808e051c5bb82990026015c164833507a6077444d41eb808e051c5bb8013164a0bbc01a82ff259e215400d804116cd02d6023814716ee0cd401a854f00262c9414c82d300ae2d9c00d847d019a239c0f8407983ba055a026c1ed016a004c0238ca105ee013403c92cf1c9d01e6468806f8fd222440f5839a809b004c0238ca105ee02c46be804d00de393c1088527091e275c0ee8d18809b011c6be80350a5e004c03c87e5248a04e40a58f391cca0c0c68c854f009a1e5c0ee8ae903a630649a68ffa80f302440098047006a14bc8e7826709ea05540268e6502721fdc3fa88d70fba49a40f8864103e6138403c41f3862e02c42a2811d01ca054424081190f16044435541f1806a22d412981d082ab19741ac81550dda2ba42e241ed816a011c009830927da1fcc92287e7108e142c17888d315960a343d181f103da123c0ee8cf3037636920f6d2cf1de207b470341f198fe4b3c66641ed864a02fa05ac0470026398466f93ed05de1fcc56587e7016a234c9678eec818b03143d4824883d71b1407741e789b604da0efc64906b61d2c4e7865713b20aca0edc2430069074612d8034839f13245d541c381b2070a0e6cd770d8e39220e3ccd7043a3aca017cc9b194232646418b17178200bc63041c38b66188a06cc5890afa405c06c41b5a70a4cd20d8c0550116303a0d6c2a101b506a681d813323bd028e8fb9041022247b2021c2050146010a0d1c28d054a323a0ced03f23ea04448f5419b826e02ec71741998126006a0b2c16520cd008e7d681151f3a432427186e312ea07f432782d7004607343e8418b800a062a0c8c453013e1a9c35186a9221a443c413910a8317138c37187d30385060e027803309c64bea00ac01517fa0a1c5f44015853600520bdc4a30c5905d65ba8e4d04e23982070c0e1138105c6153862b020605ae02a903a82cf100c1ff8f71256a3dca0b2d05b07ba3f5a097c18d0336207405c4113807220b2083cfd31faa0f647ec86b31fae00cc0b581c51f9d03e661f8bcd17ca004462e40db81b6015446f401b81f2059c00d812f174a041c5d1811301f104be07c88fd16be05c45b78013163a04bc1698b4a8227044c3d48b6e825f041c5d1817116de0454127401b974e006c083c0f9025e2e9c0b28b1d020e059a0b2c17102ca2dba0b8c11301f104be07c8013163a04bc0b3c11316dd05960978ba7000a1e7c5d2412f81f2312c59a8307000a2e944ec82a5043a10d45c4410781f24b9c00d408591f620647c8808480e7077c23e81070cf1013603980131942153c026906f025e11f429d8e450d1206ec68c404d80e601340abc2b51a3104be493854f00e614bc37a812f1cae122c3948597272e09fa097cdd507d2151443b812f1c9e4b3c6be41558cba17043bf41538b6618b20a4c15302922c3206ac79f01aa4b9c10e8cc28187030c3af88b5202e198c2c7873682a7040c0808b0a829300245db406386fe018a004c5fd001104f61cf8008826f1064004413589a60022099c399001104c61cb8008823b12fc004411b897a002208cc393001104461c68008821f0e1c004410d87020022084c3a50011040e2ff8008820317e400440a7871a029a07ec2f310c103d617f81a481e305bc44640ef82ae00d205fc53d0069017e05f8ef8801f003c02f4007800e4c42070c81d0335037e34a867281b7132c004400b80163984146830f259e015c776400b9cc201ec06d8f0501be002c6aa40df806a013437a811b1db1036e03d8e61061e1c4c403409981220c3c05780db09e6026206dc29f035a11e439f87b481b31e1418e877e81ab1e7c0028e9e81a7177429785b30aca138431186ad0efe102c22e9396818f1a1c72c402d805a0efc00440c596ee1e8c5dd40bf8c66395a05dc41f001102a611480a8816f034c06d80d71ffd02d603d829f05323982054cc17054a3162051c3dd0e19025e294887901e902360988eee81170da4004407f8982245a03bc091012631da03acb171942328c1b38c9880df130425a8e4e80c340d48ae80d122350176103820c80ab0184004404f877a02a40044043840a425c1ec909880670ee405f8008805704b4066401d92ba1d1407540098066011c02a8e1f0a5203bc00492cf1ade0074021806f095a1354712829f038e051c5b4400980aa00cc02380ef1c4600246b7805d009e010a004c033008e015407780091c5a14f40c88329064a0cac02180fd16d223b471281ff015e00aa037c033008e03bc004906f1c5901760198047001238b41b884b301fa0df471240558066011c07780091c5a41bc01980471c4203bc0048e2d124e14bc2a78055259e13542718d6f1c4a010c15480fd019a11f4151872b00ba4e5c2054055808e00cc71184ad01de0024716806f1ade24343f4889100ea10bc71284dd06fa015402140758066011c0378d6f012e149c07780091c5a26444a086c500864bb47d6828905aa01fc451406f8066011c71080ef001238b40788c930c9214f471483290656342c0dd8b6880bb116c1d8405586e203f2004c033008e002407e831100aa3894382805d16d201bc43b8e2280df01bc00e804280df011c019805d00de2da202ac033008e03bc02a811116d1)))) (q (q (ReplayFast.packedGroup 6 0x11c009800103c62cb40f78aff006a153c00a80b518462ddc08d805502060a9c00c80e90fde033423e88e7025a1ac40b28b6a80331f6c3ef87e70e6a4efc0bb8b6b028200ac5ab4015806a00040a3804700262c5c0f78aff003612d4049815d0fd21f7400c88fd002a2dda00cc7ef13522d5a000c001008e00740a380190e722dd40628015259e2d0c14f84c1004e0c943f78b570dfa039a013c001008e00740a380190e722dd40628015259e2d0c14f80350a9e004c58b84c10b0a228c3cb82d70dea179407380a50fde1c9c0138277057e07745968227010e2daa013c0350a5e051c0238013162e2dd40e98b2d044e08645b5401d803200042608739028e011c0098035054a1ea43cf80f316462ee4967854f00f60b4c5b2832510aa033423e82d70dea039c052801d00d607740e988c0803b1cac393821d017a0a8c0a240198002056405885450002011c00980270032328c17b803d1afe4b3c00e8e50807b02c42a284c100a6024414f807f01360b243ed873b2581006601a854f0162151400084c10032014c04d830326c900662398147003203240238001007a02c42608739006a01049678d5b037a0ae437e916122ca13840bd810122c5010600c8035008e000401e80b10026010417f80ef017e2214362830307661fcc0af839b193234440708e3c8083356c4768d748033011c00080b10a8a130401a832510aa033405f82eb0dea006401a80cd0e561c9c37a8047000200f419280bf0a9e11f449380b10a8a130439c8013013631bc837808709c2034c6b8810100e202ec852403d804e000439c8147008e00d4731803d00f60bfc967885502e900f605885450982026404d88c51ba5009e00080470f360c5c029836700f64b3c726402580aa03a200cc09b01d635d200ac147008e004c58b84c1003610bc293809312824f9c0378b42801f10bc4688f41090100060268115000202c40268473008e004c01a800f002a1e2400c84e321921b8c7ce82d505b200940119017250a25d409c81d90fe607543f38345004e19ac85f9175080245ba013c0c1048a02f2011c1dd008e008c01a4025806a013400c84e30dc600543c4800f08e600040588047023e005c34980c3023a25d48bc4019802a003c02680350002011c2298019095a139c01381dd004a10bc058854502721fcc3fa815f0fba49a40728481021e149c2284027895a011c229831701621514505803d085e011c22980b10a8a04e43fa87dd24d203940d8848080330134007804708a6000400a83170f120064141802703ba00f429388771f1628ea01ecd7505363042013c04708a6027c01284b5002e1a4c8a24025808e004c7268c991a2206ec71e4019809a003c0238453013e00543c48001028e006401281dd0562447c25a8169036500960008015062e003c0588545008e009c25a80251ae9009e2298a0a804b00d42978013269a003c02380150f1239346088c99024e064402c4019816211cc06490ff096a35d424d8dcc802b003c239804d006a00040588147008e005400c88fd016a032404f845321ee1c3c8374019802a01340008545001e006401a80b1008e004c7318ca305ee0b8c728802503ba306c6c480231c75009600980471946398c0128d1a802b01340008545001e006402380130536005473180e303ba346c65180258376391a00ac287008e00d447e80b5002a37340ee852713ae33da00cc047002600d46378d7f05ee23f405a8d5b1aea092c962400f809a0004009803527da0bc43f98acb0fce0a3414c807b0f4600640078c80803300d447e80b50049003e14c82830a5e1c5446882451b62367427181550dc63e7432787bc8003013408a8000800f04dc5b64001809a11cc0a38047006a001c00d809f033212d40008b751686003c5bc88fd01921fbc5ab90ff050e1c3c87b400f808e051c5a1801b05862d5c2a18013162e0bdc0cc800f0c8200d429384b506da2abc3f287eb0d8a205497682d500322bfc07e81270536063a00cc779028e011c0098b1703ba0ac45968315031a19b40424001828e0134003801b033200d41788041000201ec5a087a311fa2d52000c0350a4e234c3f4889126fa1b1497682d70fba1fac46b8815096a10bc49d82f10082003c320852f028e004c14c895b0446237c16582c9060e0c2c05580b3004e0f4c08b8019007a069c03681b700021f244838063020a04f43558665093a2c3c0ee8186807b2c9c5888af7061a2c5200cc52712b60c2c14c88d30fd21cc43f5881505e2051c009803501b60a5c2268b26801f149c01a852f116a1e1436282eb0089001e003800f008e047c01a80190047062c01182b680330d8401a400f816a00d42718147008e004c86486e31f3a0064a0482eb0c8209041458349011e003c01e8b6d16362e1c1508082807b00f405e8b930f462daa01ec529078603dc04b87eb24da1d342cc400f95fe2c2c3d18b0e800f02d40ee8693001e0a0c01a84e308e6004c003862124ca00f49f04007801e077405a803509c611cc0a3811d0706051c0449065000e035c8bc400f83ba02d401a84e30a5611cc0a386e31f3a030c2b48019281225cc145939d006e0e0c007812281871b8c01a80b509c6004c31081810e861dbc15880c2824711cc08e837723fa06240c140b5824600d2026c147008e004c01a804d176e2ddc59280c50a9e) (q (ReplayFast.packedGroup 6 0x3982005c0150032002c0a38b0d03de2eda00cc1e300c9002e1848015001a000401a800b03de313c1bd80571891002e00080470026002c0178ed8802b00340a38013002a2c945e681dd18d60bc47c78847248a006200ac02b006a0054006814706f60114020803e808b051c5b3806700350106177800d1f1e15241608847248a4b1460481dd1a0d00fe5cd8ec7007b0c2402b402b802a00040a38013189e2eb466a8e0f03ba02bc6a580e11d9d00560068001028e004c00a8c4f175a33540ee80299a960b047674015847e1a640008147002600543d1837d00562eec671818d15a600a200cc499198500560ee803e801b0004023800d002a006401e81dd01520174627803f8f460df462e403d801a005400c828d0002051c023803d175a2edc5b3837d018900f6006801500320a340008013005200bc3d1802b037633540d1837d19c500be70c8ef919be35541be80111e0900ae6a58d0706fa1e8c6ac40299d9e3b646fe837d0f463b7200cc015001a051c0238013183239845bb8079194100560068147008e004c152829f002a077400c8b4300f631bc67281bb1ae5006600a81dd054a00340008147008e004c00c802196e2326c72a863f1a25006600a81dd001a006414a82a5003b011c67b80131906374c0a3841d16ad00660068015003a006419281dd0d260a940ee804700320c9400b803509b60b540fd828309aa06940b780130042035c014859b00664f440eb85c701b20f3c015920721ca029c907402b821e04cc90f4029a2ea04cc8b54021a0be41343a2810d20e2124c82a401d801a005400c832503ba0a94023801d0d26005c3ab906521de42ac06b803f004245e4031826f04e61f248e880df2471007609a8693002e419491481090266044491992150216489200cc1fb05060064433929705fe127c24b804f030a4f4411a82330c5a1bc402d83b6803307ec1418035029e05e40bf82ff046a08cc09087450eaa49cc3278639005208c418d8fa91f8a3c7426d810f09263ec200ac2a5001a0a0c0008047023e01742478c13064207ec00a872d0ff61fb200ac047001a0a94054879b18350036000804703de01740068c1306fa003e60d81ef008e004c5e081e317aa051c57f8011181d003602381ef00ba078c000814700260a945868c4f06fa03e2000c019003a00040f7800d002a051c0078b0d0f3e2c3a007c001001a004c0a38015001e078c0c382a100ae087400d80ff004f195c0f8401d801a00741508019002a00040f181470026009c19a8b2500ae087400d835b1721009e00e8019001a0bc400682a1000200d40f181470026009c294802b16220c1c02b895b00364b3c589402b810608740768641060e49cc5944027802a00d4000854f03be130400682a103c6051c222832f00ae212c00d87dd1846085c2138024803b006400a800d0002078c0f7814700262c340f08af7054a027410e801b06b62c0a00cc015001a00040f181ef00260bc456582a50dd207d415083d701f100560028000801f2c943cf8b26801b00340588001002a3d143fb881b001d005600c8015001a00040f18035008e004c83780271945006600a800d0002078c0f78147008e004c01a80190056328c64c8c61003a325a015c0270a9e00ac6888c111c7a3ce403e89f70fee199440d847d05a23732015c0b10a8a0bdc075815d0dea1f9445192451215009e05883551ca206fc1d9401d80fa3ce43fa92690fee206c18984ad01621514239842f10ee120437a808b0b2203342738665261600ba00cc00d01623d143fb881b0002003e007800d01621e2400a800103c6051c02380130e720d9c03a8d11025e38f200ac00d016200040f181ef006a011c00a84c100320c5c7a286f90fea05443ee84f5003a1384012824d17a9007600a8739008e00040f78019001a4b3c15f848f0a8a1be418b80b11e8a1fe4481878d0fe61f9c260801303b647bc0b383448033005439c8035001a151400081e303de011c00c84e1003a153c013814b1e724b141818f3119ee4ec4451879700aa239c09686b102ca3432013c001006a138400a84c1001a02c40f181ef08e6051c02380130fe61fd43f387dd004a2f045ea8245181a065c60789f700fa022c33290bb00e60322012c2a70049007626080b106aa306c1d982a700aa222a00cc015098200d4295800d0002078c0f78047002615a42a78ca318360fbc83b8fe900e201547c48e3a802b00040028001001a02c400a80350a56078c0f780470026306468c8e651e72153c3f987f50ad2308c3f387dd095a01548e780e9050622a4103812d0d7900567a287f71036003e00281e3008e004c68c8ca1031a02e4722400d828e011c00081e3165a00545bc83150a861de40098b17031a07bc57f80350032006c25a842f003a2db433a82f70a4e024c0ae87e50fd223ec40c86b711221e340e481cb078201a41fe83c5080a11442ec86ff0286044c02c800d001d00760098047028e2c5c00081e3165a063400a8b790ef2150c00c801b096a10bc5b58525162e4efc04983230fca1fa435b889107aa114200cc147008e000400c800516ed00660a380470002078c596801516f20c542a181ef15fe004c58b86f900322dac5b686750f1a23fc41282a705ee19244e78b430d8a02440244019800207bc0a3804715fe0a9c0098b17259e06bc5a14015828e) (ReplayFast.packedGroup 6 0x3408a809f039e234c02b87e5053202dc9228f451b7100360018001028e011c00680171cae313c5d68ee3054200f200bc017000600040a380470026002400c8cc71c92006c184821d1d46007435981d08033051c0008003001200640f1801f004b02743d4804a803f078c0018001008e00d472a906f018d00660018001028e011c009801916e2326c0df834c8033119c02b400d82c207bc0ee800d0016000c0008147008e004c00c401d9c921ea47704017800600040a380470026005c0b081ef03ba003400580198042119c007c7a9001d005e027802d000600040a38047002600e40ea8017235e002c5838c1318860c2404e40178006000400b800b099a310a00bc003009e0754009802d00723d5401a80030002051c023906f002e1334724879f1dc9005e72b8ee30962015a00ac0571a79004602b8cc6801f000c00080571dc10026153800c800f0a840064003806a41b4003803509ba011c004800304520032001c009000e00d426e84d509b6051c0238013001e000c008811f00560af401782f103f60c8400f81ad006a136c0818055000e1354256814700363e3c426884b0e6a1f740bb8025027e0294140872d0325004601a84dd02c2002c0078003055607740a38009008e001c26a801302762dd464f8e4d04120072001c009008e001c01a8003001e136c26e852d09aa153400a8011006605840ee800b034249cc32780f1006e006441681532756005a01bc64f01ea0fb416e82e5091212344b7819d152e0ffc0304033828e011c009802b005e0bc40b8801f835a3bb200ac03509ba136c26a800700060024007801502c2002c0ee854d008e49cc077864f045603c400c882d0bbe177400bc5e10a2a028c3c884ab033a1e2c052808d002d00563158019006e049497d400f8012001c01a84dd09aa136c0a38047013e033c007816103ba004415c80cb02fa0df43498015003e05cc89f401f82123fd47ee881f2005005689d9115216a420c040914a802344747fb81330222042488c911b02164482007c0470c560afc890911d02123fda004c0350006137426a84db0012003c008805503de027c0099399008e0afc7fb90151fa201dc0cf8657207900460f7809f008e0afc1dd911d1fee04244e781b52241003e32480028013078c0f78147008e004c006805d05420a9c1be8ca116ee346472280111cc9000e003803509ba135426d80470026000c141800d1152058402a822905420a9c1ba81e31c7232840388106800700d40098015001e14bc80b84db09ba0ce40238009000613540198493092a007c15f82b9235a05f407d92ec803f00cc24a80ef01e208bc31b8489003e03740848040801f005432080090006001c01a84dd09aa136c0a38047002607bc0f186af0d660af415f837d02de07ec01981c1092612540e280fb05020c0c24486370f0603c401d822f0b8e003c02a814d042601142018043020600fc7224043a0923f5c80083db008638ba022d069209a3f6c0818264808703540498ec8801f078c0f781470026002c0f2800f0f3e020c5e7400f83de011c00740158012000c01a84dd002a06240198495092605f4023804324e60ae2021c52f01f61e1200ac047006a49cc15f4009806a136c26a856712ed000e003803509ba135426d801508ca0dd4443835f06ba45ec001857d0b7e010c11c8045206e2a5c08c8008808b04247e883dd2079010e05e81ef03c6056c1c7800b18562fb404a86c7224d00560038015017a078c0f7803509aa136c0a380470ace0064021903700aa3034615844500ad010e00380bd0d6207bc01a84dd09b6010c099810d206a17842d981d6808740cc86e91e300aa3dea00cc045003204cc098903a802b00d426e84db0026010c00a86b30671005601a84dd09b600cc24981e9002a01168ed9037027a47c200ac01500161d040d44019a06604248ef401582c20154819813107b240ec81e86b30c55002624a91e6800f00d426d84d509ba001c00c803509b6137402386990012047c0b0800d0016001c0c4854d002a1f5c08585df0bba06743c887a9002d005634c8009006a136c26e8047023e05840058007028e0fd49d585b10f5200540628ab30c45006634c8013006a159c0e14007806a137402386990012047c0b0800b0f5200d426d84dd008e1a64004811f02c2002c08084d50032051c00a801b0126001c89d40418066125402080d1225e04cc89d4019806a136c26a84dd0012011c34c811f02c2002c04f8f69008a00cc24981010d3215341998791002e00649164045845603ba020d173026645a2004c03509ba1a6401a84db03ba18ac004800b0f5200d426d8147008e005457f4009806a136c02384d5095a051c0098055001204dc0208c971c8a38f415381aa80830a843d4803e805f311c01e8b0a80130154004905a8057327c60b8e4d01520bdc06d40198a9a1e6c2978e4703ce15a200ac0350ace0dec00581010d32011c009879b002a006409b8c971c7a391c17b837d069e372a00cc00d008e006431581890b66077486f81d707de17745594019806a0dec0068147008e43a48f8801906fa0af415c81dd05fe49cc00e81250c9e02bc4cf917300664c9c0b14019808e306c0ee83ee802b1a644bb81c301b200cc93d859b1ed2066c89d905b01a245ca005c147008e004c0058c1916ee32840f781dd02ae))) (q (ReplayFast.packedGroup 5 0x4b3c03d8ecd05a60b0470683e31a91004601a80150022051c0008003008e0034258800f043a02f45d58efb00161e7c967805f004608f41608d48802b00040018047001a00543d4805e802b002c0a380010006003400984b10022003c08a81cf002a071c76880230582353200ac7a30019004600680010006001c14c811500a236e2007c00100060034009800f000e0a6408a8c78801f003400980030002051c58f82f11f1e211c922800f03c6319424c8cbc801f004c00680030002002c669800f0002004c0018cd30f6e0032007c0b50f523352006c0010006011c006800f1cad003600592cf0002000c0238147001a39540098c9b004238fc011839d1c65003e0018001008e002c9678d77028e003472a801319362dc401a879b013239646e7854f019a11f42f28727010e38cc1ce8e3e801b00040098003008e326c00581ef18264b3c0028d77091e049c0ca80271c65002e0018001008e004c01a80170022002c0068309002a331c7708da905a6380405088fd001d00560018001006a149c02b895b000e0a3403d8d650f4623f46dc400d8016004400b80030002051c009803500362c7c5a6852705a6256c0128b61096223f45d6400b8022005c178800d000600040a380350016077400a801b160e06b427380251759005600581dd0022005c00180010612005462682471dc1005600b83090002000c08a800700ae003e3d48ee28017011c008811f02c2005c0a380030002119c08a8007001e002a008c005002e051c001800103c6119c0088bad013a006a008c017028e000c00081e308ce004c003801500220b0400b8147000600040f1846705e20cbc42487e711a63b0200bc1470002000c023801316e2326c724815d0fca491401880010026000c0238c9b1c9205743f487bf11221cc43f282f70a4e024c50c814716e2003425680351caa005c2768e57001225741a788df015a373c063854f019a0c9423e86f5017e19946bb81cd14ae06e4360821b025604a43ac850108620b3c03185f50d4a095416640178002004c0018047193639240ae87e5248a0bdc0a38b71001a00d427380171cb2201c6e7801903ba304c06d829b022a35da00cce55023e344c158818d0cda11b200bc0350002004c0018047193639240ae87e5248a051c00e8b70801b000c0008147008e004c01a800d002e2dc464d8e4902ba1f949228019003b23f46e7867d1c7d006600080170006011c01a8013028e003464d8e4902ba1f949228019004207746098e550a5e04549a68d771b12049c719819102d900660008003008e051c0188b70802f0034002803520de000400180470142000c0a380010962) (q (ReplayFast.packedGroup 2 0x2a002c011000a00340a38003000200440f1800f000e00a45d64011802a00340058011016a001c00781470002000c00b87a9175a45dc7584017801600449678035002a003405a800f0002000c295815503e2193c29d87a91b6e0b4c7074015801a002c00880b5000e003c0a3800100062eac184821d017a) (ReplayFast.packedGroup 1 0xa1ce400481470002000c006801103c6119c007821d0016004c96780071b2a0b4c6f6879f042e071a003c011004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37788 : (runProg 6 (evenMask 217) (s37788,get4 s37788 0) p37788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h12 h14 h64 h72 h80 h88 h103 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37788 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z6758 u68 68),(R u1 Z18 1)⟩,⟨(R u93 Z1293 93),Z4515,(R Z7733 u104 104),(R u93 Z1293 93)⟩,⟨Z1984,Z5354,Z1984,Z1984⟩,⟨Z2649,Z5687,Z2649,Z2649⟩⟩,⟨⟨(R Z323 u8 8),Z3688,(R Z6910 u70 70),(R Z323 u8 8)⟩,⟨Z1412,Z4620,Z1412,Z1412⟩,⟨Z2211,Z5442,Z2211,Z2211⟩,⟨Z2817,Z5770,Z2817,Z2817⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3883,Z7182,(R (R Z746 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5198,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2306 45),Z5526,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3015,Z5865,Z3015,Z3015⟩⟩,⟨⟨Z1024,Z4350,Z7495,Z1024⟩,⟨Z1819,Z5273,Z1819,Z1819⟩,⟨(R u113 Z2508 113),Z5608,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z6394,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3561,(R Z6801 u68 68),(R u1 Z36 1)⟩,⟨Z1342,Z4533,Z7776,Z1342⟩,⟨Z2044,Z5377,Z2044,Z2044⟩,⟨Z2674,(R Z5709 u103 103),Z2674,Z2674⟩⟩,⟨⟨(R Z509 u76 76),Z3733,(R Z6994 u70 70),(R Z509 u76 76)⟩,⟨(R u12 Z1430 12),(R Z4647 u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2236,Z5461,Z2236,Z2236⟩,⟨Z2846,(R Z5795 u103 103),Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4212,Z7242,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5217,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z5548,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3034,(R Z6018 u68 68),Z3034,Z3034⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4390 u103 103),Z7535,(R Z1116 u24 24)⟩,⟨Z1835,Z5293,Z1835,Z1835⟩,⟨(R u49 Z2525 49),(R Z5627 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3272 64),Z6522,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R Z6837 u68 68),(R u1 Z90 1)⟩,⟨Z1362,(R Z4559 u103 103),Z1362,Z1362⟩,⟨Z2136,(R Z5396 u103 103),Z2136,Z2136⟩,⟨Z2734,(R Z5727 u103 103),Z2734,Z2734⟩⟩,⟨⟨Z557,Z3795,(R Z7082 u71 71),Z557⟩,⟨(R u29 Z1468 29),Z4674,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2252 12),(R Z5484 u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2934 113),(R Z5817 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z941,Z4242,Z7272,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5235,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2393 45),Z5568,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3057 64),(R Z6134 u71 71),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1164,Z4431,Z7582,Z1164⟩,⟨Z1871,Z5316,Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z5647,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3335,Z6638,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3644,(R Z6863 u68 68),(R u12 Z161 12)⟩,⟨Z1393,(R Z4590 u103 103),Z1393,Z1393⟩,⟨Z2176,Z5420,Z2176,Z2176⟩,⟨(R u126 Z2780 126),Z5747,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u12 Z581 12),Z3848,(R Z7121 u71 71),(R u12 Z581 12)⟩,⟨(R u93 Z1491 93),Z4707,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2279,Z5505,Z2279,Z2279⟩,⟨(R u126 Z2983 126),Z5839,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z989,Z4295,Z7346,Z989⟩,⟨Z1761,Z5252,Z1761,Z1761⟩,⟨(R u64 Z2452 64),(R Z5590 u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3086,Z6250,Z3086,Z3086⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z4467,Z7692,(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1945,Z5335,Z1945,Z1945⟩,⟨(R u113 Z2604 113),Z5667,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3437,(R (R Z6735 u68 68) u71 71),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R Z6768 u68 68),(R u65 Z22 65)⟩,⟨Z1309,Z4519,(R Z7741 u104 104),Z1309⟩,⟨Z1998,Z5360,Z1998,Z1998⟩,⟨Z2653,Z5692,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z434 65),Z3694,(R Z6948 u70 70),(R u65 Z434 65)⟩,⟨Z1417,(R Z4627 u103 103),Z1417,Z1417⟩,⟨Z2217,Z5448,Z2217,Z2217⟩,⟨Z2828,Z5776,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z756 80),Z3889,Z7208,(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),Z5203,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2314 109),Z5531,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3021,(R (R Z5958 u68 68) u71 71),Z3021,Z3021⟩⟩,⟨⟨(R u88 Z1033 88),Z4355,Z7513,(R u88 Z1033 88)⟩,⟨Z1823,Z5278,Z1823,Z1823⟩,⟨(R u113 Z2512 113),Z5612,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R Z6418 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R (R Z6810 u68 68) u104 104),(R u1 Z40 1)⟩,⟨Z1346,Z4538,(R Z7799 u104 104),Z1346⟩,⟨(R Z2055 u8 8),(R Z5382 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2678,Z5713,Z2678,Z2678⟩⟩,⟨⟨(R u12 Z515 12),Z3756,(R (R Z7014 u70 70) u104 104),(R u12 Z515 12)⟩,⟨Z1440,Z4652,Z1440,Z1440⟩,⟨Z2240,Z5467,Z2240,Z2240⟩,⟨(R u64 Z2857 64),Z5799,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z900,Z4218,Z7246,Z900⟩,⟨(R u93 Z1594 93),Z5222,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5554,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3042,(R Z6046 u70 70),Z3042,Z3042⟩⟩,⟨⟨Z1120,Z4403,(R Z7542 u104 104),Z1120⟩,⟨Z1839,Z5298,Z1839,Z1839⟩,⟨(R u49 Z2529 49),Z5632,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 Z3282 64),Z6546,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R Z6842 u68 68),(R u1 Z100 1)⟩,⟨Z1375,Z4565,Z1375,Z1375⟩,⟨Z2151,Z5400,Z2151,Z2151⟩,⟨(R Z2760 u62 62),Z5732,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z561 u76 76),Z3801,(R (R Z7087 u71 71) u104 104),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),Z4679,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2256,Z5489,Z2256,Z2256⟩,⟨Z2966,(R Z5822 u103 103),Z2966,Z2966⟩⟩,⟨⟨Z960,Z4254,Z7278,Z960⟩,⟨Z1712,(R Z5239 u103 103),Z1712,Z1712⟩,⟨(R u45 Z2397 45),Z5573,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3061,Z6170,Z3061,Z3061⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4439 u103 103),(R Z7606 u104 104),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),Z5322,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),Z5654,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3351,Z6694,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3652,(R Z6870 u68 68),(R u1 Z207 1)⟩,⟨Z1400,Z4595,Z1400,Z1400⟩,⟨Z2182,Z5427,Z2182,Z2182⟩,⟨Z2791,Z5754,Z2791,Z2791⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3855,(R (R Z7146 u71 71) u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4712,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2290 u76 76),(R Z5513 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2987,Z5844,Z2987,Z2987⟩⟩,⟨⟨Z997,Z4310,Z7356,Z997⟩,⟨Z1770,Z5258,Z1770,Z1770⟩,⟨(R (R Z2482 u104 104) u128 128),Z5594,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3093,Z6270,Z3093,Z3093⟩⟩,⟨⟨(R u88 Z1242 88),(R Z4483 u103 103),Z7698,(R u88 Z1242 88)⟩,⟨Z1949,Z5341,Z1949,Z1949⟩,⟨(R u113 Z2614 113),(R Z5672 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R Z6741 u68 68) u71 71),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R Z6775 u68 68),(R u65 Z26 65)⟩,⟨Z1322,(R Z4524 u103 103),Z7748,Z1322⟩,⟨Z2031,Z5366,Z2031,Z2031⟩,⟨Z2661,Z5697,Z2661,Z2661⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3710,(R (R Z6963 u70 70) u104 104),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u12 Z1421 12),(R Z4633 u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2222,Z5453,Z2222,Z2222⟩,⟨(R Z2836 u103 103),Z5782,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4198,Z7216,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1566 29),Z5208,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),Z5535,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3025,(R Z5978 u68 68),Z3025,Z3025⟩⟩,⟨⟨(R u93 Z1070 93),Z4368,Z7517,(R u93 Z1070 93)⟩,⟨Z1827,Z5282,Z1827,Z1827⟩,⟨(R u113 Z2516 113),(R Z5617 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6442,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z6814 u68 68),(R u1 Z44 1)⟩,⟨Z1352,Z4542,(R Z7813 u104 104),Z1352⟩,⟨(R u45 Z2089 45),Z5386,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2682 49),Z5718,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3761,(R Z7042 u71 71),(R u12 Z519 12)⟩,⟨Z1448,Z4659,Z1448,Z1448⟩,⟨Z2244,Z5472,Z2244,Z2244⟩,⟨(R u88 Z2873 88),Z5804,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z908,Z4227,Z7252,Z908⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5226,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u109 Z2360 109),(R Z5559 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3048,(R Z6078 u70 70),Z3048,Z3048⟩⟩,⟨⟨(R u88 Z1132 88),Z4411,Z7547,(R u88 Z1132 88)⟩,⟨Z1852,Z5303,Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z5637,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u64 (R Z3286 u62 62) 64),Z6578,(R u64 (R Z3286 u62 62) 64),(R u64 (R Z3286 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R Z6849 u68 68),(R u1 Z104 1)⟩,⟨Z1383,Z4572,Z1383,Z1383⟩,⟨Z2158,Z5407,Z2158,Z2158⟩,⟨(R u126 Z2769 126),Z5737,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u12 Z567 12),Z3821,(R Z7091 u71 71),(R u12 Z567 12)⟩,⟨(R u29 Z1481 29),Z4691,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u12 Z2261 12),Z5494,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2970,(R Z5827 u103 103),Z2970,Z2970⟩⟩,⟨⟨Z979,Z4270,(R Z7312 u104 104),Z979⟩,⟨Z1736,Z5243,Z1736,Z1736⟩,⟨(R u109 Z2412 109),Z5578,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3067,Z6191,Z3067,Z3067⟩⟩,⟨⟨(R u88 Z1179 88),Z4447,Z7614,(R u88 Z1179 88)⟩,⟨Z1925,Z5327,Z1925,Z1925⟩,⟨(R u49 Z2586 49),Z5658,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3373,(R (R Z6720 u68 68) u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3672,(R Z6879 u68 68),(R u14 Z267 14)⟩,⟨Z1404,Z4603,Z1404,Z1404⟩,⟨Z2187,Z5433,Z2187,Z2187⟩,⟨Z2801,Z5760,Z2801,Z2801⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3860,(R Z7159 u71 71),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4726,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2294 u76 76),Z5517,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z2991 126),Z5851,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z1004,Z4327,(R Z7370 u104 104),Z1004⟩,⟨Z1791,Z5262,Z1791,Z1791⟩,⟨(R u49 Z2493 49),Z5599,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3100 u128 128),Z6350,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z4492,(R Z7706 u104 104),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R Z1971 u104 104),Z5345,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2626,Z5676,Z2626,Z2626⟩,⟨Z3460,(R Z6748 u68 68),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3536,(R Z6797 u68 68),(R u65 Z31 65)⟩,⟨Z1330,Z4529,(R Z7769 u104 104),Z1330⟩,⟨Z2036,Z5370,Z2036,Z2036⟩,⟨Z2669,Z5702,Z2669,Z2669⟩⟩,⟨⟨Z505,Z3719,(R (R Z6984 u70 70) u104 104),Z505⟩,⟨(R u12 Z1425 12),(R Z4638 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2230,Z5457,Z2230,Z2230⟩,⟨Z2840,(R Z5789 u103 103),Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4206,Z7238,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5212,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),Z5539,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3030,(R (R Z5998 u68 68) u104 104),Z3030,Z3030⟩⟩,⟨⟨Z1091,Z4379,Z7524,Z1091⟩,⟨Z1831,(R Z5288 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2521 113),Z5621,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3263 u125 125),(R Z6502 u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R Z6832 u68 68),(R u65 Z71 65)⟩,⟨Z1357,Z4551,Z7828,Z1357⟩,⟨(R u109 Z2116 109),(R Z5391 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2714 113),Z5722,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z3773,(R Z7054 u71 71),Z550⟩,⟨(R Z1462 u76 76),Z4664,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2248,Z5480,Z2248,Z2248⟩,⟨(R u49 Z2895 49),Z5810,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z932,Z4235,(R Z7265 u104 104),Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5230,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),(R Z5563 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3052,(R Z6114 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R Z1146 u70 70),Z4426,Z7557,(R Z1146 u70 70)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5309,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2553 113),Z5642,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,(R Z6614 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3637,(R (R Z6856 u68 68) u104 104),(R (R Z139 u68 68) u71 71)⟩,⟨Z1389,Z4579,Z1389,Z1389⟩,⟨Z2162,Z5412,Z2162,Z2162⟩,⟨(R u126 Z2775 126),Z5742,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u12 Z574 12),Z3830,(R Z7102 u71 71),(R u12 Z574 12)⟩,⟨(R u93 Z1486 93),Z4698,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2271,Z5499,Z2271,Z2271⟩,⟨Z2975,(R Z5832 u103 103),Z2975,Z2975⟩⟩,⟨⟨Z984,Z4278,Z7325,Z984⟩,⟨Z1755,Z5248,Z1755,Z1755⟩,⟨Z2435,Z5585,Z2435,Z2435⟩,⟨Z3076,Z6206,Z3076,Z3076⟩⟩,⟨⟨(R Z1200 u71 71),Z4454,Z7688,(R Z1200 u71 71)⟩,⟨Z1936,Z5331,Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z5663,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3432,(R (R Z6726 u68 68) u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z317,Z3679,(R Z6901 u70 70),Z317⟩,⟨Z1408,Z4611,Z1408,Z1408⟩,⟨Z2199,Z5437,Z2199,Z2199⟩,⟨Z2809,(R Z5765 u103 103),Z2809,Z2809⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3875,Z7178,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5194,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2300 45),Z5522,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3005,Z5857,Z3005,Z3005⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4338 u103 103),Z7379,(R u88 Z1016 88)⟩,⟨(R Z1814 u103 103),Z5267,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2500 49),Z5603,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6370 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1278,Z4498,Z7712,Z1278⟩,⟨(R Z1975 u70 70),Z5349,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2645,(R Z5682 u103 103),Z2645,Z2645⟩,⟨Z3465,(R Z6754 u68 68),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z6760 u68 68),(R u65 Z19 65)⟩,⟨(R u93 Z1299 93),Z4516,Z7734,(R u93 Z1299 93)⟩,⟨Z1987,Z5356,Z1987,Z1987⟩,⟨Z2650,Z5688,Z2650,Z2650⟩⟩,⟨⟨(R Z325 u8 8),Z3689,(R Z6911 u70 70),(R Z325 u8 8)⟩,⟨Z1413,(R Z4623 u103 103),Z1413,Z1413⟩,⟨Z2212,Z5443,Z2212,Z2212⟩,⟨Z2818,Z5771,Z2818,Z2818⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3885,Z7184,(R (R Z747 u13 13) u16 16)⟩,⟨Z1553,Z5199,Z1553,Z1553⟩,⟨(R u45 Z2307 45),Z5527,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3017,Z5867,Z3017,Z3017⟩⟩,⟨⟨(R u88 Z1026 88),Z4351,Z7496,(R u88 Z1026 88)⟩,⟨Z1820,Z5274,Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R Z5609 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z6406,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R Z6802 u68 68),(R u1 Z37 1)⟩,⟨Z1343,Z4534,Z7777,Z1343⟩,⟨Z2047,Z5378,Z2047,Z2047⟩,⟨Z2675,Z5710,Z2675,Z2675⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3735,(R Z6996 u70 70),(R (R Z511 u76 76) u78 78)⟩,⟨Z1431,(R Z4648 u103 103),Z1431,Z1431⟩,⟨Z2237,Z5463,Z2237,Z2237⟩,⟨(R u64 Z2848 64),Z5796,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4214,Z7243,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5218,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5550,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3035,(R Z6022 u68 68),Z3035,Z3035⟩⟩,⟨⟨(R Z1117 u24 24),Z4395,(R Z7539 u104 104),(R Z1117 u24 24)⟩,⟨Z1836,Z5294,Z1836,Z1836⟩,⟨(R u49 Z2526 49),(R Z5628 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3273 64),Z6526,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R Z6839 u68 68),(R u1 Z91 1)⟩,⟨Z1368,(R Z4560 u103 103),Z1368,Z1368⟩,⟨Z2139,Z5397,Z2139,Z2139⟩,⟨Z2750,(R Z5728 u103 103),Z2750,Z2750⟩⟩,⟨⟨Z558,Z3797,(R Z7084 u71 71),Z558⟩,⟨(R u29 Z1469 29),Z4675,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2253,(R Z5485 u103 103),Z2253,Z2253⟩,⟨(R Z2942 u125 125),(R Z5818 u103 103),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z942,Z4243,Z7273,Z942⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5236,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2394 45),Z5569,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3058 64),(R (R Z6138 u71 71) u104 104),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1167,Z4432,Z7583,Z1167⟩,⟨(R u45 Z1873 45),Z5317,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2558 113),Z5649,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,Z6658,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3645,(R Z6864 u68 68),(R Z164 u8 8)⟩,⟨Z1394,(R Z4591 u103 103),Z1394,Z1394⟩,⟨Z2177,(R Z5423 u103 103),Z2177,Z2177⟩,⟨Z2783,Z5749,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z585 12),Z3850,(R Z7122 u71 71),(R u12 Z585 12)⟩,⟨(R u93 Z1493 93),Z4708,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2280,Z5507,Z2280,Z2280⟩,⟨(R u126 Z2984 126),Z5840,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z991,Z4296,Z7347,Z991⟩,⟨Z1762,Z5253,Z1762,Z1762⟩,⟨(R Z2457 u16 16),Z5591,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3087,Z6254,Z3087,Z3087⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4468,Z7693,(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1946,Z5336,Z1946,Z1946⟩,⟨(R u113 Z2605 113),Z5668,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3439,(R (R Z6737 u68 68) u71 71),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R (R Z6771 u68 68) u104 104),(R u65 Z23 65)⟩,⟨Z1310,Z4520,(R Z7742 u104 104),Z1310⟩,⟨Z1999,Z5363,Z1999,Z1999⟩,⟨Z2654,Z5693,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z446 65),Z3696,(R (R Z6951 u70 70) u104 104),(R u65 Z446 65)⟩,⟨Z1418,(R Z4630 u103 103),Z1418,Z1418⟩,⟨Z2218,Z5449,Z2218,Z2218⟩,⟨Z2831,Z5778,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z757 80),Z4190,Z7209,(R u80 Z757 80)⟩,⟨(R u29 Z1557 29),Z5204,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2315 109),Z5532,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3022,(R Z5962 u68 68),Z3022,Z3022⟩⟩,⟨⟨(R Z1039 u68 68),Z4359,(R Z7514 u104 104),(R Z1039 u68 68)⟩,⟨Z1824,Z5279,Z1824,Z1824⟩,⟨(R u113 Z2513 113),Z5613,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3216 64),Z6422,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R Z6811 u68 68),(R u1 Z41 1)⟩,⟨Z1347,Z4539,(R Z7803 u104 104),Z1347⟩,⟨(R Z2056 u8 8),Z5383,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2679,Z5714,Z2679,Z2679⟩⟩,⟨⟨(R u12 Z516 12),Z3758,(R Z7018 u70 70),(R u12 Z516 12)⟩,⟨Z1441,Z4655,Z1441,Z1441⟩,⟨Z2241,Z5468,Z2241,Z2241⟩,⟨(R Z2863 u24 24),Z5801,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z901,Z4219,Z7248,Z901⟩,⟨(R u93 Z1595 93),Z5223,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2356 109),Z5555,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3043,(R Z6050 u70 70),Z3043,Z3043⟩⟩,⟨⟨(R Z1121 u24 24),Z4404,(R Z7543 u104 104),(R Z1121 u24 24)⟩,⟨Z1840,Z5299,Z1840,Z1840⟩,⟨(R u49 Z2530 49),Z5633,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 Z3283 64),Z6554,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R Z6843 u68 68),(R u1 Z101 1)⟩,⟨Z1380,Z4566,Z1380,Z1380⟩,⟨Z2152,Z5403,Z2152,Z2152⟩,⟨(R u126 Z2762 126),Z5733,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z562 u76 76),Z3813,(R Z7088 u71 71),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z4682,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2257 12),Z5490,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2967 u62 62),(R Z5823 u103 103),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z962,Z4258,Z7279,Z962⟩,⟨Z1723,Z5240,Z1723,Z1723⟩,⟨(R u45 Z2398 45),Z5574,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3063 64),Z6178,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z1172 u24 24),Z4442,(R Z7607 u104 104),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),Z5323,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),(R Z5655 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3352,(R (R (R Z6713 u68 68) u70 70) u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3653,(R Z6874 u68 68),(R (R Z244 u70 70) u71 71)⟩,⟨Z1401,Z4596,Z1401,Z1401⟩,⟨Z2183,Z5428,Z2183,Z2183⟩,⟨Z2795,Z5755,Z2795,Z2795⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3856,(R (R Z7148 u71 71) u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨Z1500,Z4718,Z1500,Z1500⟩,⟨(R Z2291 u76 76),Z5514,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2988,Z5846,Z2988,Z2988⟩⟩,⟨⟨Z998,Z4312,Z7358,Z998⟩,⟨Z1786,Z5259,Z1786,Z1786⟩,⟨(R u49 Z2490 49),Z5595,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3094,Z6278,Z3094,Z3094⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4487,Z7701,(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1950,Z5342,Z1950,Z1950⟩,⟨(R u113 Z2615 113),Z5673,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3455,(R (R Z6742 u68 68) u71 71),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R Z6793 u68 68),(R u65 Z27 65)⟩,⟨Z1327,Z4526,Z7749,Z1327⟩,⟨Z2032,Z5367,Z2032,Z2032⟩,⟨Z2662,Z5698,Z2662,Z2662⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3715,(R Z6965 u70 70),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1422,(R Z4634 u103 103),Z1422,Z1422⟩,⟨Z2223,Z5454,Z2223,Z2223⟩,⟨(R Z2837 u103 103),Z5783,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4199,Z7220,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1567 29),Z5209,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),Z5536,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3026,(R Z5986 u68 68),Z3026,Z3026⟩⟩,⟨⟨(R u93 Z1076 93),Z4370,Z7518,(R u93 Z1076 93)⟩,⟨Z1828,Z5284,Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z5618,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6494,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z6829 u68 68),(R u1 Z45 1)⟩,⟨Z1354,Z4543,Z7819,Z1354⟩,⟨(R u45 Z2090 45),Z5387,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2705,Z5719,Z2705,Z2705⟩⟩,⟨⟨(R u12 Z521 12),Z3763,(R Z7046 u71 71),(R u12 Z521 12)⟩,⟨Z1452,Z4660,Z1452,Z1452⟩,⟨Z2245,(R Z5473 u103 103),Z2245,Z2245⟩,⟨(R u88 Z2879 88),Z5806,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z926,Z4230,(R Z7257 u104 104),Z926⟩,⟨(R u88 Z1643 88),(R Z5227 u103 103),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5560 u103 103),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3049,(R Z6086 u70 70),Z3049,Z3049⟩⟩,⟨⟨(R u88 Z1134 88),Z4418,Z7548,(R u88 Z1134 88)⟩,⟨Z1858,Z5304,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z5638,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3317,Z6579,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z6850 u68 68),(R u65 Z128 65)⟩,⟨Z1384,Z4574,Z1384,Z1384⟩,⟨Z2159,Z5408,Z2159,Z2159⟩,⟨(R u126 Z2771 126),Z5738,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u12 Z568 12),Z3823,(R Z7098 u71 71),(R u12 Z568 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4694,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u12 Z2262 12),Z5495,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2971 u62 62),(R Z5828 u103 103),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z980,Z4271,Z7313,Z980⟩,⟨Z1749,Z5244,Z1749,Z1749⟩,⟨(R u109 Z2420 109),Z5580,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3069 64),Z6194,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u88 Z1181 88),Z4450,Z7618,(R u88 Z1181 88)⟩,⟨Z1928,Z5328,Z1928,Z1928⟩,⟨(R u49 Z2587 49),Z5659,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3375,(R (R Z6721 u68 68) u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3674,(R (R Z6887 u70 70) u71 71),(R Z270 u8 8)⟩,⟨Z1405,Z4604,Z1405,Z1405⟩,⟨Z2189,Z5434,Z2189,Z2189⟩,⟨Z2803,(R Z5761 u103 103),Z2803,Z2803⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3861,Z7174,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z4727,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2297 45),Z5518,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2996,Z5853,Z2996,Z2996⟩⟩,⟨⟨Z1005,Z4328,(R Z7371 u104 104),Z1005⟩,⟨Z1801,Z5263,Z1801,Z1801⟩,⟨(R u49 Z2494 49),(R Z5600 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3101 u128 128),Z6358,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u88 Z1249 88),Z4494,(R Z7707 u104 104),(R u88 Z1249 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5346,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2628,Z5677,Z2628,Z2628⟩,⟨Z3462,(R Z6750 u68 68),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z6798 u68 68) u104 104),(R u65 Z32 65)⟩,⟨Z1333,Z4530,(R Z7770 u104 104),Z1333⟩,⟨Z2038,Z5372,Z2038,Z2038⟩,⟨Z2671,Z5704,Z2671,Z2671⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3721,(R Z6986 u70 70),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1427 12),(R Z4639 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2231,Z5458,Z2231,Z2231⟩,⟨Z2841,(R Z5791 u103 103),Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4207,Z7239,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5214 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5541,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3031,(R Z6002 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z1095,Z4380,Z7526,Z1095⟩,⟨Z1832,(R Z5289 u103 103),Z1832,Z1832⟩,⟨Z2522,Z5622,Z2522,Z2522⟩,⟨(R u64 Z3269 64),Z6506,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3591,(R Z6833 u68 68),(R (R Z87 u68 68) u70 70)⟩,⟨Z1358,Z4552,Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R Z5392 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2719 113),Z5724,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z551,Z3774,(R Z7059 u71 71),Z551⟩,⟨(R Z1463 u76 76),Z4670,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u12 Z2249 12),(R Z5481 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2921 113),Z5811,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z933,Z4236,(R Z7266 u104 104),Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5231,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2384 45),(R Z5565 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3053 64),(R Z6118 u71 71),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z1148,Z4427,Z7578,Z1148⟩,⟨(R Z1868 u68 68),Z5311,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2554 113),Z5643,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3326,(R Z6615 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3639,(R (R Z6857 u68 68) u104 104),(R u12 Z150 12)⟩,⟨Z1390,Z4580,Z1390,Z1390⟩,⟨Z2164,Z5414,Z2164,Z2164⟩,⟨Z2776,Z5743,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z575 12),Z3842,(R Z7103 u71 71),(R u12 Z575 12)⟩,⟨(R u93 Z1487 93),Z4699,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2273,Z5500,Z2273,Z2273⟩,⟨Z2976,(R Z5834 u103 103),Z2976,Z2976⟩⟩,⟨⟨Z985,(R Z4282 u103 103),Z7328,Z985⟩,⟨Z1756,Z5249,Z1756,Z1756⟩,⟨(R u64 Z2441 64),Z5587,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3080,Z6210,Z3080,Z3080⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4455,(R Z7689 u104 104),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1937,(R Z5332 u103 103),Z1937,Z1937⟩,⟨(R u49 Z2591 49),(R Z5664 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3433,(R (R Z6727 u68 68) u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z319,Z3680,(R Z6906 u70 70),Z319⟩,⟨Z1409,Z4612,Z1409,Z1409⟩,⟨Z2203,Z5438,Z2203,Z2203⟩,⟨Z2810,(R Z5767 u103 103),Z2810,Z2810⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3880,Z7179,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5195,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2302 45),Z5523,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3006,Z5859,Z3006,Z3006⟩⟩,⟨⟨Z1019,Z4342,Z7490,Z1019⟩,⟨Z1815,Z5268,Z1815,Z1815⟩,⟨(R u49 Z2505 49),Z5604,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6374,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u93 Z1281 93),Z4499,Z7713,(R u93 Z1281 93)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5351,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2646,(R Z5683 u103 103),Z2646,Z2646⟩,⟨Z3467,(R Z6755 u68 68),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z6765 u68 68),(R u65 Z20 65)⟩,⟨Z1304,Z4517,Z7735,Z1304⟩,⟨Z1990,Z5357,Z1990,Z1990⟩,⟨Z2651,Z5689,Z2651,Z2651⟩⟩,⟨⟨Z406,Z3690,(R Z6925 u70 70),Z406⟩,⟨Z1414,(R Z4624 u103 103),Z1414,Z1414⟩,⟨Z2214,Z5444,Z2214,Z2214⟩,⟨Z2820,Z5773,Z2820,Z2820⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3886,Z7204,(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5201,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5528,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3018,Z5870,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z1028 88),Z4352,Z7497,(R u88 Z1028 88)⟩,⟨Z1821,Z5276,Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z5610,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z6414,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z6807 u68 68),(R u1 Z38 1)⟩,⟨Z1344,Z4535,Z7778,Z1344⟩,⟨(R Z2052 u8 8),Z5379,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2676,Z5711,Z2676,Z2676⟩⟩,⟨⟨Z512,Z3737,(R (R Z7010 u70 70) u104 104),Z512⟩,⟨(R u12 Z1432 12),Z4650,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2238,(R Z5465 u103 103),Z2238,Z2238⟩,⟨(R u64 Z2851 64),Z5797,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z883,Z4215,Z7244,Z883⟩,⟨(R u93 Z1592 93),Z5219,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2334 45),(R Z5551 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3037,(R (R Z6030 u70 70) u71 71),Z3037,Z3037⟩⟩,⟨⟨(R Z1118 u24 24),Z4399,(R Z7540 u104 104),(R Z1118 u24 24)⟩,⟨Z1837,Z5295,Z1837,Z1837⟩,⟨(R u49 Z2527 49),(R Z5629 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 Z3274 64),Z6535,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z6840 u68 68) u104 104),(R u1 Z92 1)⟩,⟨Z1369,Z4563,Z1369,Z1369⟩,⟨Z2144,Z5398,Z2144,Z2144⟩,⟨(R Z2755 u62 62),(R Z5729 u103 103),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z559 u76 76),Z3799,(R Z7085 u71 71),(R Z559 u76 76)⟩,⟨(R u29 Z1470 29),Z4676,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2254,(R Z5487 u103 103),Z2254,Z2254⟩,⟨Z2946,(R Z5819 u103 103),Z2946,Z2946⟩⟩,⟨⟨Z957,Z4250,Z7274,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5237,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2395 45),Z5571,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3059 64),(R Z6146 u71 71),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1168,Z4435,Z7584,Z1168⟩,⟨(R u45 Z1885 45),Z5318,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2574,Z5651,Z2574,Z2574⟩,⟨Z3339,Z6666,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z194,Z3649,(R Z6865 u68 68),Z194⟩,⟨Z1395,(R Z4592 u103 103),Z1395,Z1395⟩,⟨Z2178,Z5425,Z2178,Z2178⟩,⟨Z2787,Z5751,Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3852,(R Z7133 u71 71),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1494 93),Z4710,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2282,Z5510,Z2282,Z2282⟩,⟨(R u126 Z2985 126),Z5842,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z992,Z4298,Z7351,Z992⟩,⟨Z1763,Z5254,Z1763,Z1763⟩,⟨(R u80 Z2468 80),Z5592,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3088,(R Z6262 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4470,Z7695,(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1947,Z5337,Z1947,Z1947⟩,⟨(R u113 Z2612 113),Z5669,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R (R Z6739 u68 68) u71 71),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R Z6772 u68 68),(R u65 Z24 65)⟩,⟨Z1316,(R Z4522 u103 103),(R Z7743 u104 104),Z1316⟩,⟨Z2001,Z5364,Z2001,Z2001⟩,⟨Z2659,Z5694,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z447 65),Z3707,(R Z6954 u70 70),(R u65 Z447 65)⟩,⟨(R u12 Z1419 12),(R Z4631 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2219,Z5450,Z2219,Z2219⟩,⟨(R Z2834 u103 103),Z5779,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z776 u71 71),Z4194,Z7210,(R Z776 u71 71)⟩,⟨(R u29 Z1564 29),Z5205,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),Z5533,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,(R Z5966 u68 68),Z3023,Z3023⟩⟩,⟨⟨(R u29 Z1044 29),Z4366,Z7515,(R u29 Z1044 29)⟩,⟨Z1825,Z5280,Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z5614,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3237,Z6426,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R Z6812 u68 68),(R u1 Z42 1)⟩,⟨Z1348,Z4540,(R Z7804 u104 104),Z1348⟩,⟨Z2083,Z5384,Z2083,Z2083⟩,⟨Z2680,Z5716,Z2680,Z2680⟩⟩,⟨⟨(R u12 Z517 12),Z3759,(R Z7037 u71 71),(R u12 Z517 12)⟩,⟨Z1443,Z4656,Z1443,Z1443⟩,⟨Z2242,Z5469,Z2242,Z2242⟩,⟨Z2867,Z5802,Z2867,Z2867⟩⟩,⟨⟨Z906,(R Z4223 u103 103),(R Z7249 u104 104),Z906⟩,⟨Z1606,Z5224,Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z5556,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3044,(R Z6058 u70 70),Z3044,Z3044⟩⟩,⟨⟨(R u88 Z1125 88),Z4407,(R Z7544 u104 104),(R u88 Z1125 88)⟩,⟨Z1846,Z5300,Z1846,Z1846⟩,⟨(R u49 Z2531 49),Z5634,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u64 Z3284 64),(R Z6570 u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R Z6844 u68 68),(R u1 Z102 1)⟩,⟨Z1381,Z4567,Z1381,Z1381⟩,⟨Z2156,Z5404,Z2156,Z2156⟩,⟨Z2763,Z5734,Z2763,Z2763⟩⟩,⟨⟨(R Z563 u76 76),Z3817,(R Z7089 u71 71),(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),Z4683,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2258 12),Z5491,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z2968 u62 62),(R Z5824 u103 103),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z967,Z4260,Z7309,Z967⟩,⟨Z1727,Z5241,Z1727,Z1727⟩,⟨(R u109 Z2409 109),Z5576,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3065 64),Z6182,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u88 Z1175 88),Z4443,(R Z7608 u104 104),(R u88 Z1175 88)⟩,⟨(R Z1920 u103 103),Z5324,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2578 49),Z5656,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3357,(R (R Z6714 u68 68) u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3656,(R Z6875 u68 68),(R u14 Z255 14)⟩,⟨Z1402,Z4599,Z1402,Z1402⟩,⟨Z2184,Z5430,Z2184,Z2184⟩,⟨Z2796,Z5757,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3857,(R Z7152 u71 71),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z4719,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2292 u76 76),Z5515,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z2989 126),Z5847,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z999,Z4314,(R Z7362 u104 104),Z999⟩,⟨Z1788,(R Z5260 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2491 49),Z5597,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3098,Z6282,Z3098,Z3098⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z4490,Z7703,(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1956,Z5343,Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z5674,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,(R (R Z6743 u68 68) u71 71),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R Z6795 u68 68),(R u65 Z28 65)⟩,⟨Z1328,Z4527,Z7750,Z1328⟩,⟨Z2033,Z5368,Z2033,Z2033⟩,⟨Z2665,Z5699,Z2665,Z2665⟩⟩,⟨⟨(R u12 Z475 12),Z3716,(R Z6967 u70 70),(R u12 Z475 12)⟩,⟨(R u12 Z1423 12),(R Z4635 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2224,Z5455,Z2224,Z2224⟩,⟨(R Z2838 u103 103),Z5785,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4202,Z7221,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1568 29),Z5210,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),Z5537,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3028,(R Z5990 u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u93 Z1077 93),Z4371,Z7519,(R u93 Z1077 93)⟩,⟨Z1829,(R Z5286 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z5619,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6498,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R Z6830 u68 68),(R u65 Z69 65)⟩,⟨Z1355,Z4544,Z7823,Z1355⟩,⟨(R u109 Z2110 109),Z5389,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2708 113),Z5720,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3767,(R Z7047 u71 71),(R u12 Z522 12)⟩,⟨Z1454,Z4662,Z1454,Z1454⟩,⟨(R u12 Z2246 12),Z5476,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z2887 u104 104) u128 128),Z5807,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z927,Z4231,Z7259,Z927⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5228,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z5561 u103 103),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3050,(R Z6094 u70 70),Z3050,Z3050⟩⟩,⟨⟨(R u88 Z1136 88),Z4422,Z7552,(R u88 Z1136 88)⟩,⟨(R Z1865 u104 104),Z5306,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2551 113),Z5639,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,Z6586,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R Z6852 u68 68),(R u65 Z129 65)⟩,⟨Z1385,Z4575,Z1385,Z1385⟩,⟨Z2160,Z5409,Z2160,Z2160⟩,⟨Z2772,Z5739,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z569 12),Z3824,(R (R Z7099 u71 71) u104 104),(R u12 Z569 12)⟩,⟨(R u93 Z1484 93),Z4695,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2269,Z5496,Z2269,Z2269⟩,⟨(R Z2972 u62 62),(R Z5829 u103 103),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z982,Z4272,Z7316,Z982⟩,⟨Z1750,Z5246,Z1750,Z1750⟩,⟨(R u109 Z2421 109),Z5581,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3070 64),Z6198,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u88 Z1183 88),Z4451,Z7619,(R u88 Z1183 88)⟩,⟨Z1930,Z5329,Z1930,Z1930⟩,⟨(R u49 Z2588 49),Z5660,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3380,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z314,Z3675,(R (R Z6888 u70 70) u71 71),Z314⟩,⟨Z1406,Z4607,Z1406,Z1406⟩,⟨Z2197,(R Z5435 u103 103),Z2197,Z2197⟩,⟨Z2807,(R Z5762 u103 103),Z2807,Z2807⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3866,Z7175,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4728,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2298 45),Z5520,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,Z5854,Z2999,Z2999⟩⟩,⟨⟨Z1009,Z4332,(R Z7373 u104 104),Z1009⟩,⟨(R Z1812 u103 103),Z5264,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2496 49),Z5601,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3103 u128 128),Z6366,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1254,Z4495,(R Z7708 u104 104),Z1254⟩,⟨(R (R Z1973 u70 70) u104 104),Z5347,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2633,Z5679,Z2633,Z2633⟩,⟨Z3463,(R Z6751 u68 68),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3542,(R Z6799 u68 68),(R u65 Z34 65)⟩,⟨Z1336,Z4531,(R Z7771 u104 104),Z1336⟩,⟨Z2041,Z5375,Z2041,Z2041⟩,⟨Z2672,Z5706,Z2672,Z2672⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3722,(R Z6987 u70 70),(R (R Z507 u76 76) u78 78)⟩,⟨Z1428,(R Z4640 u103 103),Z1428,Z1428⟩,⟨Z2233,Z5459,Z2233,Z2233⟩,⟨(R u64 Z2842 64),(R Z5792 u103 103),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4210,(R Z7240 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5215,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2329,(R Z5543 u103 103),Z2329,Z2329⟩,⟨Z3032,(R Z6006 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z1101,Z4383,Z7527,Z1101⟩,⟨Z1833,(R Z5291 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z5624,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3270 64),Z6510,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z6834 u68 68),Z88⟩,⟨Z1359,Z4555,Z1359,Z1359⟩,⟨(R u109 Z2128 109),(R Z5393 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2720 113),(R Z5725 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z555,Z3793,(R Z7061 u71 71),Z555⟩,⟨(R Z1464 u76 76),Z4671,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2250,(R Z5482 u103 103),Z2250,Z2250⟩,⟨(R u113 Z2927 113),Z5813,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z934,Z4238,(R Z7267 u104 104),Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5232,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2385 45),Z5566,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3054,(R Z6126 u71 71),Z3054,Z3054⟩⟩,⟨⟨Z1160,Z4428,(R Z7580 u104 104),Z1160⟩,⟨(R (R Z1869 u68 68) u104 104),Z5313,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2555 113),Z5644,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,(R Z6622 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3641,(R (R Z6858 u68 68) u104 104),(R u12 Z155 12)⟩,⟨Z1391,Z4587,Z1391,Z1391⟩,⟨Z2165,Z5416,Z2165,Z2165⟩,⟨(R u126 Z2777 126),Z5744,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u12 Z579 12),Z3843,(R Z7118 u71 71),(R u12 Z579 12)⟩,⟨(R u93 Z1489 93),Z4700,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2274,Z5502,Z2274,Z2274⟩,⟨(R u126 Z2978 126),(R Z5836 u103 103),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z986,Z4290,Z7344,Z986⟩,⟨Z1759,(R Z5250 u103 103),Z1759,Z1759⟩,⟨(R u64 Z2443 64),Z5588,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3081,Z6218,Z3081,Z3081⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4459,Z7690,(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1940,Z5333,Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z5665,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3434,(R (R Z6731 u68 68) u71 71),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z320,Z3682,(R Z6907 u70 70),Z320⟩,⟨Z1410,Z4618,Z1410,Z1410⟩,⟨Z2209,Z5439,Z2209,Z2209⟩,⟨Z2813,Z5768,Z2813,Z2813⟩⟩,⟨⟨Z724,Z3881,(R Z7180 u104 104),Z724⟩,⟨(R u93 Z1531 93),Z5196,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),(R Z5524 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3009,Z5861,Z3009,Z3009⟩⟩,⟨⟨(R u88 Z1020 88),Z4343,(R Z7493 u104 104),(R u88 Z1020 88)⟩,⟨(R Z1817 u103 103),(R Z5269 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2506 113),Z5605,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u126 Z3202 126),Z6378,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u93 Z1286 93),Z4503,Z7714,(R u93 Z1286 93)⟩,⟨Z1981,Z5352,Z1981,Z1981⟩,⟨Z2647,(R Z5684 u103 103),Z2647,Z2647⟩,⟨Z3488,(R (R Z6756 u68 68) u104 104),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z6766 u68 68),(R u65 Z21 65)⟩,⟨Z1307,Z4518,Z7737,Z1307⟩,⟨Z1996,Z5358,Z1996,Z1996⟩,⟨Z2652,Z5690,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z408 1),Z3691,(R Z6946 u70 70),(R u1 Z408 1)⟩,⟨(R u12 Z1416 12),(R Z4625 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2215,Z5447,Z2215,Z2215⟩,⟨Z2822,Z5775,Z2822,Z2822⟩⟩,⟨⟨(R Z750 u13 13),Z3887,(R Z7207 u104 104),(R Z750 u13 13)⟩,⟨(R u29 Z1555 29),Z5202,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2313 109),Z5529,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3020,(R (R Z5954 u68 68) u70 70),Z3020,Z3020⟩⟩,⟨⟨Z1030,Z4354,Z7512,Z1030⟩,⟨Z1822,(R Z5277 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z5611,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6415,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z6808 u68 68),(R u1 Z39 1)⟩,⟨Z1345,Z4536,(R Z7797 u104 104),Z1345⟩,⟨(R Z2053 u8 8),Z5381,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2677,Z5712,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z513 12),Z3741,(R (R Z7012 u70 70) u104 104),(R u12 Z513 12)⟩,⟨(R u12 Z1433 12),Z4651,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2239,Z5466,Z2239,Z2239⟩,⟨(R u64 Z2854 64),Z5798,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z894,Z4216,Z7245,Z894⟩,⟨(R u93 Z1593 93),Z5221,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5552,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3038,(R Z6034 u70 70),Z3038,Z3038⟩⟩,⟨⟨(R Z1119 u24 24),Z4402,(R Z7541 u104 104),(R Z1119 u24 24)⟩,⟨Z1838,Z5297,Z1838,Z1838⟩,⟨(R u49 Z2528 49),(R Z5631 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 Z3281 64),(R Z6538 u104 104),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R Z6841 u68 68),(R u1 Z99 1)⟩,⟨Z1374,Z4564,Z1374,Z1374⟩,⟨Z2150,Z5399,Z2150,Z2150⟩,⟨(R Z2758 u62 62),(R Z5731 u103 103),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z560 u76 76),Z3800,(R Z7086 u71 71),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),Z4678,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2255 12),Z5488,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2962,(R Z5820 u103 103),Z2962,Z2962⟩⟩,⟨⟨Z959,Z4251,Z7276,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5238,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2396 45),Z5572,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3060,(R Z6154 u71 71),Z3060,Z3060⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4438 u103 103),Z7590,(R Z1169 u24 24)⟩,⟨(R u45 Z1886 45),Z5321,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2575,Z5653,Z2575,Z2575⟩,⟨Z3341,Z6690,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3651,(R Z6869 u68 68),(R u1 Z195 1)⟩,⟨Z1396,Z4594,Z1396,Z1396⟩,⟨Z2179,Z5426,Z2179,Z2179⟩,⟨Z2790,(R Z5753 u103 103),Z2790,Z2790⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3854,(R Z7138 u71 71),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1496 93),Z4711,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2285,Z5512,Z2285,Z2285⟩,⟨Z2986,Z5843,Z2986,Z2986⟩⟩,⟨⟨Z993,Z4302,Z7355,Z993⟩,⟨Z1765,Z5255,Z1765,Z1765⟩,⟨(R u80 Z2474 80),Z5593,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3092,Z6266,Z3092,Z3092⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z4471,(R Z7697 u104 104),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1948,Z5339,Z1948,Z1948⟩,⟨(R u113 Z2613 113),Z5671,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R (R (R Z6740 u68 68) u71 71) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z6773 u68 68),(R u65 Z25 65)⟩,⟨Z1321,(R Z4523 u103 103),(R Z7744 u104 104),Z1321⟩,⟨Z2003,(R Z5365 u103 103),Z2003,Z2003⟩,⟨Z2660,Z5695,Z2660,Z2660⟩⟩,⟨⟨Z459,Z3708,(R Z6955 u70 70),Z459⟩,⟨Z1420,(R Z4632 u103 103),Z1420,Z1420⟩,⟨Z2220,Z5451,Z2220,Z2220⟩,⟨Z2835,Z5780,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4195,Z7211,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1565 29),Z5207,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),(R Z5534 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3024,(R Z5974 u68 68),Z3024,Z3024⟩⟩,⟨⟨(R u29 Z1056 29),Z4367,Z7516,(R u29 Z1056 29)⟩,⟨Z1826,Z5281,Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z5616,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3255,Z6434,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z6813 u68 68),(R u1 Z43 1)⟩,⟨Z1349,Z4541,(R Z7812 u104 104),Z1349⟩,⟨(R u45 Z2084 45),Z5385,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2681,(R Z5717 u103 103),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z518 12),Z3760,(R Z7039 u71 71),(R u12 Z518 12)⟩,⟨Z1446,Z4658,Z1446,Z1446⟩,⟨Z2243,Z5470,Z2243,Z2243⟩,⟨(R u88 Z2870 88),Z5803,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z907,Z4226,Z7251,Z907⟩,⟨(R (R Z1627 u16 16) u24 24),Z5225,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5558,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3047,(R (R Z6070 u70 70) u104 104),Z3047,Z3047⟩⟩,⟨⟨Z1128,Z4410,Z7546,Z1128⟩,⟨Z1847,Z5302,Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z5635,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u64 (R Z3285 u62 62) 64),(R Z6571 u104 104),(R u64 (R Z3285 u62 62) 64),(R u64 (R Z3285 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R (R Z6848 u68 68) u104 104),(R u1 Z103 1)⟩,⟨Z1382,Z4568,Z1382,Z1382⟩,⟨Z2157,Z5405,Z2157,Z2157⟩,⟨(R u126 Z2768 126),Z5735,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z564,Z3818,(R Z7090 u71 71),Z564⟩,⟨(R u29 Z1477 29),Z4690,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2260 12),Z5493,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2969 u62 62),(R Z5825 u103 103),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨Z971,Z4262,Z7311,Z971⟩,⟨Z1735,Z5242,Z1735,Z1735⟩,⟨(R u109 Z2411 109),Z5577,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3066,Z6190,Z3066,Z3066⟩⟩,⟨⟨(R u88 Z1178 88),Z4446,Z7612,(R u88 Z1178 88)⟩,⟨Z1924,Z5326,Z1924,Z1924⟩,⟨(R u49 Z2579 49),Z5657,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3359,(R (R Z6718 u68 68) u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3671,(R Z6878 u68 68),(R u14 Z265 14)⟩,⟨Z1403,Z4602,Z1403,Z1403⟩,⟨Z2185,Z5432,Z2185,Z2185⟩,⟨Z2797,Z5758,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3858,(R Z7154 u71 71),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z4720,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2293 u76 76),Z5516,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z2990 126),Z5849,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z1003,Z4326,Z7366,Z1003⟩,⟨Z1789,Z5261,Z1789,Z1789⟩,⟨(R u49 Z2492 49),Z5598,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3099 u128 128),Z6286,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4491,(R Z7705 u104 104),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1967,(R Z5344 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z5675,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,(R (R Z6744 u68 68) u71 71),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3533,(R Z6796 u68 68),(R u65 Z30 65)⟩,⟨Z1329,Z4528,Z7751,Z1329⟩,⟨Z2035,Z5369,Z2035,Z2035⟩,⟨Z2668,Z5701,Z2668,Z2668⟩⟩,⟨⟨(R u14 Z478 14),Z3718,(R Z6982 u70 70),(R u14 Z478 14)⟩,⟨Z1424,(R Z4636 u103 103),Z1424,Z1424⟩,⟨Z2225,(R Z5456 u103 103),Z2225,Z2225⟩,⟨(R Z2839 u103 103),Z5787,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4203,Z7223,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5211,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2324 109),Z5538,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3029,(R Z5994 u68 68),Z3029,Z3029⟩⟩,⟨⟨(R u93 Z1083 93),Z4378,(R Z7523 u104 104),(R u93 Z1083 93)⟩,⟨Z1830,(R Z5287 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2519 113),Z5620,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6499,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R (R Z6831 u68 68) u104 104),(R u65 Z70 65)⟩,⟨Z1356,Z4550,Z7827,Z1356⟩,⟨(R u109 Z2115 109),(R Z5390 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2713 113),Z5721,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z531,Z3769,(R Z7049 u71 71),Z531⟩,⟨(R Z1460 u76 76),Z4663,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2247,Z5477,Z2247,Z2247⟩,⟨Z2893,Z5808,Z2893,Z2893⟩⟩,⟨⟨Z931,Z4234,Z7260,Z931⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5229,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2382,(R Z5562 u103 103),Z2382,Z2382⟩,⟨Z3051,(R Z6102 u71 71),Z3051,Z3051⟩⟩,⟨⟨Z1139,Z4423,Z7553,Z1139⟩,⟨(R (R Z1866 u68 68) u104 104),Z5307,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2552 113),Z5640,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3320,(R Z6606 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R Z6853 u68 68),(R u65 Z130 65)⟩,⟨Z1388,Z4576,Z1388,Z1388⟩,⟨Z2161,Z5411,Z2161,Z2161⟩,⟨(R u126 Z2774 126),Z5740,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u12 Z573 12),Z3829,(R Z7101 u71 71),(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),Z4696,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2270,Z5498,Z2270,Z2270⟩,⟨(R u126 Z2973 126),(R Z5831 u103 103),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z983,Z4276,Z7321,Z983⟩,⟨Z1751,Z5247,Z1751,Z1751⟩,⟨(R u109 Z2424 109),Z5583,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3071 64),(R Z6202 u104 104),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z1187,Z4452,Z7623,Z1187⟩,⟨Z1931,Z5330,Z1931,Z1931⟩,⟨(R u49 Z2589 49),Z5662,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3385,(R (R Z6725 u68 68) u70 70),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z316,Z3677,(R (R Z6894 u70 70) u71 71),Z316⟩,⟨Z1407,Z4608,Z1407,Z1407⟩,⟨Z2198,Z5436,Z2198,Z2198⟩,⟨Z2808,(R Z5764 u103 103),Z2808,Z2808⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3868,Z7177,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5193,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2299 45),Z5521,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3002,Z5856,Z3002,Z3002⟩⟩,⟨⟨(R Z1014 u24 24),Z4334,Z7378,(R Z1014 u24 24)⟩,⟨(R Z1813 u103 103),Z5265,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2497 49),Z5602,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3104 u128 128),Z6367,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u29 Z1255 29),Z4496,(R Z7710 u104 104),(R u29 Z1255 29)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5348,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2639,(R Z5681 u103 103),Z2639,Z2639⟩,⟨Z3464,(R Z6753 u68 68),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3560,(R Z6800 u68 68),Z35⟩,⟨Z1337,Z4532,(R Z7772 u104 104),Z1337⟩,⟨Z2042,Z5376,Z2042,Z2042⟩,⟨Z2673,Z5708,Z2673,Z2673⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3724,(R Z6990 u70 70),(R (R Z508 u76 76) u78 78)⟩,⟨(R u12 Z1429 12),(R Z4646 u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2235,Z5460,Z2235,Z2235⟩,⟨(R u64 Z2845 64),(R Z5793 u103 103),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4211,Z7241,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5216,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2330 45),Z5547,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3033,(R Z6014 u68 68),Z3033,Z3033⟩⟩,⟨⟨Z1114,Z4386,(R Z7531 u104 104),Z1114⟩,⟨Z1834,Z5292,Z1834,Z1834⟩,⟨(R u49 Z2524 49),(R Z5626 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3271 64),Z6518,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,(R Z6835 u68 68),(R u1 Z89 1)⟩,⟨Z1360,Z4556,Z1360,Z1360⟩,⟨Z2133,(R Z5394 u103 103),Z2133,Z2133⟩,⟨(R Z2731 u125 125),(R Z5726 u103 103),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z556,Z3794,(R Z7064 u71 71),Z556⟩,⟨(R Z1465 u76 76),Z4672,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u12 Z2251 12),(R Z5483 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2933 113),Z5815,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z936,Z4239,(R Z7268 u104 104),Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5234,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),Z5567,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3055,(R Z6130 u71 71),Z3055,Z3055⟩⟩,⟨⟨Z1161,Z4430,Z7581,Z1161⟩,⟨(R (R Z1870 u68 68) u104 104),Z5314,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2556 113),Z5646,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3333,Z6630,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3642,(R (R Z6859 u68 68) u104 104),(R u12 Z156 12)⟩,⟨Z1392,Z4588,Z1392,Z1392⟩,⟨Z2170,Z5419,Z2170,Z2170⟩,⟨(R u126 Z2778 126),Z5746,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u12 Z580 12),Z3847,(R (R Z7120 u71 71) u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1490 93),Z4706,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2276,Z5503,Z2276,Z2276⟩,⟨(R u126 Z2979 126),Z5838,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z988,Z4294,(R Z7345 u104 104),Z988⟩,⟨Z1760,Z5251,Z1760,Z1760⟩,⟨(R u64 Z2449 64),Z5589,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3082,Z6238,Z3082,Z3082⟩⟩,⟨⟨(R u88 Z1234 88),Z4466,Z7691,(R u88 Z1234 88)⟩,⟨Z1943,Z5334,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z5666,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3436,(R (R Z6734 u68 68) u71 71),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3684,(R (R Z6909 u70 70) u104 104),(R Z322 u8 8)⟩,⟨Z1411,Z4619,Z1411,Z1411⟩,⟨Z2210,Z5440,Z2210,Z2210⟩,⟨Z2815,Z5769,Z2815,Z2815⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3882,Z7181,(R (R Z745 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5197,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2304 45),Z5525,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3011,Z5863,Z3011,Z3011⟩⟩,⟨⟨(R u88 Z1022 88),Z4347,Z7494,(R u88 Z1022 88)⟩,⟨Z1818,Z5271,Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z5607,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z6386,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u93 Z1287 93),Z4514,Z7718,(R u93 Z1287 93)⟩,⟨Z1983,Z5353,Z1983,Z1983⟩,⟨Z2648,(R Z5686 u103 103),Z2648,Z2648⟩,⟨Z3489,(R Z6757 u68 68),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37788 ok37788)
