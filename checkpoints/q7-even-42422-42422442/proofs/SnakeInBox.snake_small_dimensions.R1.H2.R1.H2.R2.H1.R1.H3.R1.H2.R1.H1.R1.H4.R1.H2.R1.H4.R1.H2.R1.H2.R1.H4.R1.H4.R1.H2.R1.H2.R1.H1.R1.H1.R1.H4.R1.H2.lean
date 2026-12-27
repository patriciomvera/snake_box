import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s23822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 891787497707929608) (lf 15369412773) (lf 15369412773)) (lf 121510330671253) (lf 65428660084791)) (node (node (lf 13490004103) (lf 1753174) (lf 13490004103) (lf 13490004103)) (node (lf 134702859460757) (lf 9445795892225754628108) (lf 134702859460757) (lf 134702859460757)) (lf 1810643) (lf 3195139)) (node (node (lf 117108257235091) (lf 1130531059885998102) (lf 117108257235091) (lf 117108257235091)) (node (lf 175930450837536) (lf 1071975465952673824) (lf 175930450837536) (lf 175930450837536)) (lf 1013431976714764496) (lf 3277113)) (node (node (lf 31338296188937) (lf 1130534361642156102) (lf 31338296188937) (lf 31338296188937)) (node (lf 128107668971721) (lf 8560262135479863541828) (lf 128107668971721) (lf 128107668971721)) (lf 13355992209000642732106) (lf 3219847))) (node (node (node (lf 4630585349) (lf 9298113863140357341214) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 7674674271766769500168) (lf 12416508041) (lf 12416508041)) (lf 135804250415315) (lf 1024123)) (node (node (lf 7453250302387237781643) (lf 1130485978969063432) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107859607) (lf 7674584206371291693076) (lf 101717107859607) (lf 101717107859607)) (lf 6510321741) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 135250333057056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1026937276964839556) (lf 7674737337554715590692) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1876069) (lf 3195205)) (node (node (lf 7969822186296669536392) (lf 1153059507812696152) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 100344827885064449117683724) (lf 8781695123058330501190) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 138554371817700) (lf 9371648634557661675544))) (node (node (node (lf 7231862348606289805445) (lf 7896107283534492270646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 20133543948) (lf 9002902895471056437256) (lf 20133543948) (lf 20133543948)) (lf 53332287348809) (lf 9445872513900345000124)) (node (node (lf 1215988393071165446) (lf 738675560435449868) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12416639157) (lf 7674674279463350894614) (lf 12416639157) (lf 12416639157)) (lf 16980353229) (lf 3490077)) (node (node (lf 100615582834823) (lf 1062940781927301158) (lf 100615582834823) (lf 100615582834823)) (node (lf 40136939708425) (lf 8707745999584586399782) (lf 40136939708425) (lf 40136939708425)) (lf 15906676901) (lf 3293529)) (node (node (lf 103914386137229) (lf 1108015258960576620) (lf 103914386137229) (lf 103914386137229)) (node (lf 8707854109071898132620) (lf 9003074076237361938520) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449944145) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 138551887888456) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 9076870015751124008968) (lf 1482805) (lf 1482805)) (lf 123709622395033) (lf 9408965512754617893054)) (node (node (lf 10134659219) (lf 1130504671472320532) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 972885277557686304) (lf 2056371) (lf 2056371)) (lf 1843297) (lf 3309863)) (node (node (lf 1253401) (lf 1130538758749208632) (lf 1253401) (lf 1253401)) (node (lf 57730333745161) (lf 9445669815625443835960) (lf 57730333745161) (lf 57730333745161)) (lf 15638257863) (lf 3457387)) (node (node (lf 8191210140077751713934) (lf 7231763262812585050120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1744981) (lf 9224480056519836713138) (lf 98966515908636)))) (node (node (node (node (lf 1161938600137375748) (lf 98966650126366) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324114369164140550) (lf 1071931485487104008) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 9003002018649834406036) (lf 13798732086116386258998)) (node (node (lf 13490004101) (lf 2064508) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 7969732108252646506510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827027) (lf 3285391)) (node (node (lf 99516339658901) (lf 1130534358420930582) (lf 99516339658901) (lf 99516339658901)) (node (lf 11953868503918762827780) (lf 1071984262045827104) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1153045214430691536) (lf 3440955)) (node (node (lf 84122774184073) (lf 1062963868517138459) (lf 84122774184073) (lf 84122774184073)) (node (lf 8560226109437932765320) (lf 8781695121958818873412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943819) (lf 3441021))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (node (lf 1908901) (lf 7305793433487435923464) (lf 1908901) (lf 1908901)) (lf 135804250415255) (lf 2089211)) (node (node (lf 9887797112474035109892) (lf 1130511267736879112) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7010591510958326464662) (lf 9445669795834234535956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369941) (lf 3424531)) (node (node (lf 47832447000599) (lf 936838892849070116) (lf 47832447000599) (lf 47832447000599)) (node (lf 12027736550504451858438) (lf 8781587017975575740452) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7047258149) (lf 3211591)) (node (node (lf 237595) (lf 1130537662458789992) (lf 237595) (lf 237595)) (node (lf 130305886871749) (lf 9445804931310846591046) (lf 130305886871749) (lf 130305886871749)) (lf 138554371768524) (lf 7379508360984463310872))) (node (node (node (lf 2617319431) (lf 112162400469046) (lf 2617319431) (lf 2617319431)) (node (lf 20267778062) (lf 9002947931467330224136) (lf 20267778062) (lf 20267778062)) (lf 12691792317210438565912) (lf 14093889002893577470062)) (node (node (lf 1171597) (lf 1130533258238197772) (lf 1171597) (lf 1171597)) (node (lf 101717040857240) (lf 936838887815544864) (lf 101717040857240) (lf 101717040857240)) (lf 6510338135) (lf 3490079)) (node (node (lf 118208171532435) (lf 1130537658029604902) (lf 118208171532435) (lf 118208171532435)) (node (lf 57730333745223) (lf 8560262118987189125158) (lf 57730333745223) (lf 57730333745223)) (lf 1892455) (lf 3408225)) (node (node (lf 990895282651873428) (lf 1108016360619688046) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6510223437) (lf 9445840970003470270552) (lf 6510223437) (lf 6510223437)) (lf 1657395038999380072) (lf 116558433779736))) (node (node (node (lf 13355901063) (lf 7896161338824648720460) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412517) (lf 882782497342226444) (lf 64324987412517) (lf 64324987412517)) (lf 1008925627905540248) (lf 1056895)) (node (node (lf 7748434236364146507923) (lf 1130531059751780372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 1107993268392067104) (lf 16980091061) (lf 16980091061)) (lf 106390194929471084095537232) (lf 3457325)) (node (node (lf 18143619768329) (lf 1130522266879852612) (lf 18143619768329) (lf 18143619768329)) (node (lf 110514274869385) (lf 9445795916415010439224) (lf 110514274869385) (lf 110514274869385)) (lf 16040911015) (lf 3457393)) (node (node (lf 2214846489) (lf 8707502788712033533960) (lf 2214846489) (lf 2214846489)) (lf 64327403610133) (lf 13724936101522781798452) (lf 112160655638556)))) (node (node (node (node (lf 1138823) (lf 7896125284738862252062) (lf 1138823) (lf 1138823)) (node (lf 126456052375686) (lf 8707601867903835865096) (lf 126456052375686) (lf 126456052375686)) (lf 1761367) (lf 140204310323383)) (node (node (lf 13490135177) (lf 138552693194836) (lf 13490135177) (lf 13490135177)) (node (lf 1499191) (lf 7969885230639977381902) (lf 1499191) (lf 1499191)) (lf 1728715) (lf 3482023)) (node (node (lf 117110136316053) (lf 91269867290656) (lf 117110136316053) (lf 117110136316053)) (node (lf 112713432342661) (lf 1153052355081388064) (lf 112713432342661) (lf 112713432342661)) (lf 1594336947366314084) (lf 3350935)) (node (node (lf 119307280507017) (lf 1130534362313244752) (lf 119307280507017) (lf 119307280507017)) (node (lf 15772262603) (lf 7969930297422576746566) (lf 15772262603) (lf 15772262603)) (lf 893035) (lf 3359103))) (node (node (node (lf 11074084997) (lf 112162266251316) (lf 11074084997) (lf 11074084997)) (node (lf 1908921) (lf 8707745983091911983112) (lf 1908921) (lf 1908921)) (lf 135804116066455) (lf 70926889558125)) (node (node (lf 10537246853) (lf 1130531058946473992) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651826838) (lf 747680004065984534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369885) (lf 3162391)) (node (node (lf 84023517546404981246148614) (lf 1130504672680280102) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 117661167575174) (lf 8781623046772594769956) (lf 117661167575174) (lf 117661167575174)) (lf 7852564517) (lf 3457357)) (node (node (lf 1269907) (lf 1071986461069115419) (lf 1269907) (lf 1269907)) (node (lf 130306155323589) (lf 9076861048134287851600) (lf 130306155323589) (lf 130306155323589)) (lf 139654017663206) (lf 100065759117336))) (node (node (node (lf 4764852231) (lf 139650191573046) (lf 4764852231) (lf 4764852231)) (node (lf 7717969971) (lf 8707836055084459556872) (lf 7717969971) (lf 7717969971)) (lf 119311441764553) (lf 141304358953151)) (node (node (lf 1155209) (lf 85221680873486) (lf 1155209) (lf 1155209)) (node (lf 1548459) (lf 1044926379994693664) (lf 1548459) (lf 1548459)) (lf 6376054815) (lf 3227941)) (node (node (lf 118209782210711) (lf 1130512370469748792) (lf 118209782210711) (lf 118209782210711)) (node (lf 57729796874309) (lf 9445831935316424818726) (lf 57729796874309) (lf 57729796874309)) (lf 7047274535) (lf 3162467)) (node (node (lf 18144022421519) (lf 1130538762775740532) (lf 18144022421519) (lf 18144022421519)) (node (lf 15101206733) (lf 9445795942803289505896) (lf 15101206733) (lf 15101206733)) (lf 1990771) (lf 9371909843336049639448))) (node (node (node (lf 1188963496369373188) (lf 117661435084876) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 64324987297813) (lf 7674584201973245181964) (lf 64324987297813) (lf 64324987297813)) (lf 761931) (lf 8658067553)) (node (node (lf 29139004497941) (lf 1130534358286712852) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325175) (lf 1062958370958917664) (lf 17114325175) (lf 17114325175)) (lf 106390194929469984315408416) (lf 3457327)) (node (node (lf 48929945346057) (lf 1130534361507938372) (lf 48929945346057) (lf 48929945346057)) (node (lf 128107668906183) (lf 8707755023276515573828) (lf 128107668906183) (lf 128107668906183)) (lf 9076870068535266164902) (lf 3342709)) (node (node (lf 53328528777241) (lf 8781316786604770230280) (lf 53328528777241) (lf 53328528777241)) (lf 134704738771155) (lf 139104664330421) (lf 116558702215196)))) (node (node (node (node (lf 1089541) (lf 1294366) (lf 1089541) (lf 1089541)) (node (lf 15637733541) (lf 7674593206973476683784) (lf 15637733541) (lf 15637733541)) (lf 65426915254295) (lf 1144050111280234678)) (node (node (lf 13624254603) (lf 139654889193596) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 9445795893325266255886) (lf 65424767508503) (lf 65424767508503)) (lf 1663131) (lf 3211529)) (node (node (lf 117110136283269) (lf 138003205521440) (lf 117110136283269) (lf 117110136283269)) (node (lf 1026937276964864197) (lf 8707610890496253411364) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1925351) (lf 3506497)) (node (node (lf 119309428007061) (lf 1062968269717995608) (lf 119309428007061) (lf 119309428007061)) (node (lf 59928820162629) (lf 8560262136579375169606) (lf 59928820162629) (lf 59928820162629)) (lf 8389501005) (lf 3473791))) (node (node (node (lf 13221601413) (lf 139650057355316) (lf 13221601413) (lf 13221601413)) (node (lf 15704875146) (lf 7969885227341442498568) (lf 15704875146) (lf 15704875146)) (lf 9076798001593970114710) (lf 14020088513050675347548)) (node (node (lf 918820095354028164) (lf 1130537656016338952) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772813337) (lf 1098960780235374614) (lf 31339772813337) (lf 31339772813337)) (lf 15101304989) (lf 3375389)) (node (node (lf 118207768879251) (lf 972868787232243750) (lf 118207768879251) (lf 118207768879251)) (node (lf 1646665) (lf 9445795905419894161444) (lf 1646665) (lf 1646665)) (lf 15638241477) (lf 3359063)) (node (node (lf 10477894764999764770828) (lf 1099008061853302892) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 130305886822541) (lf 9445840965605423759440) (lf 130305886822541) (lf 130305886822541)) (lf 17047609574) (lf 112160387203096))) (node (node (node (lf 9597689991) (lf 112163608428616) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 8781713103371979554824) (lf 16308936883) (lf 16308936883)) (lf 119311441666201) (lf 140204310388927)) (node (node (lf 114358739894408) (lf 1062934733740933134) (lf 114358739894408) (lf 114358739894408)) (node (lf 1564843) (lf 1071957873766367264) (lf 1564843) (lf 1564843)) (lf 15101321375) (lf 3162407)) (node (node (lf 7896026205551489900690) (lf 1130533261190987832) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 57729259970569) (lf 8781541992974418231352) (lf 57729259970569) (lf 57729259970569)) (lf 7986798631) (lf 3211625)) (node (node (lf 855771350710796430) (lf 1153059509825962102) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14295916691) (lf 9076897092324469669996) (lf 14295916691) (lf 14295916691)) (lf 16443662547) (lf 86871887822876))) (node (node (node (lf 1188989885655097350) (lf 9372081008709192351820) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 103916265447573) (lf 9445561705045130936332) (lf 103916265447573) (lf 103916265447573)) (lf 778315) (lf 141304291885280)) (node (node (lf 83418980840614172431630340) (lf 1130494776001740822) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 21475295264) (lf 1062963868517138464) (lf 21475295264) (lf 21475295264)) (lf 123709890961617) (lf 3408183)) (node (node (lf 48930482233365) (lf 1130531063107223622) (lf 48930482233365) (lf 48930482233365)) (node (lf 114912455598217) (lf 8560226106682844512324) (lf 114912455598217) (lf 114912455598217)) (lf 15638241481) (lf 3309943)) (node (node (lf 1351717) (lf 7674521149379438624776) (lf 1351717) (lf 1351717)) (lf 134705007239381) (lf 1103514964915290292) (lf 139648446742556))))) (node (node (node (node (node (lf 90117) (lf 139648446742556) (lf 90117) (lf 90117)) (node (lf 125356406513796) (lf 972852292208558088) (lf 125356406513796) (lf 125356406513796)) (lf 134704470204565) (lf 69826975031351)) (node (node (lf 10268778631) (lf 138552827412566) (lf 10268778631) (lf 10268778631)) (node (lf 134702322458773) (lf 972855590743441422) (lf 134702322458773) (lf 134702322458773)) (lf 1810635) (lf 3219847)) (node (node (lf 99516339626131) (lf 1062934734277804054) (lf 99516339626131) (lf 99516339626131)) (node (lf 175930450837536) (lf 1108004263508508704) (lf 175930450837536) (lf 175930450837536)) (lf 1153045214564942040) (lf 3309881)) (node (node (lf 48930482233353) (lf 1130537660177088582) (lf 48930482233353) (lf 48930482233353)) (node (lf 119311039013001) (lf 8707836088069808390212) (lf 119311039013001) (lf 119311039013001)) (lf 16040960235) (lf 3375485))) (node (node (node (lf 1409392645) (lf 117658348077086) (lf 1409392645) (lf 1409392645)) (node (lf 15637880999) (lf 7969822176946659196936) (lf 15637880999) (lf 15637880999)) (lf 122610110881991) (lf 1040507)) (node (node (lf 1155085) (lf 747672313188892680) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 7674674278363839266836) (lf 135802102669479) (lf 135802102669479)) (lf 8389402717) (lf 3195149)) (node (node (lf 1237015) (lf 135248185573408) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 7969930278730879074340) (lf 1630279) (lf 1630279)) (lf 7315726437) (lf 3293509)) (node (node (lf 972878684850667656) (lf 1062977065811017832) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 100344827939109294114947084) (lf 9076861042636729712710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307833233612) (lf 6715326495137909162008))) (node (node (node (lf 1105927) (lf 109963377180726) (lf 1105927) (lf 1105927)) (node (lf 7449403407) (lf 7969930263337716285448) (lf 7449403407) (lf 7449403407)) (lf 53332287348761) (lf 9445872513899808129212)) (node (node (lf 10671480971) (lf 882790748511567884) (lf 10671480971) (lf 10671480971)) (node (lf 101717107974297) (lf 9002947939163911618582) (lf 101717107974297) (lf 101717107974297)) (lf 14832738461) (lf 3359007)) (node (node (lf 118207768879239) (lf 1130533259983028262) (lf 118207768879239) (lf 118207768879239)) (node (lf 48933703852103) (lf 8707800042780114944038) (lf 48933703852103) (lf 48933703852103)) (lf 16443547845) (lf 3342681)) (node (node (lf 121506572181645) (lf 1130538762238869612) (lf 121506572181645) (lf 121506572181645)) (node (lf 8707854109071898083468) (lf 9076861052532334362712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8657936489) (lf 1245208))) (node (node (node (lf 11208351879) (lf 117661435084876) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 9445804897225986129928) (lf 31339638579237) (lf 31339638579237)) (lf 8265118743802991411352) (lf 2105473)) (node (node (lf 12013707411) (lf 1130512368053829652) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 1044942872669356064) (lf 2056347) (lf 2056347)) (lf 53332690018337) (lf 3326247)) (node (node (lf 13745439023113) (lf 1153059505665212472) (lf 13745439023113) (lf 13745439023113)) (node (lf 114912455614661) (lf 8781623057767711047736) (lf 114912455614661) (lf 114912455614661)) (lf 15638257831) (lf 3285391)) (node (node (lf 18144022470681) (lf 7305550239107557474312) (lf 18144022470681) (lf 18144022470681)) (lf 48933972369477) (lf 2007157) (lf 98966515908636)))) (node (node (node (node (lf 1106053) (lf 7527091324072197799966) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 1107960283042938888) (lf 12282290311) (lf 12282290311)) (lf 9002984002601856041108) (lf 13798700558169410289718)) (node (node (lf 1253513) (lf 2080894) (lf 1253513) (lf 1253513)) (node (lf 9002839869819446395028) (lf 8560027918612425900046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827019) (lf 3293443)) (node (node (lf 117108525703317) (lf 1130537656955863062) (lf 117108525703317) (lf 117108525703317)) (node (lf 11953940561512800755716) (lf 1108013059601661984) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 843877) (lf 3473723)) (node (node (lf 101715094462613) (lf 1062963871671484496) (lf 101715094462613) (lf 101715094462613)) (node (lf 8560262138234951729288) (lf 9076861041537218084932) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943787) (lf 3473789))) (node (node (node (lf 4630683653) (lf 7896026217641687826484) (lf 4630683653) (lf 4630683653)) (node (lf 15637880997) (lf 7674728314962298044424) (lf 15637880997) (lf 15637880997)) (lf 118211661586583) (lf 2056435)) (node (node (lf 10537246859) (lf 1130512367248523272) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651925158) (lf 8781623037976501747732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820701) (lf 3195157)) (node (node (lf 47832447049751) (lf 1130517866685792292) (lf 47832447049751) (lf 47832447049751)) (node (lf 127008023060679) (lf 9002947946860493013028) (lf 127008023060679) (lf 127008023060679)) (lf 7315693637) (lf 3227975)) (node (node (lf 253979) (lf 1130538761970434152) (lf 253979) (lf 253979)) (node (lf 112713566560397) (lf 8560262142076933308496) (lf 112713566560397) (lf 112713566560397)) (lf 1957999) (lf 98966247473176))) (node (node (node (lf 4764803079) (lf 9298077847537477845046) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 9076734907762302648328) (lf 1466419) (lf 1466419)) (lf 12691760790363645214744) (lf 14093889002893577470046)) (node (node (lf 14026924173) (lf 1071941932861472780) (lf 14026924173) (lf 14026924173)) (node (lf 172631513251866) (lf 972867685371379744) (lf 172631513251866) (lf 172631513251866)) (lf 8523620447) (lf 3244321)) (node (node (lf 118209782145171) (lf 1130538757541249062) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933166964745) (lf 8781713119864653971494) (lf 48933166964745) (lf 48933166964745)) (lf 7449944167) (lf 3490145)) (node (node (lf 990895282651873420) (lf 1130538762373087342) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6510223433) (lf 8781713156148537688168) (lf 6510223433) (lf 6510223433)) (lf 1657395038999380048) (lf 9298113859841822457880))) (node (node (node (lf 13356032135) (lf 116561923440716) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 936825693675978764) (lf 31339638464533) (lf 31339638464533)) (lf 1008925627771322520) (lf 8658083937)) (node (node (lf 1220629) (lf 1062934734143586324) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 1153029265336860704) (lf 16980091037) (lf 16980091037)) (lf 106390194929471084095537184) (lf 3506477)) (node (node (lf 31338296188951) (lf 1130531062973005892) (lf 31338296188951) (lf 31338296188951)) (node (lf 119311039013063) (lf 7674737355146901635140) (lf 119311039013063) (lf 119311039013063)) (lf 16577781959) (lf 3482023)) (node (node (lf 53328528793625) (lf 666607513789169672) (lf 53328528793625) (lf 53328528793625)) (lf 64327135043605) (lf 13724904574675183108148) (lf 7822338307344378200092)))) (node (node (node (node (lf 1204359) (lf 112160789856286) (lf 1204359) (lf 1204359)) (node (lf 1368229) (lf 8781388844198808289288) (lf 1368229) (lf 1368229)) (lf 48934106587207) (lf 140204310192311)) (node (node (lf 1006739467) (lf 139652204838996) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 8560262105793049591822) (lf 31339772796967) (lf 31339772796967)) (lf 2056403) (lf 3514795)) (node (node (lf 99516339626117) (lf 138001863180320) (lf 99516339626117) (lf 99516339626117)) (node (lf 125908377247941) (lf 1108019656671526944) (lf 125908377247941) (lf 125908377247941)) (lf 1892581) (lf 3375425)) (node (node (lf 119309428007063) (lf 1130537660848177232) (lf 119309428007063) (lf 119309428007063)) (node (lf 13758980235) (lf 8560226107782356140102) (lf 13758980235) (lf 13758980235)) (lf 8389501035) (lf 3383707))) (node (node (node (lf 13221568645) (lf 9298077846437966217268) (lf 13221568645) (lf 13221568645)) (node (lf 1908873) (lf 8781532959386884407304) (lf 1908873) (lf 1908873)) (lf 9076798002144061571270) (lf 14020102025499227619436)) (node (node (lf 13758472325) (lf 1062934733338279944) (lf 13758472325) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 882787994900365334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3277079)) (node (node (lf 84023517546408279848181766) (lf 1130511269750145062) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 126457260597382) (lf 8781695104366632828964) (lf 126457260597382) (lf 126457260597382)) (lf 6778560549) (lf 3490125)) (node (node (lf 1269899) (lf 1071986464089030764) (lf 1269899) (lf 1269899)) (node (lf 114912724033677) (lf 9445795929609149972560) (lf 114912724033677) (lf 114912724033677)) (lf 139654017663206) (lf 109961363914776))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (node (lf 11289920813158069854226) (lf 8781623031379431981064) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 119311441764505) (lf 141304358887647)) (node (node (lf 14026907785) (lf 1130517865209397262) (lf 14026907785) (lf 14026907785)) (node (lf 1548443) (lf 1107976775717404704) (lf 1548443) (lf 1548443)) (lf 8523603999) (lf 3260709)) (node (node (lf 118209782145159) (lf 1130522266074546232) (lf 118209782145159) (lf 118209782145159)) (node (lf 44535120437257) (lf 7674728341350577111096) (lf 44535120437257) (lf 44535120437257)) (lf 7449927751) (lf 3195235)) (node (node (lf 10551681742394114621454) (lf 1153055653616320539) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 15101206729) (lf 9445804950002544263272) (lf 15101206729) (lf 15101206729)) (lf 7986913395) (lf 138548666662936))) (node (node (node (lf 9740205143286557491204) (lf 9298122895628379537484) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11363716797751741530132) (lf 7231952416195958210572) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1007709) (lf 1056865)) (node (node (lf 46731190542357) (lf 1130537656821645332) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325151) (lf 1071965570347876384) (lf 17114325151) (lf 17114325151)) (lf 123710025179345) (lf 3506479)) (node (node (lf 48932092846103) (lf 1130538759554515012) (lf 48932092846103) (lf 48932092846103)) (node (lf 119310502125705) (lf 8781541999571487998020) (lf 119310502125705) (lf 119310502125705)) (lf 1908841) (lf 3162487)) (node (node (lf 6509830173) (lf 675614713043927048) (lf 6509830173) (lf 6509830173)) (lf 117112149942421) (lf 1135041812513980628) (lf 117658213859356)))) (node (node (node (node (lf 872488965) (lf 138549069316126) (lf 872488965) (lf 872488965)) (node (lf 1515687) (lf 7969741112153366380552) (lf 1515687) (lf 1515687)) (lf 65426780905495) (lf 1112522164304265398)) (node (node (lf 11476787339) (lf 129752774959212) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258023) (lf 828743699054985236) (lf 65424633258023) (lf 65424633258023)) (lf 9224371956932425629850) (lf 3227913)) (node (node (lf 6641530511650192507012) (lf 129752774836256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 954875284611965060) (lf 7674674287159932289060) (lf 954875284611965060) (lf 954875284611965060)) (lf 1990887) (lf 3522881)) (node (node (lf 119309428007049) (lf 1130533263338471512) (lf 119309428007049) (lf 119309428007049)) (node (lf 44535388872717) (lf 8707836089169320017990) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639757) (lf 3539327))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (node (lf 7315169293) (lf 8560181037701221892104) (lf 7315169293) (lf 7315169293)) (lf 1777753) (lf 141304224719085)) (node (node (lf 1171471) (lf 1130538755527983112) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 1107967979624333334) (lf 3825655833) (lf 3825655833)) (lf 14832804045) (lf 3391773)) (node (node (lf 87421443301511) (lf 1130522264866586662) (lf 87421443301511) (lf 87421443301511)) (node (lf 44535120453701) (lf 7674674288259443916838) (lf 44535120453701) (lf 44535120453701)) (lf 15638241445) (lf 3424599)) (node (node (lf 10478164982626875818004) (lf 1130537662727225452) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8707854109071898132676) (lf 8707908156658962727000) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139654017663206) (lf 9298077831044803428376))) (node (node (node (lf 10134560903) (lf 112163608428616) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 9003074032256896827400) (lf 12282388627) (lf 12282388627)) (lf 123709622493385) (lf 9445881521099734106334)) (node (node (lf 1204243) (lf 1153059502846640142) (lf 1204243) (lf 1204243)) (node (lf 1564827) (lf 1107986671322202144) (lf 1564827) (lf 1564827)) (lf 17114587351) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 1130534360702631992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57730333810761) (lf 8707800052675719594040) (lf 57730333810761) (lf 57730333810761)) (lf 6912794663) (lf 3260777)) (node (node (lf 999886538786652302) (lf 5239505895649074839560) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16309215443) (lf 9445840980998586548332) (lf 16309215443) (lf 16309215443)) (lf 16443662515) (lf 7822131141761518780444))) (node (node (node (lf 1188989885655097348) (lf 1736788) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 101716973625493) (lf 8781623033578455236620) (lf 101716973625493) (lf 101716973625493)) (lf 778267) (lf 17249059040)) (node (node (lf 83418980840616371656237060) (lf 1130504671606538262) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 21475885112) (lf 1107999865461932064) (lf 21475885112) (lf 21475885112)) (lf 141302345474265) (lf 3424567)) (node (node (lf 31337759285257) (lf 1062958374113345606) (lf 31337759285257) (lf 31337759285257)) (node (lf 128107668906181) (lf 8707800059272789360708) (lf 128107668906181) (lf 128107668906181)) (lf 128108541542600) (lf 3342711)) (node (node (lf 6778429477) (lf 747672307484590088) (lf 6778429477) (lf 6778429477)) (lf 134704738771141) (lf 9298262528114529304756) (lf 116558702215196))))) (node (node (node (node (node (lf 155653) (lf 9372080982320913285148) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 1044909887320227848) (lf 1368103) (lf 1368103)) (lf 9003002018649834406084) (lf 13798732086116386390102)) (node (node (lf 110511187370119) (lf 139652339056726) (lf 110511187370119) (lf 110511187370119)) (node (lf 6936804533563976614036) (lf 1107963581577822222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056413) (lf 3227907)) (node (node (lf 117108525670547) (lf 1130533258909286422) (lf 117108525670547) (lf 117108525670547)) (node (lf 1613893) (lf 1153040260453302304) (lf 1613893) (lf 1613893)) (lf 1153045214564942032) (lf 3359035)) (node (node (lf 48932092911641) (lf 1130538759688732742) (lf 48932092911641) (lf 48932092911641)) (node (lf 8560262142083443769540) (lf 8781623064364780814404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726091) (lf 3391869))) (node (node (node (lf 2483134469) (lf 138549069316126) (lf 2483134469) (lf 2483134469)) (node (lf 1515685) (lf 8707691939896383438856) (lf 1515685) (lf 1515685)) (lf 135804250415303) (lf 1007723)) (node (node (lf 5167489029) (lf 1130494775062216712) (lf 5167489029) (lf 5167489029)) (node (lf 135802102669463) (lf 7969822183543728963604) (lf 135802102669463) (lf 135802102669463)) (lf 6510321693) (lf 3244301)) (node (node (lf 30238650343447) (lf 138005219033120) (lf 30238650343447) (lf 30238650343447)) (node (lf 1468220762355195910) (lf 8560226089090658467876) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 7852597349) (lf 3342661)) (node (node (lf 972878684850651272) (lf 1130533264412213352) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 100344827939109294114897932) (lf 9445795924111591833670) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 138554371817676) (lf 86871619387416))) (node (node (node (lf 1006706695) (lf 7822338321638029361206) (lf 1006706695) (lf 1006706695)) (node (lf 20267188238) (lf 8560226073697495678984) (lf 20267188238) (lf 20267188238)) (lf 53332287332425) (lf 9335178535360133824700)) (node (node (lf 10671480967) (lf 1130531059214909452) (lf 10671480967) (lf 10671480967)) (node (lf 12416639129) (lf 9076861016248450646038) (lf 12416639129) (lf 12416639129)) (lf 16980353181) (lf 3408159)) (node (node (lf 118209782161559) (lf 1071947981182058534) (lf 118209782161559) (lf 118209782161559)) (node (lf 57729796874311) (lf 9002947947960004640806) (lf 57729796874311) (lf 57729796874311)) (lf 16443547813) (lf 3318163)) (node (node (lf 846763051944411276) (lf 1153059509154873452) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1712209) (lf 9076870059731589120088) (lf 1712209) (lf 1712209)) (lf 7315726417) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 1671244) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864371) (lf 7969633027961332547596) (lf 64325255864371) (lf 64325255864371)) (lf 1008925627905638552) (lf 8658083965)) (node (node (lf 14161191059) (lf 1130517865612050452) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 1062957271447273504) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 53332287299617) (lf 3375405)) (node (node (lf 31337759301653) (lf 1130512371275055172) (lf 31337759301653) (lf 31337759301653)) (node (lf 119310502125765) (lf 8707908139066776682552) (lf 119310502125765) (lf 119310502125765)) (lf 16577847527) (lf 3375473)) (node (node (lf 2214846493) (lf 7969633025762309292040) (lf 2214846493) (lf 2214846493)) (lf 64327403610181) (lf 68727329415221) (lf 100066027552796)))) (node (node (node (node (lf 1138821) (lf 100066161770526) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 1152996279987732488) (lf 15503646887) (lf 15503646887)) (lf 9003002017000365523092) (lf 13798732086115580952630)) (node (node (lf 13490135177) (lf 139654889193596) (lf 13490135177) (lf 13490135177)) (node (lf 9002857884217955877012) (lf 7969876223440722624526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2056415) (lf 3350935)) (node (node (lf 99516071190661) (lf 1130538756467507222) (lf 99516071190661) (lf 99516071190661)) (node (lf 11953940565910847266820) (lf 1108015258624950304) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 942181) (lf 3506491)) (node (node (lf 119307280507029) (lf 1062963869524000848) (lf 119307280507029) (lf 119307280507029)) (node (lf 8560262142083443769480) (lf 9445795923012080205892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187) (lf 3506557))) (node (node (node (lf 4630814725) (lf 100067638165556) (lf 4630814725) (lf 4630814725)) (node (lf 15637717129) (lf 7969876220142187741192) (lf 15637717129) (lf 15637717129)) (lf 135804116164759) (lf 2056427)) (node (node (lf 13758472331) (lf 1130517864806744072) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925142) (lf 9076861015148939018260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369933) (lf 3277077)) (node (node (lf 84022336846697872777953286) (lf 1062939682415673380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 118210990497927) (lf 9076734923155465437220) (lf 118210990497927) (lf 118210990497927)) (lf 7315693605) (lf 3293511)) (node (node (lf 1286299) (lf 1153049058358591592) (lf 1286299) (lf 1286299)) (node (lf 130305886871693) (lf 8781713142954398154832) (lf 130305886871693) (lf 130305886871693)) (lf 909419) (lf 7379517368183718068248))) (node (node (node (lf 1543626759) (lf 116560447045686) (lf 1543626759) (lf 1543626759)) (node (lf 3691421747) (lf 9445669789237164769288) (lf 3691421747) (lf 3691421747)) (lf 12691792317210438467608) (lf 14093889002893577404510)) (node (node (lf 1171593) (lf 1130537656284774412) (lf 1171593) (lf 1171593)) (node (lf 1564861) (lf 1107975676205760544) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3178789)) (node (node (lf 100615985488007) (lf 1153059504457252902) (lf 100615985488007) (lf 100615985488007)) (node (lf 57729259986953) (lf 9076861025044543668262) (lf 57729259986953) (lf 57729259986953)) (lf 7986815079) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 1153052356893474926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1513262256791060552) (lf 9003074085033454960744) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1657395038999347280) (lf 9371900836136794882072))) (node (node (node (lf 7305658333200028598407) (lf 9298113888429124780108) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864357) (lf 1062926485121400844) (lf 64325255864357) (lf 64325255864357)) (lf 778333) (lf 8658067553)) (node (node (lf 15944596496403) (lf 1130533258775068692) (lf 15944596496403) (lf 15944596496403)) (node (lf 138551150149788) (lf 972886377069330464) (lf 138551150149788) (lf 138551150149788)) (lf 106390194929471084095471648) (lf 3359023)) (node (node (lf 48930482233367) (lf 1062957274601717828) (lf 48930482233367) (lf 48930482233367)) (node (lf 128107132035271) (lf 7969885260326791331908) (lf 128107132035271) (lf 128107132035271)) (lf 16577781927) (lf 3195253)) (node (node (lf 6509830175) (lf 6789068426640514777096) (lf 6509830175) (lf 6509830175)) (lf 102762089264516544363790356) (lf 139104664576181) (lf 112160655638556)))) (node (node (node (node (lf 1204363) (lf 9298077834343338311710) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 7231871349203642138632) (lf 12416508069) (lf 12416508069)) (lf 65426915254343) (lf 1144050111280365782)) (node (node (lf 9597722763) (lf 138553498501216) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 8707836058382994440206) (lf 31339772698647) (lf 31339772698647)) (lf 1728667) (lf 3547567)) (node (node (lf 117108525670533) (lf 138001997414432) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289221) (lf 1153056753127964704) (lf 117111747289221) (lf 117111747289221)) (lf 1925349) (lf 3408193)) (node (node (lf 101715094446217) (lf 1153059507275825232) (lf 101715094446217) (lf 101715094446217)) (node (lf 128656552321162) (lf 9002947965552190685254) (lf 128656552321162) (lf 128656552321162)) (lf 1024109) (lf 3408255))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279761125512) (lf 9002893888271801679880) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 8191327264458147414166) (lf 14020102025499227619420)) (node (node (lf 13758603405) (lf 1130533257969762312) (lf 13758603405) (lf 13758603405)) (node (lf 1515577) (lf 936831191234117654) (lf 1515577) (lf 1515577)) (lf 15101305037) (lf 3293463)) (node (node (lf 87421443301523) (lf 1130512369261789222) (lf 87421443301523) (lf 87421443301523)) (node (lf 1035945575462789254) (lf 8781713118765142343716) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906709733) (lf 3178833)) (node (node (lf 1286173) (lf 1071986461941547116) (lf 1286173) (lf 1286173)) (node (lf 130306155323533) (lf 9445804936808404729936) (lf 130306155323533) (lf 130306155323533)) (lf 16040935654) (lf 109961363914776))) (node (node (node (lf 4764917767) (lf 9298122883533751631926) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 8707908112678497615880) (lf 12282405043) (lf 12282405043)) (lf 123709622509769) (lf 141304358887615)) (node (node (lf 1712269) (lf 1130522263255973902) (lf 1712269) (lf 1712269)) (node (lf 2056381) (lf 936849882931986464) (lf 2056381) (lf 2056381)) (lf 15101321431) (lf 3309861)) (node (node (lf 6715326495144419672198) (lf 1130531062167699512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57730333745221) (lf 8707746009480191049784) (lf 57730333745221) (lf 57730333745221)) (lf 7449927719) (lf 3342691)) (node (node (lf 10551960966121102983190) (lf 1153059509691744372) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 5839167571) (lf 9076870070726705397868) (lf 5839167571) (lf 5839167571)) (lf 7986896947) (lf 139648178307096))) (node (node (node (lf 1188989884648439812) (lf 138552156323916) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 99517816152213) (lf 7674674273965792755724) (lf 99517816152213) (lf 99517816152213)) (lf 761883) (lf 141304359002337)) (node (node (lf 46732801155093) (lf 1130538756333289492) (lf 46732801155093) (lf 46732801155093)) (node (lf 139650796011678) (lf 1107994367903711264) (lf 139650796011678) (lf 139650796011678)) (lf 141302345490649) (lf 3195187)) (node (node (lf 18143619751945) (lf 1153059506470518852) (lf 18143619751945) (lf 18143619751945)) (node (lf 119311039013061) (lf 9002902928456405270596) (lf 119311039013061) (lf 119311039013061)) (lf 1621353597059760200) (lf 3252619)) (node (node (lf 6509830169) (lf 6124994647185017716744) (lf 6509830169) (lf 6509830169)) (lf 134704470319253) (lf 1135041812513980596) (lf 1277980)))) (node (node (node (node (lf 1409359877) (lf 139648580960286) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 8560036922513145774088) (lf 1368201) (lf 1368201)) (lf 103366625961301253300994070) (lf 1144050110474928310)) (node (node (lf 13624270987) (lf 1130481580922486792) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 972858889278324756) (lf 65424633159703) (lf 65424633159703)) (lf 1810525) (lf 3260681)) (node (node (lf 7822122132367603810436) (lf 130852286480416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1026932878649892996) (lf 8707691955289546227748) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1990891) (lf 3547567)) (node (node (lf 828746454143238280) (lf 1130534362850115672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 59928820162573) (lf 8781623065464292442182) (lf 59928820162573) (lf 59928820162573)) (lf 139104127590605) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (node (lf 20132954124) (lf 8707754990291166740488) (lf 20132954124) (lf 20132954124)) (lf 53332287348821) (lf 9445872513900345131228)) (node (node (lf 2080497675) (lf 1153059502443986952) (lf 2080497675) (lf 2080497675)) (node (lf 3825639449) (lf 7674584207470803320854) (lf 3825639449) (lf 3825639449)) (lf 16980353237) (lf 3440925)) (node (node (lf 100615985504407) (lf 1044926381270302758) (lf 100615985504407) (lf 100615985504407)) (node (lf 48933166964805) (lf 7969876236634862157862) (lf 48933166964805) (lf 48933166964805)) (lf 16443613413) (lf 3211609)) (node (node (lf 10478164982626875817996) (lf 1108015258624950299) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8117504253868195217548) (lf 8781695132953935151192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449976937) (lf 9371864807339775852568))) (node (node (node (lf 11208302727) (lf 1638472) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 9076861008551869251592) (lf 16308953267) (lf 16308953267)) (lf 123709622493337) (lf 9445881521099733975230)) (node (node (lf 1543675923) (lf 1130485979774369812) (lf 1543675923) (lf 1543675923)) (node (lf 2056383) (lf 891820483057057824) (lf 2056383) (lf 2056383)) (lf 14967038111) (lf 3227943)) (node (node (lf 7896026205551489900678) (lf 1130537659237564472) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 48933703852041) (lf 8781587028970692018232) (lf 48933703852041) (lf 48933703852041)) (lf 16040927463) (lf 3309929)) (node (node (lf 999903581552459926) (lf 8781280757807751200776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14430134419) (lf 9445840982098098176110) (lf 14430134419) (lf 14430134419)) (lf 16577880275) (lf 86871887822876))) (node (node (node (lf 10268778631) (lf 138552693194836) (lf 10268778631) (lf 10268778631)) (node (lf 134702591025301) (lf 8781695091172493295628) (lf 134702591025301) (lf 134702591025301)) (lf 679963) (lf 17249042656)) (node (node (lf 86321931657363) (lf 1130511268676403222) (lf 86321931657363) (lf 86321931657363)) (node (lf 175930450837536) (lf 1044953867785797664) (lf 175930450837536) (lf 175930450837536)) (lf 141302345474257) (lf 3178809)) (node (node (lf 48929945329673) (lf 1130533262130511942) (lf 48929945329673) (lf 48929945329673)) (node (lf 119310502109321) (lf 9002947964452679057476) (lf 119310502109321) (lf 119310502109321)) (lf 1925227) (lf 3449251)) (node (node (lf 1315106070263537668) (lf 828737101985218568) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 119311307415701) (lf 1135041811574325428) (lf 9298113862040845713436))))) (node (node (node (node (node (lf 155659) (lf 98966650126366) (lf 155659) (lf 155659)) (node (lf 6912663591) (lf 1062924286098145288) (lf 6912663591) (lf 6912663591)) (lf 8117540287063797563540) (lf 13798732086116386390070)) (node (node (lf 10268778629) (lf 1835104) (lf 10268778629) (lf 10268778629)) (node (lf 9002857885867424759972) (lf 7674584203072756809742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810587) (lf 3260675)) (node (node (lf 86321931657349) (lf 1071941933532561430) (lf 86321931657349) (lf 86321931657349)) (node (lf 46734412161093) (lf 1062977062656868384) (lf 46734412161093) (lf 46734412161093)) (lf 1153045214564909264) (lf 3391803)) (node (node (lf 48932092846089) (lf 1153059506604736582) (lf 48932092846089) (lf 48932092846089)) (node (lf 7969930299079227113608) (lf 8707908145663846449220) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726059) (lf 3416479))) (node (node (node (lf 4630618117) (lf 139648580960286) (lf 4630618117) (lf 4630618117)) (node (lf 1351817) (lf 8781478916191355863048) (lf 1351817) (lf 1351817)) (lf 119311441649815) (lf 2072827)) (node (node (lf 5167620109) (lf 1130504670667014152) (lf 5167620109) (lf 5167620109)) (node (lf 135801968320663) (lf 8707800032884510294036) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3244303)) (node (node (lf 47830836387863) (lf 140754333728800) (lf 47830836387863) (lf 47830836387863)) (node (lf 1468229558448218118) (lf 8707800041680603316260) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7047258181) (lf 3162439)) (node (node (lf 1269787) (lf 1130534363923857512) (lf 1269787) (lf 1269787)) (node (lf 114912724082885) (lf 9076870049835984470086) (lf 114912724082885) (lf 114912724082885)) (lf 1135037413930598604) (lf 9297870665461944008728))) (node (node (node (lf 1543577607) (lf 7896125297933001785398) (lf 1543577607) (lf 1543577607)) (node (lf 20267778086) (lf 8707800026287440527368) (lf 20267778086) (lf 20267778086)) (lf 53332287332377) (lf 2089087)) (node (node (lf 86871016292486) (lf 1062934733606715404) (lf 86871016292486) (lf 86871016292486)) (node (lf 12416622745) (lf 9445831926520331796502) (lf 12416622745) (lf 12416622745)) (lf 1826911) (lf 3440927)) (node (node (lf 100615985488019) (lf 1130534359494672422) (lf 100615985488019) (lf 100615985488019)) (node (lf 44535120453641) (lf 9445669805729839185958) (lf 44535120453641) (lf 44535120453641)) (lf 15369543845) (lf 3375457)) (node (node (lf 990878240020267148) (lf 1130537662861443182) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436448841) (lf 9445804941206451241048) (lf 5436448841) (lf 5436448841)) (lf 8657903697) (lf 139648178307096))) (node (node (node (lf 11208417415) (lf 139651667968076) (lf 11208417415) (lf 11208417415)) (node (lf 29140480991253) (lf 8559928838321111941132) (lf 29140480991253) (lf 29140480991253)) (lf 977398781112287384) (lf 8658083937)) (node (node (lf 14161207443) (lf 1130522263658627092) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 1071964470836232224) (lf 12685058205) (lf 12685058205)) (lf 70925010280481) (lf 3391789)) (node (node (lf 48929945346069) (lf 1130517868833275972) (lf 48929945346069) (lf 48929945346069)) (node (lf 128106595147973) (lf 9076861034940148318264) (lf 128106595147973) (lf 128106595147973)) (lf 16040911047) (lf 3408241)) (node (node (lf 53328528793629) (lf 8559928836122088685576) (lf 53328528793629) (lf 53328528793629)) (lf 48933972254741) (lf 68727329169461) (lf 100066027552796)))) (node (node (node (node (lf 1204357) (lf 109961766567966) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 7674584199774221926408) (lf 15503515783) (lf 15503515783)) (lf 9003002018649834291348) (lf 140204310421687)) (node (node (lf 1646729) (lf 117661971955796) (lf 1646729) (lf 1646729)) (node (lf 9002857885867424645268) (lf 8560172033800502018062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1826971) (lf 3449251)) (node (node (lf 117108257235077) (lf 1153059503383511062) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747322053) (lf 1108016358136594464) (lf 117111747322053) (lf 117111747322053)) (lf 942183) (lf 3522875)) (node (node (lf 101715094462601) (lf 1130533262801600592) (lf 101715094462601) (lf 101715094462601)) (node (lf 8560262142083443753096) (lf 9445804930211334963268) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1941613) (lf 3539325))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (node (lf 1515657) (lf 8560172030501967134728) (lf 1515657) (lf 1515657)) (lf 122609976533143) (lf 2072701)) (node (node (lf 112710479093899) (lf 1130522262853320712) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076626847213796245654) (lf 738672804677025814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241755165) (lf 3326229)) (node (node (lf 84023517438318590189256710) (lf 1153059504323035172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 126458200129735) (lf 9445669804630327558180) (lf 126458200129735) (lf 126458200129735)) (lf 7852564549) (lf 3342663)) (node (node (lf 1302683) (lf 1153059508886437992) (lf 1302683) (lf 1302683)) (node (lf 121510062301381) (lf 9003074071839315427408) (lf 121510062301381) (lf 121510062301381)) (lf 1040495) (lf 100065759117336))) (node (node (node (lf 2617368583) (lf 1490998) (lf 2617368583) (lf 2617368583)) (node (lf 3691405331) (lf 8560262102494514708488) (lf 3691405331) (lf 3691405331)) (lf 123709622509781) (lf 141304358953199)) (node (node (lf 1712271) (lf 1153059502712422412) (lf 1712271) (lf 1712271)) (node (lf 1548467) (lf 972868784883023904) (lf 1548467) (lf 1548467)) (lf 8523604055) (lf 3195173)) (node (node (lf 118208171532423) (lf 1130511270958104632) (lf 118208171532423) (lf 118208171532423)) (node (lf 48933703852101) (lf 9445795906519405789222) (lf 48933703852101) (lf 48933703852101)) (lf 7047274567) (lf 3539297)) (node (node (lf 1302559) (lf 1153059509289091182) (lf 1302559) (lf 1302559)) (node (lf 14027432137) (lf 9076861061328427384936) (lf 14027432137) (lf 14027432137)) (lf 1657395038865129552) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 9371900864724097204300) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 1107962482066194444) (lf 64325255864341) (lf 64325255864341)) (lf 761939) (lf 1056893)) (node (node (lf 15944596496389) (lf 1071941933398343700) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819292319) (lf 1044943972181000224) (lf 12819292319) (lf 12819292319)) (lf 106390194929471083827036192) (lf 3408175)) (node (node (lf 31337759301641) (lf 1130533261996294212) (lf 31337759301641) (lf 31337759301641)) (node (lf 114912455614601) (lf 8560181070686570725444) (lf 114912455614601) (lf 114912455614601)) (lf 15503777959) (lf 3277173)) (node (node (lf 2214830105) (lf 7969660047360073564168) (lf 2214830105) (lf 2214830105)) (lf 102762974726248130400632852) (lf 139104664461493) (lf 9298077833243826683932)))) (node (node (node (node (lf 80273610948740) (lf 116558836432926) (lf 80273610948740) (lf 80273610948740)) (node (lf 11208532105) (lf 7305658325498614562824) (lf 11208532105) (lf 11208532105)) (lf 48934106488855) (lf 1144050111280365750)) (node (node (lf 11476770955) (lf 139653010145376) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 9076861011850404134926) (lf 65424767508519) (lf 65424767508519)) (lf 2056395) (lf 3178761)) (node (node (lf 117110136348821) (lf 118757658394656) (lf 117110136348821) (lf 117110136348821)) (node (lf 125907840311429) (lf 7674593222366639472676) (lf 125907840311429) (lf 125907840311429)) (lf 1990885) (lf 3473729)) (node (node (lf 119307280490633) (lf 1130531064315183192) (lf 119307280490633) (lf 119307280490633)) (node (lf 1679437) (lf 9076734941847163109446) (lf 1679437) (lf 1679437)) (lf 893005) (lf 3441023))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 7674737322161552801800) (lf 15771984011) (lf 15771984011)) (lf 9076798002144061571222) (lf 14020102025499227553884)) (node (node (lf 112710479093893) (lf 1130534357481406472) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655861) (lf 972859988789952534) (lf 3825655861) (lf 3825655861)) (lf 16980386013) (lf 3326231)) (node (node (lf 100615582834835) (lf 1130517866820010022) (lf 100615582834835) (lf 100615582834835)) (node (lf 126458200121478) (lf 9076861023945032040484) (lf 126458200121478) (lf 126458200121478)) (lf 16443580645) (lf 3424597)) (node (node (lf 18143888187405) (lf 1130534364192292972) (lf 18143888187405) (lf 18143888187405)) (node (lf 130306960629957) (lf 9445831958406169002064) (lf 130306960629957) (lf 130306960629957)) (lf 17047609578) (lf 112160387203096))) (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 8781695088973470040072) (lf 12148170899) (lf 12148170899)) (lf 123709622509721) (lf 140204310388959)) (node (node (lf 1712265) (lf 1130531059349127182) (lf 1712265) (lf 1712265)) (node (lf 1564851) (lf 972878680487821344) (lf 1564851) (lf 1564851)) (lf 17114603743) (lf 3326245)) (node (node (lf 7895918115861830975622) (lf 1062950677531951160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 48933166948361) (lf 7674737348549831868472) (lf 48933166948361) (lf 48933166948361)) (lf 7986798663) (lf 3178857)) (node (node (lf 10551960966121102983182) (lf 1153056754939986038) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14430150867) (lf 9445804952201567518828) (lf 14430150867) (lf 14430150867)) (lf 16577896691) (lf 9372080980121890029592))) (node (node (node (lf 9740205143286557491204) (lf 139651667968076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702322573461) (lf 8707691942095406694412) (lf 134702322573461) (lf 134702322573461)) (lf 778323) (lf 17249059068)) (node (node (lf 46732801187861) (lf 1153059503249293332) (lf 46732801187861) (lf 46732801187861)) (node (lf 8657510433) (lf 1153030364848504864) (lf 8657510433) (lf 8657510433)) (lf 141302345490641) (lf 3424565)) (node (node (lf 31338296188949) (lf 1130522267014070342) (lf 31338296188949) (lf 31338296188949)) (node (lf 128107132035269) (lf 7969930296323065118788) (lf 128107132035269) (lf 128107132035269)) (lf 15638257865) (lf 3277175)) (node (node (lf 10625756950164884652056) (lf 7305586267904576503816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 121510599237829) (lf 1135041812513849524) (lf 138548935098396)))) (node (node (node (node (lf 2483101701) (lf 116558836432926) (lf 2483101701) (lf 2483101701)) (node (lf 1908903) (lf 8707610875103090622472) (lf 1908903) (lf 1908903)) (lf 119311441748167) (lf 9372058511608756486326)) (node (node (lf 13624500363) (lf 1130484879457419272) (lf 13624500363) (lf 13624500363)) (node (lf 11437512781245968695318) (lf 1107966880112705556) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 6510321749) (lf 3293449)) (node (node (lf 7822230218758660702340) (lf 135247849324571) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1026937276696404100) (lf 7674728330355460833316) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 133056612319460) (lf 3178821)) (node (node (lf 972861642219094152) (lf 1130538760896692312) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 59928551661581) (lf 8707908146763358076998) (lf 59928551661581) (lf 59928551661581)) (lf 1135037413930598604) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 139650057355316) (lf 13221798021) (lf 13221798021)) (node (lf 20133543972) (lf 8781541966586139164680) (lf 20133543972) (lf 20133543972)) (lf 48934106603545) (lf 9445872513900345131196)) (node (node (lf 2080497671) (lf 1130484879725854732) (lf 2080497671) (lf 2080497671)) (node (lf 1405154423445291032) (lf 7305658333195195957270) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 14832803997) (lf 3473693)) (node (node (lf 118208171548823) (lf 1130531060959739942) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729259987013) (lf 8560172046994641551398) (lf 57729259987013) (lf 57729259987013)) (lf 15906676933) (lf 3277145)) (node (node (lf 10478164980977407000588) (lf 1108015261108060268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8707800064226900869260) (lf 8781713147352444665944) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8657952873) (lf 116558433779736))) (node (node (node (lf 13355786375) (lf 117661166649416) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177462849682) (lf 9445795890026731372552) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 119311307448473) (lf 9445881521099197104318)) (node (node (lf 82814444134824463330082835) (lf 1130494775867523092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466523) (lf 936856480001851424) (lf 1466523) (lf 1466523)) (lf 17114587295) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 1107986673805738040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729796874249) (lf 9002947957855609290808) (lf 57729796874249) (lf 57729796874249)) (lf 16577798375) (lf 3342697)) (node (node (lf 999903581552459918) (lf 6051171642093026263048) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1089988771796639890) (lf 9445840985396633059444) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577880243) (lf 9297870667660967264284))) (node (node (node (lf 1122439) (lf 139652204838996) (lf 1122439) (lf 1122439)) (node (lf 103915996881045) (lf 9076861010750892507148) (lf 103915996881045) (lf 103915996881045)) (lf 1827037) (lf 3187075)) (node (node (lf 99516071190675) (lf 1130512368188047382) (lf 99516071190675) (lf 99516071190675)) (node (lf 21475885088) (lf 1062968266563715104) (lf 21475885088) (lf 21475885088)) (lf 141302345441489) (lf 3211577)) (node (node (lf 48932092846101) (lf 1071965573368102982) (lf 48932092846101) (lf 48932092846101)) (node (lf 128106595131529) (lf 9076734940747651481668) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 3187075)) (node (node (lf 12148056197) (lf 882780298318970888) (lf 12148056197) (lf 12148056197)) (lf 134704738771093) (lf 2023543) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p23822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c0258b2d0aae1c9c3bf86971a5d35365908b27043e2c5c2ad8b2300962c6c0c380790d321a8434f87810e221d143a9872f0dc2155c1948209165a10441488d4c9a9f139c5644d4d8abe174630d851d0ba216d4288857f1651155e2ab84150651352e6898b2b00ba2c5c02d8abd0016004c14a816b1a8233ec55086d9032e0ff43bf811f0dfa352613082be9a8f0bcc6a2c4df03b9350e3ae85749a830a541378c9319f534fe00585431a7b0fec18f4d3b84fa047a67bc16b052a04b467b82089a731d143704d378a4615d269ac55b06962b240c18cc09a671a84388872f064d34c62b2861f0a3a16ea697c0791a5b060c5644d2b8b4234a628e85f29a4f14bc1f2830c9a4b09bc07c4ca186d23282691c54d0c160afc2e88d2184c217e268fc06b187d34761eb84369a37175c2a1851e9a330f9c1864d17963634560b58ac89a27150c1fd8ca29a23011c098800500ed343e0b48ac89a1b0a7467d4d0b86720d942ba8527163d342600f801b14e1341e2ab841b06513416670804b1a071d7403b8d018e8a1a7a158c56b00be0cd2157c2af05ae0ac267fc04d03a204ba353c7750d4d33f6213833482af002c0ab4cfb8aa2014c1044cf981ba059414a8209026233de36f8cf58ec61aca147c065066504660ff811905170a3c167828a99e712cc678c4d50a0133be09f84dd086d33b608584bf081133ae212832e953b0ddc29c857a9537057454d817d15ad05760bd8187153905660ae801302b1181e3bf87730c0d33a62668c8a8bfb038408d445b8966116c28045f78bfa145c2fb45a9802a02bc60545a58b5214542d24ce785aa0b3433a865e99cb1e2c374c76b0dd1338e28084d70cee141a670c54f0ae9337e2a3820299bb0fcc24d4cdb8bae150c2fa4cd985a60b3426c81de99af0bbc1084cd581c2055a669c53f077216a25fdc2490c462fea668c7110ebd333e29f8c24999b038408f4ccb8c52189c33c4cc78bbe097a30ec5d70bf1186630c851b0c39305e0d78c17093504160828cc68f3715b41084509896612d419045078a1211fc283471d8f361c3e165871d0e1d1bee14f87970efa1bea664c5650c9e185a663c4bf17cd072e0d681ca998b1364280476d8f021db2661c64f0cf533061938ca500f1329e0258ca6997f02641ca4cbd852e082265dc55b064d32e618e800d072932de02b8328996b1b4c3b7c7630edd32ce0b4829d00e232c61048caf8b721a5a329c6530b6d32b603a86cf8d9e32ae3c08698995316e43ab473599361cd2653c32700ea3296393877f0d2d1cde3be873699470df4650c033063d327e28f862b0bba126a64ec37b0af5326e3bf87268c67188431945d98c56176264cc52706a20c2a2ecc5d90935325e1358529005207f264ac52706aa15d2649c2bf0db21dfc37e4c918be21902647c0e10239323626f82f30cbd300e1778c02991732042754c898c52136c309865c990f06ac09281d4990b166431b4c8389da320617f8c7f8e961d3438c41dd835e07721d2c58318f10e861d08471074931f624f844509d131ee0d484eb07d206ea321c4c10c8531e631386410c86175c29e851e98ef00f418d468380121a0c3404c3980d230e263ac4ed0c9a2fac3a34c2d800230b261cc431187131ce29c83188e030ffc2324689884a0cd233fc6fd0e0219fc34487730eb631c6305850d0ae931be12a82aa98db00f408f4c6b807a100c08f46ff98a21bfa634c77f0ead319e070815a8cc318a43304c658ec61c02631c03f002d31861f0844a98bf0d9c6244c5d8a7e0edc1904c5b98ae15d262cc7810d55315e628875898ab151c01f831c98a71d143914c518f021b3a627c5d70c353136213836b0661312e1b68c498ac20cca623c42706d60cd236bc03b0506047a346c68d0dad02860d980a0985b112c616830c988b1d8c39f4c3d802a057a361cc3d0d85310e2a085a2988318a410885690ada198261fc56f066530f63c98746822b04540828016987704040878016839312fc0e44c398ad60cda61bc56f066d30d62b7821098670f5c20646a58eea1a92356c7630d5930c625b82e9185f189c321473b8f021c8239cc7930e711b9e3c386e68d1f1a3c39d4c27835a309a616c7210f021cf2613c4c5184d30ae2ba8c298e421e043ac4c2785d6072a612c5830b41308e3b285ca8def1bdc3be87889843157c2bd4c1f8a6e17d428d857a8f23144c30b46938d261e323b4c5650c2d1d963c887930ec91a463488768980f18846034c1d981e0bf260dc7150d771e1c35d4c19981e0bea60bc0e703b930562ca8240982712c42ca8636982306a425881ba981f1e1438a4c0d85ce04245f34c0b8396071c173811e98130b140d14c07896218d2602c1110349300e0d7813d03b9300629b857a97ff150c18f4bfd8d9a16e63bf86d88b6f16dc28c85b88e371e6c17d86958d2a1c6a3a8c67f0ea214425fdcbfb0c99020e16280830282068a5fdc7990de31dac37846ed8f261bb25fcc0e1002d2fde0d781de97eb0f5c2044bf383fe08d23c2c7870f092fc60d582ff03ae2fbe3898bed8f261b0a364c74d0d912fae3c987908d830bfc3c887930e251a4e34986c0839306b408581c897d3147428c81af03ba04fc09e861a97cf06b40e44be5835212940f981ba97c706ac26681d489e302440d244ef89e211b4277430185760c025f0c3c910c9) (q (ReplayFast.packedGroup 6 0x8403b86990d3e1e043a287210e06187231fc5611ad918c62b0892b06e210942bd85170a6e14d430a861b16562c9c178864f05522cbc16786310c7e21822e8cd4d19462c7a1f4c17d07d2112a097cb25025e0eaa192c5d70c2904be11882331642283c2e8812f16462c6c0c387c2825f2c6c021812f00ce018458b8a870afe35542ad8d28825f15fc58d8043157a0c940978b16864b05bc657412f96362af40b7857f0086002c0098063150e2b240e880730d321a8434d812f0f021c443ba87210e5e1b2c1928d070afa04745968b29036a07dc17b84e119862cba300c53500f50c966a68600825f158c02186990d421a5c3c087110efe1c84340872f0d62341c596812f06f62c7c19284111b2e0f84186850b064d0c9635087110e5e0c92097caa101ba018c54385630086196400485d70416186c20880bd025d174659080430ba2019c58b8a0f02c2356c03c4d2980ee090c350869f16521c443a28d290aba1cbc3708b2d1aa2366e28e85b48ba317445904d979542365c5958d998a5e0fac1864d978a6e175c2fc85f30c3609541748284995f01dc6578d828ba3068c55e8161141e2c6c021857f00ee1a7c3a286e10ba2360e14a8d58881f32f42e9860b1aea1b8a205c40b0902103a3a0c3e70056112c39e87410f021d143908779061a143430547a980ae360a32ccaa116362cac145826f0f510eae1d58a0f04662c9232bcaa102f22b220b6c16d1591077e32c865703bd365655081771591364e5918d91830a2b226b3cd59197a0a446b38b2c9b1f12fc0e34d8d8a2a16d26c5c77f0d61362614a82089b0f0ee41904d7b807235ea6a6c3fd07fe353458f4d8587fe17e26c1c5571a7232f26c0c4110c3135fe2b0837119f935f614e8d071ab234e669c872c9af70ee418e461d830e157c15f82610c3a2c7c6b6c5391ad9359e214815a8d13157c1b886888afb154c19343ab964a0eac2be4d65813608e2694c049052e082436c877f0d2e01e403a81871a5135362978b2a9a5f0ea424d4c9d8096155a1d5c50b193a35345918d2f165a087c58b804907561a7c3a286e11ace0822697c50b193a3534591821f162e01241d586990d3e1e043a287210dc2082414882311aca2c6c2188cb1157932762858b21193a157c697857f194d32765908c9d1a5e2cb4025857f00ea1a7c3a286e1043e2c5c6ac8d67852e359a64ecb211ace3274591804b0a16061c6604c9d809614842bf80750d421a7c38887450e5e1b8410f8b171aa2175c595852f193a2c7a6bccd2d00f135de20883369aeb1c443bd47538f021d4c28847738efe1dca6b9c40304fa17e26b8caa11adf05d45644d6180e6356e35087110e5e32ea2becb250afa356c6b04d4f9a9e2cba6adcd5b1acf08c458d4d5b9ab62cb46a68b23030e01e434f87450dc2087c58b8d63809232f62ac8cbc80f7160c2d1407980f2000403d4d5b9a9a2c8c2b0821f162e01241d586990d3e1e043a287210e06359c58d8d5b1ac5359e6b381870ac214d415f82610c3a2c7c6b6c3670af535ae010830c9ac32c946ae8d61162d35a62c185b498cf062c6334d619642012c6b0857f1a6a2c8a6b0c55b194d357610f8b249a5315fc5914ccd9a52167a306c5d70c7617ca2becb25164e15f46a68b23043e2c5c024860d16360eac34c87810e4235746248367163e0084186830b1a4e0f9c6ad83e1073e2cac5508b2d14e209f414e8035157a062c66643ab8ac224ac494807900ea05c40be80190042342455e8aa1163e0d9c29c831f063a0cd41eb8401075610bc24d4d5d80921a6434f87810e8a1c8437082090ab22cb46248367163e356e010830d1a4e0f9c30e8b2b04fa2a82306cd5b1a9a2c8c024818700f21a643c087210d3e1d1437087030c1a2af46ae8297165a10c46b24d5d830e012410482bf108615641308367165a187458f460d9a9a2c8c024818700f21a643c087210d3e1d1434b877f0d621c0c35087110e860a543064d5b9a9a2c8c024818700f21a643c087210d3e1d1437087030ac20a446ae8209057e2af42ac8261165a358430e8d5a9acf0a4414a8d6508622af26b2c561066a186c1b385d7163e357c5954d63963e0d9c1994cab99561c826b0c335028a1ed26aec2911a9a2c8c0c3804700f21a64350869f0d2e1e0438887450efe1c843a187030d62183615f82611ab91826306850f0c11357e0108d269abb011c5918187056a01bc6ae8b1f0c3a2cb420c844d026607b45644d5d82460d9c0d187b48c3b00841868d2707c22cac29b861c9ab70d9c58f4d4d8ac20dc4199457d964e2c94590857d1a99355e01e8d569ab3156c104460187c20ff41868b1e8afb15f42e8c21f162d15f6025857f00ea17442be457f8032008400e8d588afb2cb42ad86990d421a7c3c087110e8a1d4c39786e10652082430085110afa15fc5948d538aba16d22e8c55b0096354c55e8d5b0d3e17443a282910dc208226adc07900ea058c00c80211ab32a8458f83fd0a72355e1bd831e996305bc14a8cb100f1354e02584291aa6064c152815b01c22a8400e85d100e9354e2ad804b1636354c14882090db21dfc34b80791aab06045644d53963610a46a9816102f6056c0708aa09aa7012c03c85d18abe17426a8c55b04120ca414884110c3535361188d4c8ba3156c34c86a10f021c443a9872f065210442e84d2f9642) (ReplayFast.packedGroup 6 0x34ba627cb1b0aae04bc2b98c4f00d608d2627c2a3025e0a845918b1b0aae283c55e8d3d165a15ac61b8187189e31ac2a5855116522c5c10886130b6d31ae0978cdd1aaa2c7a627ca0f05422c8c0c38d02986f2c6c2ab82a11646283c09782a308222a846d386a10d3e1c443a286e1186e10c40348b2d197a31c458b8291186930de151841105422c8c5078b1b025e2a846d3869f0e8a1b842ab8abd1a7a36d430e8b2d162e0a44035879a8aaf0a845918a0f030e04bc15184110ae62c841c6854f00960ca466e872d0e4e2c7c3a2877f0eba1a5c2ba8d3700ee14845938d7b1a110a8e1508b23141e04bc61b82a3189e2cb42a685570316038469a80690436319c58b82910092082437187110ebe31aa69ac12f189e2cb41508b230ae62c841c6841510bd155e61b8a0f04362c5c02482a3141e0a845918c4f165a2a842ab8b2100d205f4097854d1b4e33743508b1f0e221d7c2ba8d370a4214945938b2b066e0cc428d85190ace2ca42df8b2f0c76167c18785f299a704bc1dc8cd30b4618ec2c18d0f965e16fc59445578096155c6528da6989f0a8c61b82a11646283c1528c4f1542319c021806900ce2c8469a8b16989f30dc15182a505422c8c507812f1a1e2c842b58c4f04362cac58b85250aa23346024857519a2369a687c04b1b62369a151cabd141e0a845918171186e011c6878b17054601e268dcc1b05f10a8e09785510d421a7c38887450ebe1b842ba8d0d0a4a2cb41518b2a9a1f086c61b42a3825e0a8c58b85510d421a7c38887450e5e1b8467d8291189e15ac6d28b20854715b41518c4e986f0a845918a0f025e2c6c0c38d0f1a362c5c2a88049186e35bc596856b1a9135be507804905422c8c0c38cbd1adb36ac36c4d49825e2c8c66e8b1f1aaa340e3ae87450d3e01e266ec0211a06325261bca0f1a362c5c024812f0aa2343c1508b231636061c5508da70d421a7c38887450ebe1b8464a8cbd163e2cb42b58cdc8bb301a461b40e78bb2126c07383de9a7b106469e4d1b9a1e01ac61b4cdd8d3e1d1438186a10e221d7c09785751a6e14842928b271656175c68d8583165216fc597863b0c3635242fa4401880233726aac03d025e15d469b85210a4a2c9c59585d70806346c190859b0be5343e1508b23141e2c6c0c38b21009636c403c42a1941e04bc6c382a1082210942138b2d157a34f458d8d4d18e21c4435086b71a1d353614e8d0a9a1f343c6884d3d853205bc63887111ad931c62a68c708543283c6aa82a10092342e10d8b16854335546c38a0f025e36dc55e8d3d1ae22cb42a68d6f00d2064c0978c6705220a8458b82090dc61c443af85751a1635342334d719a7a361c6db8abd00d2355450782a51ae236ca69ecd871b6e2af40348d55032604bc350869f1afe1c443a28b170ebe1b842a882090522056c00785751a1614842928527165634f458f4db7941e36dc6c3812f0d421a7c38887450ebe1b846bf8b170aa2343467d8b2d052215ac6278b2b1b3b14942ba4d7f8436355658d8d551b0e283c09786a11b3a1c440218049008e1d7c58b8abd0ade0cd46d48d7e9b3b361c09786a10d3e1c443a2875f0dc236740348dbb165a153465e8d0b162e36f62b783349b7704bc2b58d5b1a1615446d48b169b3b1a7c3a286e10d421c443af8d87025e2af46da8b1700d615bc6ce83351aff35fc5964db58aa236226cecd9d1b0d36ae3bf869700f1361e5908db5141e012c6dd872d0e8a1d746c38daa9b77283c025812f1b73153c1934d87825e365c6708b2b0a4e2c7c1fd80391b0d36d66da8b209ae3319c6b84db79a1e36ca6daca0f009636c26aaca0f1aaa36ce03c8a0e9b6304bc6d7c54f1a6536b638886a100f136ae68480749b53019c153879a9b0f04bc2a78ce11a6e14846c38b269a930a446a44c718ebe1dec6384d6d8d421adc688461d808e369c30e8d6c98d732542ba8b1f0a4a2cac13e8c6a9b4f00740be80769b3b15ac6ce4da5882e0ca26d1c0690669368603483309b3f04bc0358d3f162e35045954d9d80d60cda04cc0990935365e2928ce09ae7175c2a18d729adf2a8400e8d6f00ed35fe2a68d0a99a333443504d6d81ba059c0984d6786720cca6aec0691afd356e03484310669355e208832e9967349458b4b2580a633e22bfc5611aa104be2bf8b250ac204bc19c8cb31aa3017c1994d2988060c7a659cd5d162e283c024857f164a34a40348abd1aa214e458f80211aae2cb42ac8cb31591355e0978b250a722c7c1ab8b230afe158419c8cea9aa315fc59285610ee204ba207c0490ab2103a694c57f025e0ce46248b249a4b01ac1994cc384862ca2649c17b04de218614b8c93197915fe430857e995f0334543486184622c923c9c015018d15fe590812f164a15fc591834b0f2515fe592857f0f2708cc507457f964204bc5928341163e15fc340c5390d0115fe5908d5d162e2c9458d857f00ae2a840bd87930abe2cb43828cbc8f272c84592812f06822c7c29c8771867215ea382c6d90efe1a5c03846b18dc617ac38887708d5f015c6b3468187fa355a318c7930e0a0b2a30ec6b30ec61a721d5c29907f60eac59586af0ba61c443bd860a87570f841fe83fb15422cac06e8d24825f2c941d5812f046201a402f806b141e010c58b8b1b157a05bc14a8cb10a1615642aa8b2d165218c4591863f163e))) (q (ReplayFast.packedGroup 6 0x1d0c3af8c950aea2c7c290836919420f8422582b1882210641588b2c925315bc6a882a08e4f35dc22546578056313a235c2a1045e11aa30ec05f0ba3159c199446b825e0a840b68191165a15341b9846b00be2c6c3818c3f162d06461b98425056105b60c885d11646195c150816d157a04bc0c88161125200bc070861d0a421494291852716562c9c58f8403023a0c8462e83b9181518760b68abd01c20a8402d812f1642174459183490c3a06440b086af8a9e1abc6348ce082db1744591816d0321183629f8d7a8ba318140c88b21025e2c6c2e88339067e2c7c6ca82a100662c6c0b083fd063e0c6c29f8c370c19174630e8b1b03222c842e88d948c1b345455e446b854204bc29285271656344c58f41df8e221b8a0c8c191025e2c842a782a108d62c8c1a481df032a062458d8abd082e0ca439687450dc21a7c6da8b16870b074465741df825e2c842358b23069206442b9861d0f6a0e14302812f06922c6c3d48b2d0c1a1d5c3bf86d91b6a077c55e460d825e0d242a78ce11b2e34dc6aa852116562c9c2b284030c1a343a357c6d90e4e082419482910822056a30ec61d054111ae30282a1032200bc0cb8b210d5e0ce4097833f163e0ff4651853f08d61a7c58b846709aa104463b84b5186e2af4495892916360a546da87b10dbe0abc3b18ac908421acc6a5849b02620e4c06d8016986f00bc02d8b2f81c2323c00b80b509860e4c1e046af8d3e2c5c2e88605163517462e882a1032e04bc2a785750eae1dfc36c8db5157a016c07086ae8ba30a8409785210a4e17420c8c60503211ade2a787048c0b08bc150419196420644302808b054118165918b1b154204bc2a7869f162e181455e841719f11816591812f0a9e2a841a48b1b0d3e2c5c32c8b1f0f522cb44948ac903be1dfc3ab85751b2e34dc2908b2b164e334c53881b70c0a363c3cf4605854200cc302831e83bf0a84097854f0db21c9c1048329052210440ac8caf125202ec1218b2903be34c232cc02b192a30a46274605811e0a822d4c4cb18e9064658d8aa1025e2c842a782a10b520cfc58f8d1316560a2c137865903222af406e86b7165a18146a08b168c0b0a840c88abd159224a402e856d019a2a1c30281d1100d1ade2e98299083604c43058d750d6d19665508b1b054204bc590833f163e344c595826f05161eaa2d4c12f1642153c15085a9157a064432c8b1f141f149c67087058eae1dfc39383268e0732f435acca90ae91aae06682a08d3f087415046598542344c1be86588b532a8458d8b21054216a430ec21d162d181666b81d88b5304bc1508db51a821b8c59587111a261d7c58f852719c1155e26185a885471c9c3bf869700e50a86507812f05420ce41a6836116422c8c15180430092011c58b8abd0ade33f2151ca0f025e0a841ac8b1f06c22c8c1a68b2106720a8c2ab83fd007a0c7c289854316560cbc2088425084e2cb455e854d1a9a174c30587770ec61b7c67d8d0a8aaf283c09782a106c22c8c1a68b2106720eac5078aa1003a0a8c09782a106c22c8c1a68b2106722af406e81630aae10442128b2d1a9a04c435987630dbe33ec68f8b168aaf04bc50782a106c22c8c1a68b2106720fa4596855700d62c5c3828d0c8aaf04bc50782a1069a2c84286c33906610fa62b58cea8547283c09782a106b22c7c1b08b23069a2c8419c82a307fa00f418f851307d22af4217c4271b450fa6507812f05420d6458f836116460a8c1fe8339007a0c7c2a18b2b0a260d345908b1b07d210442128b2d0532103c65943e9941e2c6c0b7812f05420d6458f836116460a8c1fe8339007a0c7c289834d16420cd4032806b150e2c5c2a88db50db21dfc564869703a201c40028cf685470a8419c8a0f025e0d34590836116460a8c1d5c4271b410a8e58d8a0f154205ec00e82a1025e0d6458f834d16420d845918abd01ba0a8c2088425165a153414c83ab02621adc35a87110e8a1dec381860b0ba62cac2a18d2285470a8419c812f141e0d345908b1b154205ec1ac8b1f06c22c8c55e8d9f0ae60cd42b782348543283c3558b17009204bc3558b170aa230dc15182a11646283c1f48aa10a1a2af4215842f0aae2c7c635875d0e8a1a7c6bc4557825e34b466e450d87d22a8450782a11646155c3558b17025e15440b88cdd163e14342ba8d370a4214945938b2b19a6342403b869f0e8a1b846868d731659143650782a1164605c468143e9941e0a8459182a3186e1aac58b812f0aa210440be8da70d421c443a1875f0ef611342ba84e10a1a0fa455e8431165a181432386670cf62cba1f4ca0f05422c8c15186ab162e04bc0be8da70d421c44208874307d22cac34f87450dc211346868b2d0c3a353a355c21b0aad18760b885d7025e00746d3861d01ba1a64148878119921c843558b29189e2c7c63885bd164d31c62a1860d0c760f8466d826101f1313e2938d18986f0a8c20882a11646283c097857316420e342a7804b06521cb439387450efe1d7434b8d971b4e2cac5508ce1192a148458f803d1a51155e151841105422c8c507812f1636061c2ab8c37008601240238b17157a15bc2188b2d04220a446d68c70986f2c6c2ab82a11646283c0c3812f054630dc627842b086210bc596854d19ba2c7c6818c6b807a04bc49589290aea34dc2908525164e2cac201832118ba) (q (ReplayFast.packedGroup 6 0xbc6498bc3032e29c45d1805f06e6035c0688233043a08bc1138bb114fe2f3c5a68b67166e013c294802502d60d445c58ac907fa2f6418d826d165e07f45fe8ac482d729c45d1805f19262f0c1b9822f16ce08cc5e78b0d01ae2ec42e08bd5066a109c562816b0f5929c65388c9c99471a045c54a71819a2a5c06b8bb100a2324c5e18197046608bc113807f179e2d9c59b83450a5229c456280e10d5d328601681fc993b08745a64c99843e2f3a649c0cd152e035c0688bb114fe08cc10e822f044e2f3c5a68b67166e0d6c02785510a52009463a86050eb20adc648cc5103f9323606b8bb08f5b048c10e822f0116023c5a682af16ce0a543d64c89964a2b125fecbfd1b691ab635686d2990b04241738c7b89862f9a63ac227166e14a42ba46f98d321a5c62885b903fa0824133829f8d0e1be414f43c38092369a1dfc3bf09060f0a371c0e10dc504b606e8165025931c602a8da498d70b942c3809698d303846364c6784aa0a12630c0e9002d31762018320989f180c4274097812e08e239ac39919310f3635987350799313664d86b2988f0bc4172459f8a7e167a61bc6bb17c930d616881ca985b014c6da4c138ace0cda507c54f141d302e1798bff89be2fda5f1c5270ae92cb614886049657149c3024929804e24a2594c3fd063d2c9e0198b238a720c72590c1d10f4529c614a8a70963f095c07443258abe0c92342c0c10d4e1a12203c40709220ef258dc48b0a012c5e26c81da9593100c5ff41e189be078255ec393002d2a861c980a0950f0e6c18543358ace0cd2538c6b3125734e4391492987363262430c53f06391e1e16682aa8f0302ac00b477f89b22fda3bec4b905ce072a3bcc4b9038d002635680088eef158419a4775817a1a0a3b5c4a518f51d8e1a68d048ec307b467447038aa21c0a3afc04910c11d561a48d96881f0a5c207474d8092324a3a5c0571af91d1602b8d8282bb06040ae47338c423212398c627192106ee0d481ba83a706ac0e941d78356075a31cc6210c7106f60d481bc837f06a40df41b9835206e20eac1ab03a9192631186488c97188c325472d8c42304a31ac6210c6918de31086368c9b188c326465786aa195a388c74d0e951c363a687328d431c44350468b8e8a1a2a385c7450e5916063b585808e131dac39840df8efa037a343c7870d0d1c1e3b187768d971dd436542538f02094a351c7810d4516063b085808a231d5428842cb8e1a0b2a37ac70905951aa638582ca8d0f1c1c16542538dea094a06fc6a901bd002634380088d0b1a14004468b8d1600223adc63b0a7a34aa3a1c51d0b411d060d68d8e8e7f159c197457d80a215f239ec4b919891c9e2278cf28e47015c6ac472186963272359c05719751aae26b8ce68c87189c321469f80d2313233fc069188d03a60d880e88bc318ac2f0465b8c52196a32ec6290cb9197e314865e8cb307b45f141c5835a07120e3c1ad038d07360d681cc8c83189c320463d8c4e18f20edc1af03b507860d781e083b306bc0ec46458c4e19122fec56b1ab510661788c88870b18a464642a180d630d20b6c3b3063900161508005164205b40288cae84430f5c219412f826a005a002c005054204bc1108b1b12520dcc6c942b184c217f2097c12f054210641b48b1f06e62c8c19c8b170aa200140b08659192a2a843ac87810e420ac458d8385004e034453842b185420dcc5918d91000b0ac4150800500b630fc15884198542001402d8b170d3e0cca1f3c3550cb10ac6150800506e62c8c20c8b1704422c6c1f3818901c200bc2b782b1025e0da458f85270672016c61c8337165a10442a685750cfe1d6c15f876304c21cfc630811e87cf0a841b98b2308322c5c2b7812f06d22c7c19c800500b62a841f386570e421e0439e8726883304bc2a882b105420da458f852706e62c8c19c8005083230e459686ab005e0384359804f150e1c8c2088c2d07c20f9408f8b2b04c209f458d867f057d1c8e00280e1054200bc02d86e399aa1b6606180168d670a840028c39165a106409785510a4e1c0c58d80cd01a22a1c53880270d6610441c287230e8a1de430482430c8e16dc5944385800a0384150802f025e149c1c246b38542001402d83370ace330a355c2a1000a016c158837316460da458f833918722cb4097855115421d0420883370d3f159c59482430d562a1a302c5510d6a0822158c2a1000a016c14882b1186a2c5a235c27705c911260708d3a85630ce4150837316460da458f812f000a30e45968419052e2c6c2a882910a4e016c2248aa1005e038463384110aea1d6c3b1873f08960f841f282b088930ce4150837316460da458f812f0aa2196220cc12f0aa2001415081890cb22a82002c2a1043a18140024385861a349c1f082b19a762caa06dc355189d02be2088330800b0a8455e8b1700a605b402f812f0aa22c6c20c8295067233ec36d86e30db21b7c3c087110efe1d8c35187430dfa1acc1c28b2302e60d5415f8b1f04c200cc1588cf9026604c455080db000a001c56481ed03ca11241f0831b02420e5c0548017015e29c2158c2b105410e1655e8b1716360a540978cfb0dbe1d8c359805302da0a840c882af1a2e11ac0cb8ac9154203741c2812c88d72c5c58d82950f6110662358b23157a05b4150812f163605cc34f8b170aa20a5467d86e30e22) (ReplayFast.packedGroup 6 0x16e42a8820905220ad44de89c1044a2cdc29481fd0df20984091819f059119fe1188bcf19322d342a8816b14ba007454b80450cfe01d4680875d0aea14a41128b36965f151c657467f82d6297400e804507ee0ce41af834d17622e8c2b3867f065e2b1420880dd02c601c434b8d8b165d2a761a3834117622a745c54d4b8d662e8a367c6cf03f91dc629b8770997705ac52e802107c20ffc65d830c8bb7176c12f4d498af605ac52e804506720d9c1938ba29a8700e418d4b2986ca2ca269ec01d02f61d8a692c547007e0c82654c58b0471326664c83f70ad22a5c0b58a5d195234f419c834d1a4a2e8a69ec16b14ba01141098b371a5f007c03a4cc9804201da654cca904262cda654c3f70ad214a42a98ba300d6359c1fb816b14ba15a4294801f0d3231440fe826104362d9c6448bd9192e2ab42a98ba300d61a745eacc450bb30fdc0b58a5d066e16d4208851d0a2a36145e1818708960f842fc45539a021d740b58a5d069a3382211c51d0a2a17e21fbcca908462b141fb8bd50aa62f3c0b58a5d0eba3404664816b14ba176453f83f71a5d32a65ea83f70aa62f3c6548b370a52152c2ba4d3b9a4634ae00d804500e932a62a98bcf1a562e2c29383f719522f542a58d229a73038413d811e9a572f542a98bcf0b822ec46958bc3195234043ae83f70a96151c01f8375063e0fec6ce8bd89a57108c562816b14ba2f541098b4d00920fdc1218a9700c232a434b8553179e326c2a585c117620c9c5d18cdd1a7132a62118ac507ee2f542a98bcf02d629746548cc98092012c5a68079174633246954ce7884e0d946de4cc98ade05ac52e867f19cd32a61fb816b14ba176453f8c3f803601d2211c3f702d629742ec8a7f0036011c6548bd50aa62f3c69586971936108c59b816b14ba0fdc5ea8553179e152c61f8bc318e205c45d18cc91a7334ec5c583631a7134ee680875d17aa154c5e7854b192934e634e8c450a8e00fc18f83e107ee02bc2254caf807e0c7a61fc69719360fdc5ea80cf152e15f41218ba3169a33241b58c3e88470fdc5ea8553179e17045d88423174634e434b8c9b0afa32ba69cc3f702d629742ec8a7f008e006c654cca900ed34d60238d2f803633ee3ae8cb99a0201d2211c553179e14a40b58a5d008e0fdc2ec8a7f00362f542a58423178605c469c442386d633245ea83330ade033c21143f78aa62f3c65c8ac519f62cdc29483f699f705ac52e83390aa62f3c1af8bb1069a2e8c1b08bc306b22e2c4e189bf18aa0e9c1d7841f19920cc265cc553179e05ac52e835f17620d345d183610d3e2f0a1fbc5d914fe05ac52e801b008e0fdc286cca900e10fde0b58a5d0aa62f3c1ac8b8b06c22f0c1a68ba306be2ec419c85d914fe006c4e189bf0d3231440fe8cc90a1a0fdc20f83a70666144c28c8cb887ef0ebc1fb831918ee150c556827117b133265ea806b00ca108a286c16b14ba154c5e7834d0a1a2e8a211ccfb1699107e211841f093517662a98bcf02d629742ec833906be0d341b0835917622e8c5e18b8b00720ecc6858c55063614842898543166e0f841fe867f17b2007c5568ac504e2058c06e86ad8d5a07f22ecc16b14ba17640228cc88bb317642a98bcf1a6a2cdc2948d2f17aa152c0b58a5d1a73348c03b45d98aa62f3c69a8b370a522f542a585d91a72348e6808d428bb3348c5d1816b14ba011c0248ac5169a2c340c18bc3084e176269ccd2f02d601d452e4d3581922a5c5ea821304862d32698c18700f134be6918ba302d629740108b8b003e2cdc2a38d0b1a5e2ec2685c3631a1534be2a98bcf0b822f52696c2830405348e5ea8553179e152c0b58a5d00960c9c653870b00321d746918d2b8b822ec2694c16300ed348e2a98bcf02d6297400f8021003a2cdc5c58aad0a8e0ecc685832106ea100c5e1875517b1345e1128cdb16cd345629c83771a15343e01e8ac89a1700e40b64d0998be2e2a651c16b14ba0d741a98ca3178533f60358c5e991309b4684455397aa08c410f8b67169a15542a98c8919f7090c54b4cf380d23122644c33902d629746798ba300ca1ddc659841117620d4c1ae8b8b17861a046ae8c89155933ce0b58a5d068e33f22a9cbd5043e2d342a98bb1048632ba669c533061532ce2b08cb28aa72f5410f8b4d0aaa08a459b816b14ba334c53f8553048633ec6794d098a6207f2682ccdd00ed154e19c816b14ba334c53f801b19d62f5403a86990e762a1c2a98b8a950f14cc543455386ce2e8c2a98cfa99fb033c5d84cfb8036329a67cc255055933de39286a100e933ce5d18a970ac20a3a37fc6ff057d33ae0b58a5d0092087c5a64ce986da2e8a356c6ad01f1339e5e18cdd83062c32669cbd5043e334c5a64cdb82d6297466ac1811619334e1218cc981922a5a661c553194d32ee1ab8bc299670db41474caf819e2a5a151c5530096006c1518326995305a45864c9d80a63622648cc910eb1324e23f8436991b04e40744c7589ca2c3262bc4890a012ff601685331a3209ac346c7250d1a07f2597ccff161929c61d98bb08f5b105c1a183288d4b15742bd416b993a1a940b58aad046608bc1138bcf16ce2cdc2a88c9718ae31d2368c551192e14a462d46a5991a05ac55680cd152e08cc1178227179e2d9c59b8c9700521b4435280d1161a29fc0db8093078e02a20b5c0cd152e)))) (q (q (ReplayFast.packedGroup 6 0x2a5c02280031716008403a8d010eba03ec06f8be3179d037e11880de82ab09840fe40fb81be32645a6855104622f3a06fc3eb02d6297454b804500062e2c01080750d2e16e434c873b01f603ac64c8b4d137a2704273815505220abc155825b04121c8c091824b04aa142c2a88ba3061a2f3c03483e11aba2f0c2d983e314fe024c06f415589ce0dc40da815517ee055407d80e107d605ac52e8a97008a000c5c5802100ea1a5c64d8c99169a13740ad80691a9506d607d837101c2048c5b383eb02d6297454b804500062e2c01080750d321cec64c8b4d02c206345868bc31a4e2f6433f850d197606d437a829303ee32641038b4c83ef0fdc64c8b4d00062e2c1f5816b14ba2a5c022802100ea34043ae872b179e157434c873b1a4e2f6433f830d07c61a6c3658697193603ec07589bd138207dc272843d17620ca46748c0083ef07dc05e80de8e57154464a46f581f60fac0b58a5d152e01140018b8b004201d434c873b031a2f0c6938bd90cfe32ec28680e10d2e16e464c8b4d0e462cac5d18bcf00d216cc62580d88b6700d43c0812086e32d9c1f5816b14ba2a5c02280031716008403a86971b1616e464c8b4d158a1d1414a8cb11b6a2e8c2a48bcf06e22d9c64c8b4d158a0a540b58a5d02de139c54b8b0d03b22c82273cb6702d6297454b8c99169a0fdc2d98b0d03021bd42738ac5052a07443d182f30b6d139e1f5816b14ba2a5c02280031716008403a8697193632645a68d4b0b6605ac52e8b67161a060437a80fb01c20fac54b804500062e2c01080750d3a3114034815b0822109c5e184e708991bd61fb82f10b6d16ce5b383eb02d6297454b804500062e2c01080750d2e362c2dc8c99169a16cc5628745052a32c46da8ba30a922f3c1b8cb0d02c207440d1813306e2355a2d9c16116ce0fac0b58a5d152e01140018b8b004201d434d86cb0d2e16e434c873b01f632645a683f701c206345868bc31a4e2f6433f850d1976139c0da81f705ee073c5ed86f50caa0a441048b2b0a922f3c2d985370d0714742fc41b581f606d434181208deb0fdc17b877517b5139e1fb84e109ce2f6c32a867a82ab03ec07083eb02d6297454b804500062e2c01080750d2e326c64c8b4d02aa056403484111746156c194450d8cfe0fac0b58a5d152e01140018b8b004201d434c8c5101f60984286468382d629740018b8b00420fac54b804500ea1a6439d830b01f600d40538a7e8cff000c5c585330a4e2cdc1148bce81bf1bd406f86828a1b07f41418b3687d70fdc0b58a5d00062e2c1ac8bcf0aba0d045d18339065e10441ab8bc31aba2b1464c8b4d152e01141f586971b162c340b481d102660a541f9c23116cd0fae0018b8b02d629741a08ba306ae2f0c1ac8bcf1aba2b140108a97008a1432001c0fb19322d340b58a5d152e01144de89c107d629fc1f98bc30d020ff45e78003166e007c225807506720d7c5388c76889714a400f8551008a1a6434b8c510b7207f4104824d079b18c43728240800732645a680fb007a0fcc5e18681179e15441fe83eb14fe05ac52e8a97008a151c6928b29063e0e5c1d98ba306722ec4359872b0e5e329c1e686a70d42000c060807903d62c321f9c3eb14fe03ec2258bcf1a2a2ec465183f2889705ac52e836107e70fcc0b58a5d19ba01e21f9c16b14ba34043ae844b179e0d841f9444b8d3a311434b8c9b07d629fc07d803d19322d341fb816b14ba157429c8d151762328c3598ba306ce0c7c1f08c49065e01a42088ac502e2112a1f5c0fb007a32645a68a9702d629741f58bcf0aa219fc5648bd90a4a2ff45e183611a752ff607d803d0cfe0fdc1fe86f9863e1aa62898d8c8cff05ac52e83eb179e2a5c19c8d2b1a021d741f944138a36366a1f9cc99169a154407d803d0aea14842948525166e34b45ec43eb81f61a045e1816b14ba0fac5d1834b19322d342ad8a970126006c0758045137a270469586990d2e1a0c2dc8c9b0e4631c4194824f0826037c37a43eb8a7203ec34083f70aba00f41b3831f07e60fac2458c49065e01a421b43eb81f614e401e8367063e0fdc2ae89c3137e100419784db0b6d03ee64c8b4d02d6297454b8045155a007433f8b6702f601c434c812d0e762b1407d850b0ab615445d18bcf00d235745e18d09003a0d5c68c40fb952e05ac52e804519322d34556801d0cfe2d9c0bd8071025a2b1434b8c9b0d3231643548bcf0df22e2c07d8bb106a61acc5d18d5d07d51dc61148b3681f70fdc2ae816b14ba05ec00e80d5161a29fc0db80fb17b214dc3b8857b07020fae1148bc317fa2cda07dc3eb04de03ea37ccaad02d6297400e8a970cfe2d9c022817b00e21aa45e7853907ee157434b8c9b1a911aa60b58a5d152e2ab433f8b6719322d34022801d02f601c434b85b904121a646288c97052626f44e086f901461aa4374823c8df32a5c556867f16ce32645a6816b14ba011400e817b00e21a5c2dc82090d32314464b8b37195e2e2c06c8547007e05ac52e801d008a05ec038869918b21a8c06a8b0d14fe06dc04980a9072e0c8415b86f8995f05ac52e867f16ce2ab400e8a97008a05ec0388d010eba32ba3bac65505e904b634b8d8b0d320a5406e8775025932be1ac8be28df30f8407d467f82d62974556801d04622f3c64c8b4d0cfe2f0c1b083c30d32314454b80450d2e) (q (ReplayFast.packedGroup 6 0x352638a82f881f31ba438b4009801203e220bc171082e0dc2019c53f00660de46a44d538b06354a6b7c1b1036600cc00b48c38062005a460c1b10366230463188c2861332ac1844d5b86ea356a461c01b0042230a377c5350dde168a460c01f0036230265dc03b1975356629f8d589acf0dd41d88d5b87f60c626acc3b100f5355602583289aa306c40d6803b0239353e14181209a9b14fc6a44d4b8a9a15d26a4c3b1063934ee0258d33830e01da696c1b11a4306cc00b45a78a32169a20ac41506e1345e1b585d09a13011c0b1807099ef33dc1854731897a0ba43984d05814e06f260ecc1d0c6d33ae3168589093533a625f809d012a126c16a81ca99bb12940784cdb984e00d43214cd58292053c00b4cbb8506308a2f7c5ed0bde147a0a8c2ef09ba05440ee4cb98a36144c2fc4caf871e0e1c2b08336995b0bbc09e81d8994b137409f81da9947137409f81dc99330bbc0a681d88d871b0c2754c7596f229141a08b9298b30bac3204b2b898a2caa321c4c50c85311629e85a10a3a17ea611c54504052fe62628bf8981f042c3a046e585ce1b92399c4a10ee21cca5fec4b918192fe6084864297b702d46134bd9896e135c33a85048c870bac5f343b585d6309c1da864297ab02d40e34bcf89aa115c2804bc38b2e029c1204bb18bfa36f41554a9d953a1e225d1c5af1717134c3264b6789ae140a5a6c08b01b11b9608481c48d0714f434185a28bbb17741ef45df8bbe11622d9c6310dca08fa23cc4b30b650e8e1d1847909d12cde2a285410c8912b62cc84ad0c712cae1758c2e964312b43994b0d85d60722564c0eb07d92b160458abf858e0692556c53d00f52a7639b83ee952f179c31a4a7f87a212d42804a718b5e193252ec3bd13ef14fc18f49f585f6270e60786369383135c33a850284e709cc31a49bd97d619321ecc3d901d11e8e26a84570a051e4e58d83c08eeb044414447098b5e1c223b8c78d0e2213a2384cc230c991bde26c8c028deb339411f46f18de2091a078c0f103751bbe28c857a84e71bdc13946cb822e2f9a1d0c0a707410fc61f8849a8d37180c32545d9849a18c22d9c4d50bb10e8618384a70b660e82253c4a7014e03dc0df465388ba12cc28145d9889e140a2d9c7090d7d139e2b58d50889b0e5424d43f78812101401e886087eb0ffc2fb43f38972072a1f1c3e307e6015c02a89f487e70f8c50b805313ed0f8e023804900962afa1b8c0490696156c03b8ca50651070e644826d0dfd06d624083f501cd05ae01a8121035a070c24d400382d617642d983f7000606d405d85ab137a27041f1869918a207f41188b6704c60dc20b5c16b155a176427385330a622e2c6878bd887c7194c2d981b5046211345b3416b836a0fcc32985d90b660fdc27383e3036a05ac52e826b02f601dc34c8c5103fa1484352465387ee000c27381f7174606d42ae816b153a29722ecc771036914360308bf889cf06d4273837b17860ce41f1850d0d3616ce0da816b14ba007c3b8450d8d2e326c0da84e706ce2e8c19c821f0d662d32273c1b50af20ce41fb855d02d629745c58021046208a45b38b370a6616d428e844d0d321cec628830d191207f41f08d2117b111361f1816b14ba336c03b43e399d606d60b58a5d09ce2cdc0da80490de906d62738b3707c62e8c5e783f70ace000c0328d6702d629740da8aad003a1434680875d0d3a311434b85b9066e10440fb822504262d9c5a685b30aa236d42ba8ac50a4e109c5c58bc306c6113463a8bb08a1b05ac2868a5c836b0f8c5d183f70ace000c0328d6709ce2cdc0b58a5d0d9629fc00d81b51a02143603b85b30ddd06d65e781b51716149c1f18ba307ee159c00180651ace139c59b875d0aea154437a41b582d629741f18ba30d9629fc00d81b509ce2cdc01d8bcf07ee159c00180651ace07dc4e189bf06c62ec403a86970b72171c5ed8225042616d43298b67169a16246da8401158a349464784c307811166071825e836b2f3c1f18ba307ee159c00180651ace0cdc0fb816b14ba058422c8bc3036a2e2c010852700ee1a6434e8d010e7631143ae8d2717b2139c59b8283179e0fdc2b3800300ca359c2ba8551169a08542ec8b66836b05ac52e83f7000601942b38d6702c201e434e8c4503ee0d8c5d8833708b22f0c20881b487c7000c0b58a5d0a1a006c1f146f584262d32377c22516cd14365e7854f02d629741a684e7166e34cc286455380c21e4c0af450d82d6297468b807687d714a400f86990d2e31442dc83eb03f9139e0b58a5d179e14345d1834d0096007c2a98b4d195a139a2a9c16b14ba0d3410d8b670aa6335403c45538a52154a365c0c900051a6e0b58d0514b914361fb8567000601946b3816b14ba007c28686d51a0201e42d98b6704362d3433fc04900e916ce001806507ee159c19b816b14ba061c0b78bc3084e2b12286c3f700062f3c2b380651ace14a40b58a5d003e07f413084e7169a086c5b38c8904d62f64556850d0d3a16d428e85151b0a34c45e1450d84362d9c00183f700ca159c6b38bd489cf2f3c0b58a5d003e14a40fe83f7000602ec2d589bd138201241f58cb90dc10fae2a88049041209341b843e3819229fa1b8c6870dde0922103c4d70cb907de03285d081b700746d38cab01b506d663a844c81f71d7406fc5510ae9000e1f5816b14ba) (ReplayFast.packedGroup 6 0x25b402c8339005e262c0408031007622cc475801912f60dac1b68999134605f432b80859b5a1c9200cc081006222cc02e896d00b200bc4c5804b010a26641c089a30a9e006434b8c9b0455006602c8081006222cc025801901230ce403a408581020164018832300ba10ec114838a810335bc02e8059005e262c0d88487092a06cc04088b307060244202811b1aa2021400b411b805e262c02c808111660e0c4cc805d12da0dbc4bd854f0a4e0ce40d881b311d600ac68c871f193631c4481805b002d024602c802f13160204459836f12f6153c1c1899900ba25b404883e711d502460d881ad0506024408d408180ba25b42938059067200bc4c581b1035a06cc010808112f60dac00b8999008601a406d890311d605c403b86990e760c346af83e11a9e26e2040c54f010102a606788d8810301744b6805906720084653405d805e262c02e80d5118d0176017898b00b20de4459837513320204475817d00ba24b40d981b118c6006c1b1897b00960ddc4d1854f067206bc03b86970b72326c6aa8c710822240c03389410e460a4411281a502b1020602e892d007e00bc4c5805906f222cc00d836312f6012c1ba899906ee268c19c81b1035a020403b8d010eba1d544dc84031a9d020601f802f131601641bc88b306ea26640d881ad02c2061c08d827b12ad0176017898b00b20de4459801b00ba23ac01e802f131601641bc88b3003601744758377134614a41b1897b06ea266419c81ad010226e43aa87591a6a1d8c628890302c20ac40fe408180ba23ac017898b00b20de44598377134614a41b1897b036206b4201811d02c21d8a02ec02f131601641bc88b306ee268c294836312f60dd44cc817d0ec50166017898b0102002c10a896d10ba017446c806500b201844bd88b312060d341a589a31332345429c86811a7e231c18f88eb137208a400d83e101ba058c496807f8a6209c4356405d80ba250442e821512da0204021802f131601fc481805b00d222cc4bd834d0696268c4cc8d150a721a04463801b045208c40d3407f842a25b4040800b005e262c03f80a91166007c00d892d118e151c0b6407f8102010c03f88b3123605a403886971b16074402e8123017601b44a0885d042a25b400582431366159c19785b50822145467f813301ba0a544758957165208c44cc83611345086606b88b280bb2174040806b00ba25ec459834d043e268a10ac85d0102002c05488b306b20d0401089a312f6158410a80691282240c114892d046230044ab89b902de0a540e140a9805e035c4c540818432231c04089a3005e262c0d881b301ae033c459891b11b2230442e8093008a0d641b0896d1332318c49685291a5a00f44758175036e01c434c86a318a202a40fe839704e226e42a18d5a843300bc06a898a810300bc4c58c4b01ae25ec4598081043e2504017898b189625ec10c885c84570d041934219843208cc459421980ae06c40d988c106960d044cc896d0d0208c46318539034f24b447582d305be255c142817b00e21a6434b8c510b72322465e89b9137e175c1fd85f8810334544b6805f86822172017c02f118e034401788c7010200e410c88d900be24b444d81a71166007c022822b042a25044618075089618fc4d1422b916625ec1a3805f125a007c653854f0ab621644d14215836206cc03580168103017c496896d0a6600b41e2848709320eec10c88d9005e231c44d81a7035a06cc06888b306a6011403a869918a202e40fe803511d6099c1e6405f805e231c1e28499036206b424381b3006e1eb410a80811282017c4bd822b1206016c45986b30e5e1a84112891b00f206044ab422b80be020401788c702460864068806c843300bc06488c680bf01a402f88b30086240c10a8081128208a44d18551196208944ab4215810225043f48043042a22cc1a3835f06a60d746bd897b134625b44cc890300ca1a0446c88eb003a08ac684812d12ad08563f4805f12f60d1411689a281030854459805d0101085610a81b103660d1c1a9897b12da01ac63142158fd2010c02e806b00ce22cc4bd8903042a08644ab89a302de153c66047e9805e231c0d98037035a0f14243849903621eb663183bb017100be01788d9164e1eb46ba89408f5b1eb43f48d6f8452268a3f4c7e91166006c02480750d2e326c2dc86990e761eb401788d9078a126424380a3078206c40d981af0ae61544494820912da318c62a8d2500ca01844bd838d12060ca422f812b02521e923d6c7e91166006c017889b034e24b43d689a306be35bc4a080490b820fac03a4d6f805e35d446c47ad8f5a216610f89408f5b24b442c896d0f5a2c9e3f488c39afa22ca3d6c7e91166012400d802f11b201d434b85b9193621740d7836706f625ec4cc855b0e461eb41948291120610442a948598fd222cc00d8353150e1c9410f86a10cfe25023f4c02f019a2362040c1b10366230a017cd7911660f1424c848701460f04017805f12f61fa44b6805f12f6020442e8b27068a268a3f4c39b0676020442c402f9af222cc1e28499090e028c1e081b1035a06cc6b7896d07361fa400b891b005e06dc4754d7d868e0d7c1a9897b134618fc4b64d7b868e0d7c1ae897b134635744cc4d7980de02ec05183c501b135de26981d69aeb06cc0d78d7380c6031a6b8cbef05f902260408089002d))) (q (ReplayFast.packedGroup 6 0x19124dec9bd0e8d366e16b82cd050d31fe63f830294d70e7c5354d99898a19124dcc2e713712dde1ac8b76991b028c0de4b6d96da2e041a08b9898ab0cfc51c4b6d869a0d645b647eb87ba3232145cc55063231dc2a1828a8adb1294250849f0fd5096640f843d1045095e12b82e104b23422158c56d1b520ac20ffc1ff008102ce05980169b2f095417882a8991b095c64645a78a26169a6cac1f30fb90fe625184a509421fba1f8c3f907e1364e4df82f30bfa07723fec4a3094a127c3fe4ccd999a2d6a625c03518952e465c88bab069a290a6c8c267050d362e29f8318950f14fc543425d85e2183c12e46c3899a1b0c0ea4c478c52095462347c99b161f3c21e87c89b1f128c250881493670b9c0d689b305c91a6e28d85130be518d634d863486ef02d41bb4d8d8946128424f886c9b17110c223888e941f00445074d8998361c7a35fc0a70b2e1afa556c7ad155a2caa6c3c24d0d0d177e2ef82e48e37150410143bb807e080c2a083ba816f130c08380b68e1f1c6c326426384da098c38741c78aa215542e440b7816e071a64fc56b193d3616373868704d208fa6bec6210dce1a1c1318cb08df711b40dd425d84ba0aaa139c5e7095203d4139424b849635f2094c1290df5175e2eb861699bf0bc466f4d838ac2147a35fc2410d7e1c7a6bfc09b05c935f61558205048d1e3e1c283a917d200ba37dc6030df61932387c70f0f1e18ca6bdc4ab01ee06ea2fac5130be935e635d81ba851b14dc2fa413382660a326bac52903f935be005811c9acf0ba42f884bd0c89357e195838c8a7714ec29b828a99cb147428c861a8c73165431c4cd799ca18ca2d0c5410b4132a61eb845109760c3c20248958a3216820a6c14d028e005a04dc09b195119963328894912f335c17f46658cca225a6adc5d70f2217ca6a8c2850a8a0a226a7c06902b518e61208ce50c710a6e376829a99a704346694d4d8732230a6a5c5af049135062b586169a7715b430b4d1b8aba346a32bc4ab0cad34d619f8a369a6709541544d2d83ba01845fb4d1b8abe198268cc55f0c2d34261ef849a95ff2bfc58085bd15f909d613a82e49a0f0f7c6754d05867215d234dc69b0f1d33fe125828c99d3133c53849b9897e26e20a7c14f03b5339e337889497ff137c1798bfe99bf184c3304cdd82220a2a66bc0f90481334e0ff828a88bf17c422f4245817609120c9c19303b933361cf8b5299831274606429b8536091a097c13b025d32c62ca823e98c704d41ec4c5d88a60f5c67646bf8dd21afa601c4df180531660818113002d306e60d82fe98832fbc17f4bff9882018c5ff4c4b81fe005a594c1dd182e056a2f0c2590bc126ce12b80168c2318444d9439187220e4c11c4b278a2e144c30d4a9797de0be2543c0390641283e00a815a93830ea4017838488bf0c3c22f840a937f137c17986609373045c0e649b38c1e147a350c4bf0d41268e34a82fc933313440eb498b8dd20902365c2e70d9525ee095896d89a207524abc2e717cd04b6029812c836b12440da45a98c4616a2384c6690e110b4e19f82d2928306b4674492d809234ca48dc34b1a75036e1aa80da92070cfc5074557801a155a475c5251a9505b6298816c8457012c11548d983e233721e1c36107850a8e1a382a28c4b009454345818c4a1602463c1651a81230e0168cd2918312a454b48b386ae357a015c02b1b311b2e25f86ca913712dc4e04859807a2ca23f4c06919cd015602a8d0686db306431942778a820db2071c27701c5099e2a182668f5b131462c472f80d636f201fc03f19bd1c9631381ad05d619142ce859b09360f6c28f471f895e3412356c4af1a363412351c4af05fa306c68246a197ce072c04a81148d371a5417f465781e606ea326c4cf0d3518fe26b82f10cb9176e05a8c0e8aff049432c449989921294275429b97d61934324847b053618c2225c2e703910f36049802300110ede268812703a90ea626f82f30cb90e0625881bc86ff00f420089f686ef130c0e541e185e60782165c2f905960a4c122436d806e080a193c3a9076e126a169c0210a4e1d8c2a7852719c200843ac87570e76326c186843f1aa90ac666b81dc84f7007c294876281c7038c2ed4267807a3172116c37f0afd08660168533061908560938129101906c62b385b0834f14f4666416d84e207f20b4c53f1acd05561ad885c826708941444131852a1812063c061018d046e1bb8d4c81531b346c581308123149c185408586c63532040c3630762315202ec34710b901662b48d6880630d2442e402f8aca16d200cc02f1316086402e896d003224b42998059067200bc4c5803112f60204680875d010a0e0467089a2810b01744b68019125a14cc01680590672020434c873b061a0f8434b8c9b18a200c44bd806f13320e2c6af8721137226fc29b85d702aa17e2040c03112f6012c02e896d003224b4016809100b100c602e896d003224b40168059067200bc4c5836b1332020401880770306246a018c03111d60064496802f131601641b689a300ba25b4299802d06720b8c24c81b1091e125434c8d010e7631443ae830d061607f46a583e104c226fc0b588c7014e033c46c81ad035e30e448d890303a21f72040c02f131601140544031803224b4017898b00b20dac4cc805d12da14cc016833902fa021468c401980ba) (q (ReplayFast.packedGroup 6 0xdd42f289911326090c29288d300c21aba2f2c34d189a1d5c6ce85c1138d15c613783231b8e15cc31485b70ae10c161378547044e0e7c3158627114a0c1436f8dc7044e0b5417088b90a4a179459783fd0e0f04cc01f45e580ae0ce41ba8703115a22ec2e08565116d0c161138dc7115e0d243d488bb0aca0c12137cdc7044e09bc45584258ace0c162d888b684df0e7c6e383050b4209bc49a897d0092148c2de89810aca2614381833906c22cbc2f283fd07f6238c3a6898284df371c2a3862d092e0b8c2468485193e159c13789cb0b7a000a137cdc70ace0c1413789b7128e148c024870306720d8459785e510b20fec478874d138d09be2a383050b7a1704137898f1ac6342c1b186e111922cbc680801b081e266c42c83fb11da1d344dd440f86c224b21cfc39f045225521cfc6290b4225642de85b712b50ca6218830b8ad6185202ac2dd05c20aa4114805512aa0ca44b0862b0c5216843b4830b12b10ca61138055114e24c402488fb0452255416a82e11a1a1b842dc8d010eae0ca419c836106b20d344a9894f12a2216401f8da7165d0ca6475895d1976238400e8d28861716f44ad40af873e0c2a02ac229044e0ca42128055127e240402485591ac605bc3708d010e0e25ac01080770672370c3af8261015e308c10189a90a26355c20740af801600ec47480af16491c1e114893f02de00fc130875e8dbf0fec2f94055865201542d086df0b7a250a36fc5a1084a01246b186e11a0216f4482816f0ebe098401f882b12dd09be49b8933126a02044a140558652109417082dd055215342d0826f128623e44a385230e0e15d43ab8c9b00aa1b7a383c34d0dbf06c449a426f8b4215340248cbd0b721d5c1378909120a34dc1a681b111fd168631686270b4109be0248cbd0dc234040b7807902de1d7c1308049197a1b84680882b06720d841a685e504de06c44b88b2f10b20fec47888c7138d06c63168629036109be2ff848d092610e44b28b2f07c20ff41fd826e8bcb25dc4b4899d0ace371a212c229044e22c445288a10aa210942d888b70ace22ac3a5841b13a20d2445745b18c5a189c2de85a111691096113862d0c5618a428f8541116a16f42d888b6865308a417082dd0552089c3158629065210946a088ba884b18b424b862b05c6123424286290bca24fc47c894b008e05bc2b58c9f1b8e187c2a28933084a2524415893b0e0e1a622f2c0490dbe15ac4d5890d185a05bc3708d01105625cc03c833906c22cbc4cf83fd07f61792415c35919911b7e024862d0c5618a46e3851f0a42151436f882b11e6187c212885491e704c448648558c56123431484930c2e10da415c6df0c5618a448089ab12d626a40b7861f004201dc2128699132e1c1e39d88b28dbf18ac31486df135625ac30f8357084a265a36fc62b0c520d841ac897312d2109430f432984520b8416e82a9044e18ac31483291b8e1b7c42a882b1b861c1c30f8dc5082223cc1a6835912c923ce11389d111551b7e1f1862b0c521b7c30b88ba8dbf23f436f88f291fb18ac314861712191b7e14a816f0dbe1d1461689788dbf18ac31486df0dc233d46808d1100ee1044010861f12e523ce31586291b990ca611383e304520b8416e82a90c521524479893f114a23e449a894b069a23f434b8c9b1b020ca247ec16f069a01e2479c227045223cc2b289ab117624344c2834d185a05bc6b648f3844e0f8c11482e105ba0aa4314857111e60a5445089010c3223fc1a685130a9218ac24686270926104421a83290e521c2c39d875d1b3a242c2f983fb07c223f42938d6a91e715241148227091a124c10486df0dc233d4680870b1b9e104421a8dd112f223fc4558b2502de238c688833906b223cc4b24dd1844e0ca419c89d1069a24046e18b25165e34661fe88e893a30ce411388b111420cfc59288a9113e23ce1fe8b2e91bb25d41a088bc90ab22ec4c2834112e520ae4528935068224ca383c707115e25dc1a089688e0f1c1c454834b12c91c1e19e835711551ac631586291a310ffe1ff85f28bcb23d446389d084df37142f288f9126a237c4a48299083609bc41545e5852e179448588dd11fe149413785d30d621c8a2f2cc2d0dbe1c1c2f2841b1306231c47145e5852e189c59288551056182c2f288f290b3151c42c4dcf8c5218626e6c6171295372e2b584310c3d372628986148b7715942dd4dc78c5a18ac2a3851e9b8b153c2a889349b8725e44b583411161192e335864a8bd7149c19f8ce087cb0f9429785ea8b5316bc2d44c07899a320a3b5c7150e321aec3c287110ed6301a6e0c50f0bd532de05a83be996b156c65b4aa3996a07f2138c271154536fe5f281f3183536f62488483080936ee0028bb704da2d826b7c0131add0db62ca836c97eb12cc2278bf482530934094477584aa0b0c3ba4db78b2a270e4e182fe9b6b0adc17d4db38ac20cba38ec6230e3a29c254ec8c10bce2a7222fc11108bd246e00f891a8aaf06b42ab4db183d20eda669c2c719a5318e0808c6282db00a40b646f3803e0012165c6f305951abe02b86ae8e4b131439246e380c21b8a5d8c069176126f626589bd09d528b65168351149d36b62b5861e9b57004400580b88fd703fc3f54da787f60a22349c693164136962b7851e950f0ee45434da38e2a0bea62acb6d145a31545274d9f85d2) (ReplayFast.packedGroup 6 0x3404629891b13421c844ea8c890d9a16e464e890f00c210a446d861f048615944e747218c4e18a46ad8d3f0d620f844ba802b135d010e4a6804312c6006c4978191117a007c65e86db0dc231443858c8913aa227403489870e421aca44ec963003624bc0c888bd003e25340218cbd0dc23404487885982de01c2390c8bd0e42237469f89a087ff006c31582d50c4e0b841ff428d803624bc315862704c209b414689d487ff14dc1ff828c87eb006c497862704c209b413589d507ea23da0c8c0d712c60b741708191046626bc42c89d9043a253415582971085216642c821d1299216600d892f0a5215442ba87590eae31442dc8c97185a23dc48780e100b617f40c486af130d06464ca821d046625344b1801b125e0b5416e82e1135e0d141ad8351130e26844ba81911a26276415589d5050e0a5c136882c90ab0d4c42e47a981ca305c1668be68f03306c0de4617857a185a202c3d7089e1012059c0ad01650c26058878080eb0084184807482af003c0ab477596b62ebc5238aa70e9a2d0a3b4cc370e911d8e15e82fc8e97135c32d472b85e2197a38fc4cb14e11c1e5698705961e090c5424703868a0d7c51446df89520f5407a8a9c8d7b2a5c6d843ff87fe0a1235bc39b073229b2349c2030469192e56f8a6b15f1185e6b88db08c2b110c64545ff894a301a2fdc34d145517960f68c068b63097c6bf45a7816a26e20e6c2eb039916861798ca28b27130c5ea428985d20a222b8c4cb0c9515265b6834b06c20d5c5b74545867a0d24517452b86aa28ea291c3591a691446349871e87db1af439b83ec892f0e7457244258a2614642d143e58a6200b455183e4881f01141af807487cf17c43ba439f8b2a128c31b40278a56009a1b8c4b30a010c36016830c866b189c3148676815f349c6148c9480a301446dc4027804e02ba194c04b003a05ec03b430b804201d2115cc9b04550c160358d1685c7011c0b7882a8507008439a426f8c5a18ac6d2401b8426089400d411f807634e202ac62b0c523502015c52706b235aa00dc229023e00ac1cf80550c5a18ac314801b04de147c29085410a8a26944d4828308621852141c93f05ba189c17082ab1356156414b8d630ba6077c42b85930a2109be114802b0036371c49f822712f2370c141862b0c52185430b8411052209ba00dc11f005608a449f8049073e01543148549050615ac2b28979134e0b8c30c829104121b846808305118a006c4bc822700ea01c419c8dc3069605ec5978d19132d0c164d380c90486235a171c4110852265c0c383710486006c46b80c911890a0e0158229127e0e7c16e82e1055626ac14b85a1134a189c2ca885684df24ac65a411f8056089c11488b080af18b43158d8280570e7c02a822704de00ac45288a90a4e015c455811f0002013c44e8c3911760a5c14180df067216c40fb88b68507089c45d85270aa218ac31387590eae1cec3b982830822109c30588af0ba60d541f388b9061a227c2a28570850701a41138425066d047e1138057115615443158629023e1d5c2dc8cbd041222ec1488dca823f089c02b88ab00d2149c39588af084e047c45d8703067216c419a88b6823f18ac314830a80af17ac19f80570d6d00ae137839f0056012c481834d0a9e0a0c1a6875d1a02244c0c08078805709bc1cf8055005624cc4b28049023e358c2dc875705c60d7c1b089670d3e25a2171c551050734dc2d0896e823f2594315862912e60c14218856b0bfa148430f8339165900ae1cf80550a4e0d6414185a700561cec3ac857501be371461c894a805701541cf82830b4e0d64293802b1a021d7406f8328805701541cf82830b4e0d6408f852305c6252401588de85c70d64293862b0c520124302882b052205ec36f88e3085236b208fc52700420d646b583e100aa0e7c14185a7007603841948049081e1814415829102c2060408f8201122a18b424b82e3091a12146a78c9f084e267a194c62b0c5224d4194894a8b4f0d6429382dd05c217fc2a682ab0aea1d643ab873b0b72358c49a894900d222cc015893b11be109c2a3c0e1031a056a141c3590a4e18ac31385450a8e15342ba87590eae1d7439d85b91a0235ac6b183e10bf60a0c46f817b00f1151e2a283590a4e18b424b862b05c6123424286270a8e147c64f85490aea1d643ae873b1a0235ac291857187c20a0c2fd454786b2149c3158627126a037c3ac873b1ad60f842f94523929623d4024817b10550c16316849705c612342428973193e2592137c39f04de0c142b8854700aa179407087050b4e1c1c29185250b4226ea383c01b069a037c3b1875d02c2061c68086af1a56018446a45478bca100c2a345a7873e0c142b885a70e0e061c0c089188b4f371c31385230a4a23344dd83b90b4d1c1e1cf826f060a15c42f28705069a340c06f4705869a24ec0c38cbb1292340c3aa45e58e0a237c00e85a10bc91c1636f834d0096371c3828d61069a007447388e50f5223d42b285c111e11c1636f870501aa1d2a382c34d009635822a3c5470c56189c2f946df830e05ec47345e59276250c0c385230ec515c61378305069a012c2a3862b0c4e15c42f286df129117966e385490e0a36722b8c30504de371c2a380550c56189c2b885650dbe0b5417085e50e0d1d2e00d801d117d17961a68dc70a9203840c683fd165e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6c45fcdaf065105f600e8b0b153e2c0c1358a0b02fa22f61128acc82fb05f413d46d1819a2bec0288a8484d72c0c1138acd04d600745858a9f043a08bc56986d115b5142e68f8ad284d70074585835b025b035c57d40738b8a2bea031c3fb165d00762aa8a9f00c601cc45e8afb150a007402282310452087c56d8acd15a622fc13580710d3204b46288abb03fa357428588cd95ea23261a38ca6917b08a410f8773159901ce03985558466282a039cb0300c62a1454f806f008a00740be82310452087c56d8acd04d61dcc57d835d00e6155434c8af518a20d9c0fe852d117a03623b9cd1514de08ec0018d590e0d155602280730d2e326c359877280c715540318ad300fe23122aac555118b08a45664555953e15543b9c21f15a515560668a0b11922bd41b3877703ee32cc2088b0f15f615541188adb118a2c941ae87731575232601488c9019e2bea464c0cd14160d1c0648cc314de2c3c6a984178476000a03fc0cd1416007c29c800b00c2019455d8af5082e2c0c1bd86811a7e0c7c54f8b1307c2058c06e807e918b0334505801f009222fc03b86971936104465a8c5f15e922fe0c3817b16061a0454f43eb8176247c49180cd14160d7c2e083ea917b18340014773884e2c0a38fc0d114dd19b604a8a9e8caf002c198462585d6366229ac5370a6a18f2231c1db03b211fc312441f8936107c279846282b7003c005815a82cf19bc60e413183da1c4c38a8bed0d7619640b381ba80a7014c098454583e21dca291c34b0a8912261a8852282530ae409441b5891206d22fec6670e3d139e22785fc880b07bc32b43e7896610120c5c2e907cd047e0c5811e80a30d1402843ad875a139a30ec36f0c390e7e336839e917708ec13142df9a5a2ca2165c7190595095e16f8256836b12540da48b989be364a286cd450a1a302a45bcc7f09d51b8633a86e0916b24444688243123922ce1ef844c916312bc0dd48af8e2a11b46bc48ad8cde36da3c9c3d10f2522ae22a850684e70934139429b8c4616bc14d48a98cea1eb222dc447079907362518634830b13140e6417787a6116a0aec15d02f2060c0c289ec82bb0574511817713dd05760ae817515491e4e25a8792914f1a1c6a446ff84d6325c0bf86fe914b151451448a19ae20752420c0110016210244fc4d90b75227609384430d85216609181d29083136409780c503b520be22184ea8a1b030c2864773888612623afc66b0ec51c8e5f686588e430ba432046e189ae12dc32e83a50cbd1ad625c8b668d6332242e986cd0ee6182a344c4d70b6d18b60108353009233da04ac095006a1432315cbf70c4b0b340e543a58aca0e94617430d8a660ab4655830c8c3f019419843cd893e13aa1c0cc11079a0e0230bc1e90c2d17f626a82208b7712d41e885048b3f00e454383210a861912273c585197d12a61a98d4c891b011c42c44398aa20124294801f0872082424680770572324406f448d8a52348a21cc5510a521ad21f5c3eb036110562928dc11b390ffe0c6842706ca0ff423343e587fa0634634433587fa31b2170c3d505ab12a454e42ad803e011c03b4299856e0bf2146c4e7086909be2ca85971065083e3128cab187d06c60248d2e80870cd402141918d0e1c5202bc5af1109010e021820f135d01561a6885c8087010c4c38057117a0d3400d892f0a5233841a6804b003624bc00f8cfa808718b4315826f008626bc2b080548087010c42e81b1132a0d7c0c841b184de06c44e7829907660a3446742998c5a189c2de859f13890a3600d892f076208ec4e2426f90ba25d410789af06b20d4445e80d71329083e1188042832308bc45e4057845e010a02ac5390a3d010e02a89af0086064445e8963003624bc02b89870542006c11a40578a52007c1a6827b19c2210c15c8c9080ab258c00d892f032222f416a82e100aa26840c3820f13b2015c4ea828704da174c417875f07ca0d2c4a68975130e14e41374057841e27640c888bd12c601544d08187003624bc00f862d0c5614dc28f80570ac6261c20a894c841f010c35840558086015435889d880ab258c14680430322006c316862b05aa0b841ff8287105e20b414b8299129a243c2b1842f0a3e261c29c88dc8087064445e8043135e0154107898704de006c4978963003e0a4415681c313aa150c4ba83f586b22172156c055041e261c2b78191117a258c0b78187121e10bc4d0404380aa083c4c3826f0ade010c4b1801b125e064445e801f05ba0b8429b853913aa25d464486d518a622cc4d08689085e0ab2107c055041e087c4d7420f803624bc0c888bd12c609ec0c0892680ab0a444b1801b125e064445e801f05ba18a4170894d05560aa42fe89870e461b6c3708c511a02322448d89d513420fd421481fd064a14a44d7404392c6006c4978191117a007c16e862905c2010c1488055041e2534154815300d2261c39186db0dc231446808c89123627544d0832507ea35d44d7420f8416010a02ac2dd05c20aac03382ac8087258c0c888bd0c5a18ac2468493008601ac0338987121e01544ec84390532106c420820f11ba0d3428f8539135d015631586291a75010e02189d90b7601544c345bb808627644a689630c5a18a42ad861f0dc23274487806111b6090c2dd89ce8c3f25342ad804313b2258c00d892f032222f400f862b0c52) (q (ReplayFast.packedGroup 6 0x9c585873b01220e5c0318003084a01ac57d89290e3d01ae102861d051e1c1a031c02716160074574802d0e761cd4096405b803a2ba429380de80a7007457480271616149c38580fa80a314742d1403f803a2ba40138b0b007e1c2c3ae85ea807f009c58580d70da1009e01385548073033c542402981922a12013c053118a087c569801d15d2008401480390d321a5c39d8c511936322401f8afb004e32cc3598af4804f2c4c29b801d15d2230c1cb821f0e0e01ec001802704d500fe00e8ae911860e5c10f8ad30092083c2548a6f0006180406487048073087c5698049003a2ba41858029843e2b4c00e8ae900420ce41a0835715ea2c0c2b08d5d157630040b7829503862c4a00ec01d161600a42aa403395ea01440668a84803b00745668029141600cc1bc8afb007e2bd401c87571936014454283eb02d100e600e8acd0a5200cc19c803f19c22bd200ec01d007200cc19c803f15ea153c0148a0b06fa2c0c02d8abb18e21c2c3ae875480b700a4505805b042e2b4a02dc029141600cc00e80e10312018c589852500b60ce401f86af15e9018e20186d6807f00a4505822d06d200cc5854029807e2b340148229161500fe00e802916161a04581803f15ea0d9c67e8ad319e62aec0b8806300fe3122031c029161600fc57a8cfd00c61dcc57d4063803a00a4585803f15ea33f4569804906ce343c589801f0d022c0c1ae80770d323144644805384622b6a01fc03f15a600a410f8b0a807f00740148b0b007a00fc57d8d150236105c537403f803e156c4644029807e00a4569403f80660ce400e8551007e014c34b8c9b00c60c3c035837506c60ecc1d88b0315ea29bc0018c7104762aec08f8acc80d700fc45e8afb00c601bc1f585c500060ee406c406380a634043ae8033067200741338b130a4a037a029c0330672014c0d88acc80a7089401fc55100660ce400e8adb08722b3401f8cbb162636743ab8c9b06721acc03c8af5030e0d94581403f8aa200cc19c801d1a021d746ce803999762c4a014c03f15ea00cc0148b0f04362b6c0298b0306ea00e2014c03f15ea00a458180530dfd00a601983750051014e0c3827b04262b3201fc03306c62bec054803306c600e657d80590b8a000a019c01d007a343c5898525007200cc0298a0b007e2b3400f8c8918a21d6403189f7000616f4587807319c22bd403585d080e70d841a6835f16062bd41828afa80c700fc5668039003a343c58980531416007c6448c510eb21b4c3b7826d07c20ff420a8361160500fe0298a0b003a00e459783fd16060d840c387b5022200fa029c21d006700746878b1300721494569803307fa2cbc566807300a610e455d8a0b0312018a039c01d00660ff45978acd15a600e46878b1300e6282c1a6801f15ea32241ff86cd157616e46164073803a00cc1fe8b2f159a00f44fb800304761c7a031c03d01c2016c031801680672c0c039836106920d6c5058af515f600cc30e80030b7a2c3a039c039003a343c5698551162636743ac875d18a234040398a0b044e03445668a6f004a3222039cd31160500e656d88bd15b600e40be4063807a31dc2ab8c8e80732b6c01c801d1a1e2c4c292891f124608bc505801f0092018c58180df0c0a1d643ae8c511a0207f403b826902e20a7a031c01d007a0ff463b89f7000601cc1d9823b14dd00e600e8921124a08bc5058361069a0d7c5818af515f606641fe803918ee03941d383af083d00e601e83fd066a31dc08e827907660ebc0e5401d803a00e2014c5c115f500760428af500522b6c040801d16162a7c19c837d1416012c45f40398072020400e8b0b0a5214945668063162500e60428af500522b6c040801d16162a7c0b18acd192e1b5468080391626344c505834d065100e60148adb003a2c2c54f8163159a325c6288759010a2bd401c8d3d1b3a282c1a2812c82c7021457a802915b600745858a9f1a7a089c505408580522b6c040801d16162a7c1b28085159a084c5978ad307f62c4c46383ab15750216040836500522b6c00e8b0b153e02145058d131626058c55d88c702d308745694163885e035c2b38afb01531704587408580522b6c00e8b0b01522b4c0428438815302041b28d1e807300a456d8081003a2c2c54f854f0aa22bd4569836504261fa4397821d159a2aec2088a0b0542325c023816301ba0a440544029803a2c2c1e1817d153e089456688cf045e282c0148b1302da1b5468081b0805300a401c8a6f044a2b34467822f1416012461f808107f60074585869918a208ec0b4800315f6171c3ad8b148053089456688cf045e282c54f802901022344589854307f60c7c1b283751199234600e8b0b0a522a7c62d816c919b233457d48cf844a2b34042822f1415021600e8b0b040a02041a6835f15ea2bec042800b1a2e033c383416981022a7c0b6823b162605a40014085810a000c11d826b81aa29ba040c08115b622f400e8b0b01022b6c1e18b0304d6282c1b08a9f0a52233c6688ad2919f020437fc21b15b50f0e2a8817d84362b4a040c17d15ea00745858b0304d6282c1b08a9f01022b3421c86ff15a60a441504081803a2c2c581826b141605f457a8361153e084c5698551078634043ae8d9d1a6e2c4c001808115f6171c2e08b15161e18ec667417d953e2c0c1358a0b003a2c2c1b0804b02fa) (ReplayFast.packedGroup 6 0xb9c08981c480ef13743138b2b098a309c66d83ad00ee09a2082c4dd035a19e466584c505d6309c3218cdb04d2040c082807706e60eb41c8418597ee0b641ba862a806f080c01d8037030910362d789bc86230c441c4427184da09c2203c4db19bd100e28b879087ff15ac2eb43fd90c2343c32243fb8946129440043f19b5210d21f5c32d00d90f762bc832087b733cc21943c3953627ac4fe817f14050ef625184a10f750ee61b0835514550ed624f87fa86db0db441243b3886e10cc0a185d082db04fc26e816d19dd0ec625284a10fd90ebe5db8b61168e2ee4554874d14990e9e1218ace874b02bc1648ad48723108c312409d8b1202741ca4383846a34941c5437f8a2a1974017865e815f02bc3d882bd1059037e43a88310f72037c435437d878a13b21bcc481192509d61de837f0781006e00d827484e731d424485fb16d503d6139883881bf03d406f4375890602821b9c01507ba11321b5c14306d50dc643d84470f850dbe24f84a110d509ce428887f04e622321b6c81f0bce20221b5c139002d0ae6196838684e70ae4139405181c61164312851700a10b4e3e482d286d31aec64643658e022c121b1c5970b950d66672802e86a3145c3a1433788ba0dc218fc31f10750cd618883be865316bc5fd431f8bce223a185c2bd107500ae015864a860b350c63b877885bb1e14310863705ba18ca171c2f90e2a1884456859506da0b7623a8d84812f025c17242db98321cb2169c46516090ace3608a70855b12ec0598315080d07862b581e0851f0a3c28f41e1866e30e4032c06503c10a7e33d8730852b0bc43078660851f0f6c2f040398c52197c01c82cd18f2126c2c28c2e85130c2461342838c9e0e9213cc30f079e36f41de41678b2a059a0ecc2f30a1907260e48c0f059e0b3405880ab03b104ee2c980b5098602dc07e813a84d704243f586e50612050c03e819e813313741eb84bf035a076c5fb862b19aa0b7404c426989ba089c0ed82690c55045e1eb84bf04d617c46b3811713721834206427789b6337c178861305d606b4623825519f20acc13e856907221c92135c4c507ae17c408b8451081109a60558cd4845f3064590422d87ba05240818b1e845704dc0a0830883b3318c113812f03b1070e11384628277072c166822703b218ac09d81c3025d089e06286d8843304bc6a34217841e0bbc25f81d917ee051c2458309006a07da107c0c519310816251867109d507de08a87408387122c01a41b185d613142cf8185007a099c190853f0c4902566a38c270c86025460541a787a233120c4cd1b0af505f660581f7117105ee5ec8675076905c61f8863c82df0c741f3416d886a15ac147416988aa00842838163896e19da09ec4d909721412096c2eb0dc1047e25c8500823b02340cf411b8cca19c4335889881f719cc2ff40e584aa0a2206fc44711820b543c684770e22116a06dc5cd0eca2e2a057c2bb01530adc3d54091896e191201ac309186a0282015c02b0069021607e83088103156c156822b0d2d01fe1d88d8a80c700b4031407b827a32b40ce80c3018a30ea03bc1ad0f52126a037c183144d01ae29e85850a3d018e10c85330d19016e52e879280a712e45e7404785d217e2022c2e706ed00fe6438bef060100e616d848f0cbd00d635b8a68806729e45b0839d16d100ae32586b7092d00a659085990de9009e25186711385008622a8cf0803b009c585801d15d200841ac8a0b06a204b2010c01d15d2009c58585270066282c010802b15f600d456d80290d32340439d8c510eda1d7404882831252171c1cb800314de2c542d2862f0c762c4c6448d9d159a143c2f4826104ed00a6013801d006600a4015838f07122bec5748a0b00422c2c2078a8500ca00e40248ad30ade00fa01cc027003a00cc0158a0b006a2b6c5748b0b05c62aec0108afb081e2a1403b8c3f02f619b45374035803a00cc5748a0b004201bc67d8027003a01ac5748be3161500ae0198a0b00562bd4025801d15d2009c4818b0a80570074574803314160084014802716160dac581802b0aa2152c1e18ad3161e2b6c02c81870006033c542804510561a6439d8597012100ae01c802906d62c0c0138b0b003a2ba40198a0b004202bc5898527008e00ac1f08d230066282c0138b0b003a2ba402280db153e34ac4158a6f02c2061c0b8803515b6112455d4047804e2c2c00e8ae90a4e30aa01fc047066e109c55d4033804e2c2c019805b000500ce0968227159a00fc587821d15a6014c0138b0b0aa20074574802d0052018c58980af16060dcc0194063804e2c2c29e85c7162a18ec612403f804e2c2c2a5801d15d2089c566802d005217042df8afb162a0e0c1b78b0315ea02bc0668b13150a18ec2be80630e5100a603f801d15d200fc5058021004e2c2c3ae8d0100f629bc0408afb081e00a2040c26b00f70074574803f141600843ae8d0100f62bd46958a85051e15bc33f8ad280f70074574803f1416009c58582d30bd62c0c3ac873b00560f8403d407f803a2ba40138b0b0a4e33842ba8af5004e2c2c2a8850a80f7153c02587570eba326c6808d55105610440b0846680e718ec0d3406f809205f2035c02707862c2a031c73b118608641cb83e1034d00fe0b4803f044e2b3202dc5c5025900fe0138b0b007e1d6402d403f807e2bd400e8ae9005a))) (q (ReplayFast.packedGroup 6 0x2c405580e883b7076c08681db027e021c0cf444991160bfc2248712898b091c26282488a3b13243fa887b087a14462528c8a888f303c08584468a17021c0ca8c6084c7079425888ac847f16543108263047d09960f486bc847f18842d9826519ae08fa007c34f0a15002e007800b02bd143e0678c0a8a1b0bb417243b9819a302a1a7c34f077204a21a7c34f06b60d745174349948a2e441a48a368a1728b4521431d807a0c72269c0c9181513160278684897f04dc24b44ad867621720edcca50fd6089a074c12f090211fc0ee81db05ae03141138c4b01d10f660f786ac84b7022c0ce410184b604041ec44a9983635ea22dc0b308b5125e0458c08892732bc0348386891f02341e780d888c714a4367429588260a5222dc3bf07820c5455e43658b36167430840f985fe03e411f4115898a0454107810306c900de17584c5166e00da0b6c16d194901ee04582c500f5116615b845185ba368a223c22b033910fe33d8364887312bc3c0424b849618c2213c67d07f1105e6b48660882b01f400b43f989be0bcc3c743c3817621640cf43a181fe043400b4381898a3034586836596561a0c3d6422188a60882180c53319410be62cc8b2113161e2a165c5970741085e10b8240849f02e406c421781f20bea0f8c65f0cba104c2b2802f0c36108467541eb85d21b820e5c7af0c061f02081c2e712ae040c18481ca814b18840d581eb0b321b1436486e70f0a1a1c1658241047e12b412780bf017a0294298868b0daa07f20f5c2b7049a229a094cb7917560d5c522412589a60aca07acc550a922292078c0dd07010396339803f8252037c07880e5042e025401f40f183ea03c206fc1f501be03940948629042e009c078887101ea0bcc26f8d47181634b4507815b1366105c11c40f5878610fa078c0e5042e009c43880f50249037e06f812901e202540728217004e02bc0fa8871024b110c26480cb0fd903c610b81f501ca009c05780f11062185c40940f1908e204409284cd1141037e0728129004e07ac0788d47141e07d40948c0b09be0bcc0728629004e037c25f82df013a10541ca40f181e20d920f5c21703d607c2072c12901ca0be41d682f9025203940138217012a04544388875060220c21d6cd47041e302c0a383090227044c11340df842e037a17cc1f5004e085c438844305f22f8427742f9804e085c1d6887083e3085c013886303e2009c10b886308721d1c3a48bed0f0a0e7c21341f18946363c30b883281cb0394078c1f105f1039610b802707f203c43f688710a8a1d2435d8be5080a03ac14882c101c903c610b80270fda129407843f9842e1fb41fc8027042e21c421c88750e921e14396443f88720eb63a38bed0759109e6d88814875b36c4409436587f2009c10b80f181e221c217cc2170fd904a622381f5084e110c094866b05f2009c270867b06c90be62138129042e009c27086730cf60be4398856d08721d2435d87ed080a21aa17cc3ad05f110366b385f10b0e310c143412983ea009c10b840d094621cc6c683f9087e199c365883302520454425440d842e009c4388667081911265f585fc887f085c1e18667042e10fc21342f990e210e43a7869505f220c2223c21710ed0c06180886a81cb2124072886a81e303c421c443f83ce204a213c02710e2085e3398426822b083c10b80c30d4207dc08a82cf01620c240a683d88873132441743c987921792217c0c9184d109e0fa84a1004e103c440441f858234ca20bc09b08290b4e27082d2882b33944df440f89921852206c44308190d963d683650c8503962f880e487fb1934406417f8e260bfa0b2c4a3115900fe0fa88131092133401f4131894a133409884eb116e059436140f18e921aec3f680f1106105ce3388804826305fc09882fd0d7205cc391417f97ca04c40bf82fc87470f241d186eb048107ae0f5881287471284388870d07450fc63118d868787128c43a43ad894a1fb21c8c39107290e9e54183a716010e961f8843287231634172416582ca1da21bac03d07f90ace33482b285b719bc16d4279897609e207dc1e501f50dce0f4803e84ff19c40e64131894a04c20aec15d0785006e13f801a860310fc36f42f983ea1d7a16cc67319cd06d624981b484d3188445d41e783d622720a4c1e70bfd03d615d88488197129445b402797c2009a054c2e90bde1902013c673004d026615e82f8804f21940658027099a12846414027804e206203bc0f31b7d009e013867100ee2222013c86500ee032c1348027030a02a40a88098804f032c03b8269004e222417984dd030a351c6058d2d0292030c18481f701ea13bc2238835057a08ba07ac7490f0a2c82013c7c50b32009a054c151030a128405480f5099613b43a786950ec60c044144269911214443fa407780ee09a4335888a80ef01dc13480cb06e61fb425282d886e7128413480cb05b316a444542698ce6219404a80cb1b121fd204cc099074904162cb870881531f140c28151045e02a43d740cb83da07d408287a4813313741eb80991282031406581f6820b07d4116807702a207b41348185015e1f4c11787b880ef138404a810500ed09a633586710faa1e9404a87d2845b07d40e1c1f30f3d026625f84dd013202c4315418589ba08b40c280b10156089c66a81da830b137411681130386335411381848227) (q (ReplayFast.packedGroup 6 0x13840148077012a109a014c87b00ee03b409d8009021217dc270867910ca22242f3822f05f200a44e98268821301dc09d800909c210fa03bc87b00ee1fd425480ec81e70adc38740bd81e6200a052c9bf082616c203bc1f30fe901360f68d94801301dc004404b801636ac61e80b8801320640f680a5022a0024026826101da02f445688248013012c052844b00121294026826101da1f72004c0a50096112c05285f1009a09840258111001203b40b2843b0882102c407830f044d0136084813107f60132098c0a5022b112c025404d84c204240258161111201343fa410984c20294004804b0be2359c0c5858f089604240b2844105fe03e438981f917da33744bd82b50fce210c351845f1091042602580a51ace163c2f882e90356044423982ff01f21c4c31881f919fd02961308009099210440768157014a09640138c8a814b055c099826100121044025815902ca045421e81090b2604c4448886b014a214a0b2c26102fe00220acccc10ff9055e099804b17f20ed41308009082204cc0258bf9022a05fa099c261001204cc21e887a826709840048c81093104c616181da824f04ac4504119850211aa025c261009503d662a80f50a92148c29540e5868e2e62058c5770af2147a047c06902e5018e62c81c480970024076804b00c605943e2406380c6138416c840f011e02f2031c0630ce6039436580b0814b02944bd40e58992127c21e8c8a816305943e5406380c6138416c808f98820eda031c06302ca1e9a031c673081e1b2c013404b8096002420884e10ce619ec098404b81da068417480090822018c025825505e20b0408c82c105e2095420884e10f92119448b8c47011e055c6478d5118ce08a410982ab0c22162c2c38afe811f0b0456b8ab7083e084c10e821f1596280c57e801f08c61232025c41102b204cc398866300961324058807598820752025c3e10992104427080e503ce110c09383b7072e11bc55b86c708d21a3c19c830f011e107455989f3009601d2099c41102b213843e48465156e049c058c12b0f61018e07681a105d20024208867300c6095417882c10162046625e8d670be2046409982870426365c15586e305060d9445a840d188d02c626484110f9202c4645406381da1384004841102b21e940728443042a0e5c55b846508d20f842f88339061e0f3c0478ab915662ad44f9852f00c618b4557821315610686339800908221b2c3e4804506de05fe2648c8a82631cc4169411797f6209a07dc0870829037e2d7881c809b19c40f684cd05fe05fc38a876b17da1aec026865881bb0a841d240bf90d6111442d40bd894612943ef40b1894a127c3ed40278946127c410402398fa2172004c67301da00240f6882303e607b43ee82e706ee009c3f581090dca02c4055830906d601f4163819c80130814076811701be13343fa84a5026236fc17f87130e2a2fb435d81d70cb206f405e80bf01ba008c004876b1111037e10280ed022e037c3fa8be101f5037e116843b0fea129409880fb1b7e0bfc1e580eb0e261c545f686bb0cb206f409180a301be217404682c7034108b626685110fe9089e3ee8d8910250816076881883c3128c24f887c822f206444084cd022e07843f5810908961b94642826b1b1a02c4055830908760dac03e84eb033a1d3c15a89a283c3045c01385a7099a0dc417f87190e2208141e6887c822f0b9c5fc802718f6009c08b84cd06e20bfc389871917da2fac38881d50bfa0f34091887f0f7e09dc2bf884c81e3111407841db82121b94115825a81e3128c1cf83cb0ee101360eb804d01e206ea0e7c51b0be905ce0f08c13137d026e60584df05e6359404d8be9137d03ce30187e681db01dc41b40e98826027468440df88760dc43d985f104f101de07482f309be037c04a80770b42302c6a38d2d01860e8409783f90cc603b2077c3b117c2046c3fa40ed82e6021c3fa80f308762afa03bc0df012a01dc07287b90f3e07cc35f407781be025433980770fea07cc17f87190e221f0c2a2888080ef037c339809509be18a40d787f501da01dc3e140ed898236fc075887b0be2359c1eb83271865037e270842709c219f41c283a901da009c06f83ad06b103b6270867d070a16ac0e7804501da128c077879f03ea22b2077c4e10cfa073c1c285ab008a03bc07641cb878a320a077c1f302c903b627082d90fa620040fa84a51b7e0bfc07780ed0e261c5437686bb049206f404984c481bf19cc06f879d077a07cc4568d890f7506161e780c5044e02cc19a417389922202079c1f30a2103a607980e8823707cc64141158fe610f43f840f381e619cc445822d17f2138433d873103e6132c288851d0876076c44040f38ce60454079811b007e009c3de87a10fa21b2c2cb8c270f9a028c21e83a28237046c079c4e10f8e0a7c079411b97b6200a08ac4e1023619ec398817317b6061408a803f0f9e1f2423287b10c32180c5e4417389961e7c0fa82b28237132c0f982b281e736fc079887e81d3046c0fa81f3039619ac338817301d21f5a0e5c1f3039608b607487f4839707d43e381f50f8a07d4224822d05ce1b2c01384a309961edc3e087bf164216641178029087a0f543c187890f160ad40fc873317d61cdc37485710482072c1cd8ac918cd11260f981f5008a1e7a08dc4e102361122074cc0d0dca) (ReplayFast.packedGroup 6 0x8c41a08095034a04d4088828a81f721040778165066213640b185b702fe022c4208331019e035411882290efe336407d83f3034a0b5c0b680951a1e0a1a0bfc17f174106165d08bbd02ff035c1a58a5682e316bc445416d96e60d2c51941578b5e214209acb3d170a090c54640fb86ae0cf451f8a170486278a077c0ef1816030c6a3813501f6168442084d907f2055c07484b909f602941d08abe81df302c0618d47026a03ec07786f717fe1684179884109b20f4444f80f7027602cc19b8193014a05c40b683be82e31d6c669416d965e0c5c0c4823481d3351c09a8c0b05e618a40d7816d01d226fa0b6c1af17d21774226416588ae05920abc4d902ad02766a3867511360ea42148c0b05e618a426c81af096e1b845ec867511361aac1e889c108ce02742c1817082c7141c0b1850082cb32940b68481019e3312082c88b0116210437b85b709b216bc0b280f7020a32940b68481019e1402082c17f10ca2204267810482cb115c427861906622204301816514c105fe1e3886482cb0d345d3415989b205da044c2ef0efe13640ee815107a203dc044846682af143c19b414d988226620a4c669056611b46db41458a262252013c597004d04fe2ca87ee8267165c2ca8814812f038c211809682630804147412f81ea2172094c18f0a15000614b85d30d62182c000877b03be32f2093c4d70a12140208ec62505d631ac613404d981e042c026845d015608ac07d819e82371a6c6004115822217c420440b18cde2002044c0c3011e18a40d78295028e05341ef8089030a0c4424d85850161031e06380d881ef12d40d340a58012026e04a809b17b2226c1e283d107a610ec22e87f5106e03dc438885f0596223a04dc09505da026c26b811b014a06a408e88250cde045208ec1e5023a0f442dd83370cc6098c2548890823b079413186bf10e9029641e82631011026e37b8d47013604d4052411b8fc620042ca866f08b20b743f387150dee0bec3ee81ab047d0256440811b0dee025444581a90dee047433484cf01e61bdc42085af14e22fec3ca80bb0dce2c5c5e18135109202cc1e88b4c823b133c41686690b5e29c438e870f0f320a4c378409590061f8c04a87e681ef219443d80f710b9046e40c87f51116079426882b2822b08fc16d40a598160bcc31481af05ca331c05240f7895e0f5407b40098012221a084c08b14c1020632886130bbd003e0078081021204a41a98b8082130d7c5bb40cb89b6032a078c66f0cd2226204ac2b70cd21c3a020cbeb008100fe0ef82088013025407881f5007e03c4339800881e319cc07882bd007e0c0c38a86bb11b21fd201fc673007e2f6c07881f50ce603c444482bd05c50256339809481e319cc07840bd817a1ffa080cbdb070103e60c6853a81ef03dc18383ed094d029e0538848801300240e1403f807e03c600487c281df04bc06340cb8c9e10da05fc64f076500560088014810310ec1a7403f82c200fa01cc341010100d601c865a802b005401a407b80160672020c82707fa208a014c0e102bd008e0a28c08801301ec0658023008200a405f881303da002462e85e3039a21d2004c0090052008c05f881303da20c443580ed04fe21d2076c5e710e902fe0768009008200dc0658023161a190c66d8c27015602141b5807d036207b4266816101de068c15a88a105fa1c4c38c8bed0e22075c05d80f1093e03e405f832d07d6088c1c540f99596280c57084ef06a60c32078c8b709da02fc1e282b881df10ec07740ed804600a440940cb819601ee078807a8197008c43880cb0046010401480090992204c0f6883101da2124026810b0e820c2403e82c5088d032e03d80cb01e312841e440cb80f6008c4388023019603be1b78760819710f443540278b2a21e2011c0410046009c1bb82d10b2603f405b8bdb016a176c26681e101de072c0654027805201042ed8bdb004e008c40d8009102e201c2f386348047010401485db17b607b4013837705a2164c07e80eb016e02d400480f902020e7c40b87890e6e201c2f38c19004611dc27183ee80470ad401480410bb6164c40b8009100e2f6c013839f0f1a1c44075802301e2217408484e505aa11f411f4109808202dc05a808d17b6176c261802900121384274843b0346031c1c983c10776311433e8dba80470f141e78022820307b441240f9805207b4004848f019621741e28825073e1e343888817088a31f423b82d5100d032e550841501b1010602081f3019602ec03d84cd17e1013609b81008083010402684cd019603be05d8bf081db0adc09340cb808201ec3fa84a505fe1c540a486bb078a06f40518b4c812b002441b407b8052206203bc1d10839013601487dc80830134014c029008201dc44040418052072402084c901dd0106014807b18060bcc26f8d2d1a8e04d42648c0b018630ec0978087062a02cc02081f9012a07243f381f3094a12ec07c811b0b1e0f1422d40958052072403d82f309be34b46058d47026a03b4061812f1876132415b87f5094a07cc04a80cb0e3210ec388837d055901ee03d810903e636244324109805207243fa4077994a03140618c3b027e114c08e8076812b07cc14c407b805201ec04a8881005201ec076813b1116213c326879507e206a43fa409589ba04fc22983d7086a33bc03b83ff195101de1eb816c8053)))) (q (q (ReplayFast.packedGroup 6 0x2e545a2803916f901be0378b7500ba28d2037c855047d00ae015813280cb165c3f64063880610b421880f480570794047402586a2051430d841680430024037809d0772351c01080951816030c5ec84d3004a22240e587c2804b053c3fa81f702fa0bcc0a784d90fea1cf4031877908ce0f9409f4021801202740378bd9077213640ac802100ca00ac25a85bb0112198c3e180c50fce200415d8024818b07bc17f87150d7610140e588908057002404e806f004201945ec87c3005621d40e587ec8057002404e806f004201943e18bd900560306337888880cb302c06185a10432118404d810d158900ae010809d181602ec01585ab00ca0bfc0f787f480cb1c4c3768248805705840378009013a302c0618d4705e618a426c89bf070a30e40158231054a033422a84fb05be33941ca402b8012136404e814f137e0ac4010806f02b22f641dc802b02e634940ae837b046900ae2d2802b0fe900860378009013a056460580c317b2134c6a383b9029e12e409e873d00c603a43bc80210cc610ec1f280eb00ca151c09d808904621f0c2d2809301820af441b40c1832607140b6409390e221ac43a82e1106100ae0f78439014600aa003c5af0c460bec389871517d61bb414d86e70c9229c46a582470ab211ec02782090d0e1b6c36e85d50d4e0304003809304a6085c11e81fb0b221d4a04ec88b0cd2031407d871305f60bfc15d82bd03de213c41b809d0fe903ee5f5829b19d2213c0a88880818b1f0c07d806f801213641e983d1019e0654287809517ee1f0c177806f02ae06142d782bb07b21fe2037c00909b2033c5fb82ef07a20f4c04a8cd9162e143c2db819501ae056c06281870f8607bc1e281a900de05d40c082fb0e2e1a441b187ec82eb298c51f84fd09fe19dc0ba8a5313e208541ba8a3280df1f0c1d58cf3066601bc0ba8513084a060c52989f1063a09620c1c18303022f1c5558b630cee09f40fc41879412061c5798d1f075633cc1d382051611061e111805500be2c045848ae7089e31ca0adc7c31b42056c0c381ef14122bcc02a805f16122c8c57341878c3202f40d4801d14c22f740c184ff178901be16480af030e01bc5b141d9944e2d7402e8b58838f1454189839482e700f40ec413f885204ec33086a90311023e2cb813e804b0bec38a86e70e261bb460a80a3004a091406c40258b2a0bec38b8691038e1c543c286330dce27d423a84710e26188410b812d19620094318853104a207f436687510b5a1602032c08f00ca05ca12dc5dd19d5033606680e484b328cc1138a56841f2dfc5cb805f1495078e0f1820e847f29042568a48843b2c9c610420f93fe281410e8a008037006c09041e383c62b8c02f8aee83c701541fa8adc83bb153468241af87a6118408f4195801212e426c80d5019e18aa07dc00909b203ec04a41479b560362089c1e30d7d040e26b8a7e813b0bbc107810308fe07745fb81470192044a01ac035013a1fd20bdc4570135027626b8bd907a6027433a85bb02f6206204ec67507f202720bdc1050d7e219201ac6750d6a05ec01a418f831e2bbc57e821515c5063e0c78031044e2b720c7caed043a2b82084c19b031e023400480d709aa069c146810881a7120c0d7407d832a12e45f382cf0ef2066c06980ab034e01f2119cb51158e0a745ef4079867201e2116c35710b9089e1aa885c84470d2c42e421d867e217210ac33d10b908161b0885c8213115c08442018b5e2232031c2e700c5077e33482fe822b12f408a40a983be02a2077c0ef001107ae0f5800883f3077c6cf41f59a3a0f5c1ed4047985e011c31e41f387a6069c046805319da041c190849283db0e4424d41a5866236840d18d6e82bb06940ae87c281eb21742198c2101e905e642e857b065e03d20bac17502f2294a007c00f071e21720e4c3c710b907161ce8ccc81cb0e34072416d832629cc1cc8a7482770e240b6885c825b165422840358cea2cac454853d025a0bc425b84d70b46109455680350cb6108467240e99816030c26c85a10972072409d80e883870cc40088013116506be245850281cb039442e414f9a8e01846054129813e0b92062c4dd018a053a03ec07d025103960d781c301ca071451c41e78b2e21220f0c5171b91077e25b800883b72c84460886a83a316542cb8874837b189c0de416f83a205ba0ebc53303f907461f3803d17e907360e68a590b7e297a0e6c5bd0b86298a000c5590001072e25881ef1159016602c85690b6a16241e041c583860d1452741c3835e03941ad8343147503961af835d01c906f631480f1008506be1a48b9106c20d2c5c941a98cd2200a0c3cb0115b2061c50441a78902315a0b6c16d04e6122438141a183d207bc3ee419396aa2d6c1cd8a76831721a4422860310dd06162d7886682ff06f40dd80a301d60f0c06c41718cd2222a0b6c27302da0d4c19d8a3a82db28bc1a38b6e816302c40f2881882cb0fa439f874a8223120c58d410986f22f3a082c1e50fe903ee230816281ef2ff43e140ef896e1c8204ac009012a115c37b885d01de186442085b7020a0cc40b8888b0cd2220467487990d2217346278ba7068e042204ac85d01de04140b8884101de059419884d902c616dc37b80950422158c0c24095908203bc0b2833109b2058c2db80f701f62ef45ce8233019e03545298cd907e6) (q (ReplayFast.packedGroup 6 0x368439f832f02ca08d45f980110026067428c82f501e208e400d8019135a16f44e640398012022c22e81bd09fe13d427d809c802b0024045845d037a12dc00a84ff09ea027200ac047065d003600087c301160024010800d08ba01ec00a8039096e00ec0238042809714d42bd4043801212dc0de845d0042029417480ef186202a42f68c011ad201ac2c38ce50276078c3a580d509e60bd412b82e5009602f402181e5031a037c47781b71195012e4eb82f712bd010e05e81e51046037c483841b12fd00ee00484b70042022c22e807b037a13fc27a867502760bd4377803b0032029417481f90bda300428c8043033a03fc071811907be031411c40438042010a01dc0090cea13fc3318021007603ac0ce80438096154c06c403b80121174010803b0b2e03a4409403b8c320bfc00e8715017a1aec0dd88b10956062a01cc01500421f0c00480010116003422e807b007604ec114821d007213d4045813b023619dc11480430cc2366c0524043811604ec35486a4807304ec004803901e2135c103865b05ae0b342ae8c01050e05ea01dc5a5002a00843e180090002022c006845d00f613cc27f8033007200ec0588a0715ca017c578403b80420024045807b014a00ac06181e280731694010802d00562834575805f15ed00ce2d280210b6e03c4016802700562c440a48200805b297c5d2805f171900563e18009011600340d684b901ee005406a84f309fe309c1f985a5059a07c4078802d043e084c01d8a5f174a2ce413d8bd0805b03c42db85a5019e00ec5a78a9904862f5a00ac00901ee12e401087c30002022c006845d00f610ec09d8229043e0874377801509ae2f64282811b0cc600cc075818d005a0724049402d800a00b4044809500e209b45608a2116ae2d4c01c8b3a8067002425c84d70a0a198c09d8bd902361bbc0108be7059a19842d58033000a083c3ba81e704de09c415b8b5e806704ec377857300de0db40e481ab006609bc2ca80ed10d900ce0e480b90b921d9c43a8d7d106d00563e18009001a0004045802108ba01ec09d821d043e03dc00a86430cee307c07883af0392219200ac7c30012003404580210002117403d813b0dde087410f80f7031a03f400a8c1f006603240368084806700243e186770b6e03c407b8001011600cc52f8a8117ae2e941518bb2806703c433b81e7004e09bc11982b701e60c7c0198874802b0a24217806c801b00043e1808b001200840d1815d01c2057c008800d0a0e031c3318dab0382010c0d680f70216047c26b82f5002a014404b811c802b002408f868909ae169402981e7004e09bc15b80f300ae0762006c01500121f0c04581a3000200840ae80e102be019c075812300c60294602828b001a014c618802b00e6063c26b80c384520874103865b1b36104c35485f280e703c40664063802a03543e1808b0012057407b810b184e1ad42d280f10076014a00ac0090f86022c0008015113607442d2800901aa05740298c05181e026a00ac7c30002005201dc021004e04cc13786230356079c6da824d0321005600485b700420bd4331804309fa13dc06a83c50116068c0ae80e102be019c00880eb0246186433b8c27014a301414582e9001a191402981b501c603d40f680df025203ec4e482971289003621286ef02f2150411a40018f86022c004802109aa115c0d1815d028604fc00a8001096e226c5e787a305ea0f4c006803b0442100c18e8062807704e40a18c7700c610cc0298495084a01cc3778211046a00ec38d801b06d608dc098400d854233cc19982350a26109401d8cbb03f2080a000c7c3011604fc00484570346050c0ae85a5000211e428383d318ee014c61c85d119e61d2c00680f114bd00063e1808b027e169400c800908ae068c0ae80150286135433b8629000212cc60281771876043c1eb849b05da037404f808109ce07d4199803d846a144c10140018f8619dc31485a5011604fc00484570346050c0ae803d000231dc0298cf3014f00345288a31044e2952006c00d170608145c3400d87ea08b45dd40018b4a1f0c045813f0006002422b81a302ba005409c84d5082200841e98bcf034e044424e80dd086602fc0078229000201e434c869718a216e40538261024205ac00680c6814f029c6b18b191682007c0eb40a796aa0c0458e40018b4a289450f8a11052e00043f38857014e18e205fcd2506ce08d201ec15d0f3610c402983d307060e1c2bc803d024d014e63b80c2802b04e40a1800908ae135404584b900a6042c1448107010a0fcc3d183d3019e169418d836b059a19dc00a8491017e198421880c2827f002422b81a30272050c09f828903a104fe004845702ba03ac0d18123027e12dc06080cc827f002422b81a300421e8c331815d01d6048c07a813d8b2e204a094c597101503ee17d8a2716c61c5c10286910b9903d607a806503ca306c0dd40f588da01d4074c1e500c903360108133011e00ac17f87130e2a2fb435d86fb03a90316094849a8187030c51e8a51042a28c2061c0c31706088c5b840c3845a017c5cd40b9944a21545aa40478a36144c2128046813b195c198861f065e004406c851b0a3202e40d681c280f70c6c63b807a812b14b42998b7a805b0014379802d145501c61f181fd0d9a1b542dc8d0100e227e450c8a370e8a2882044cac31492) (ReplayFast.packedGroup 6 0x161c05040158e560a5431f8d07005d004611a8d97197603bc019400d80121184045800f058a1cbc008869f07d20aba001c0010016095400480f704c21f0c045800f058a020c5628497180a03ac0868123002a0f4c006850708fe12dc33181630b4a03343238017195e1f0c16282910642099c1b380bf0a420a9c001801900f2289452a8a5b057e15342e986070df9006634e8d0118ca1d7415f81dd16c9005e1c383dd01c90056004808b001e125c5628da1058a301400a8c77025e1bbc02940158012022c162800f158a301424b8123003231dc07582550042163c0328015003601cc6188663002e22bc17f401b82460024178889b17620334097866306fe062200ccc7701d60084004847f098e135c0d2812f0dde014c03980050cc6005e032801505fe1c4c38a8bed0d7607544588812802b079409e4013837206fc0f284ab103d00360458009180a2b141e98ce3195e0ba46928d90801700243e180010116003c005800d00261ad404d40138002002400584d7001a1cac31f87c30ca6022c00782c5014a06b425c8013033a00bc07e825a801b002400087c301160034007c45700450036004800b09ae1f0c05281af0012000400587c3014a013425c81ad05e2135c31482c50116003410f818904ba14540078013033a0aa407e82cf07be0fcc24d80ab0729004e0c6822b0ef1003e00680090f860004052804d001619d42d282c50116020c0ae877703a2014a006c0090f860004052804d060a022c0068083066204ba006c0090f860004052804d060a12e400584d70c52022c27f809d0275002e3e18001058a022c004800d08c2117422b817b060a002c00784ff0cee04ec01b872f0469003e00580090f860004006817b08ba1184182808b02021694078800f0026297c1fa8b8c80271f0c0008009001a1174005817b02021694078800f0b6e1184182808b004e16bc0e683f5171d003e2db8bd317a216bc013400b80121f0c000800d02f61174230830508ae0b1404580210ae6087c377800b0cee03c42db8db3005a04cc01385af1752036c2568b8e801b0b140458009010612fc011815d014a12e41448309020e0fcc00b82d119c6033c050867701a5002e006855f1972002a006c57b18020784005c091059e1e1a002c0470095000600687c30002001400484570015003600680050f860024230845700020664321819b0ef2035422e8305046204ec00780a3056a085a006c0050f86002423084570002066432180f703361de406a845d060a08c409d800f064610ec15a802103ce04cc006826e801f0024331816501e1003617d87130e2a1ce43c2800f09a204ac20e81db07aa2242002c00100121f0c002807d001a0f4c06a8779184e303c63b85a504620744053400f8b2e21c2006c7c30002001400484b90a02135c283807d0462003c33b8b0d0361001600082b500121f0c010800d09aa004c1e988ab02ee2f3c331849d096e169400a800504620b1c58385f7179a0db40f289f51001001600082b50012003400983d30f8622ac3318bcf096e005400d80190b4a13540bb808d0ae6357c00780e51a4a0cb4108800480371c4c17d4005800a17044d889b514b22cd45a580790a52007c2a8801a800b2eb44c48a47131a1bcc0028b430a9601e4294801b80921a6434b8c510b7207f42ec8208803300241e98bcf096e00644558487090a069c26a86550196193c09c84330656104c2da82c704be162c286401980120f4c0b440138012003400082b50f86008400984b711362f3c3d183c501ae035406786630462089410d82c70b6e0064018801b01be0bec38987170d2200ac5458a670476173a015c24303562b4449e804280371f0c53e8a5716662ef41118ba1003608ec0158bca80631f0c01880391662294c53d8055173a006c015823b177d00e633187c301be0bec0d587130072015401d8243159e24e4021403b95222994544801b005608ec54a40398072286a018c663040a00c401d80df05f606ac389803d048627ec451804383ca1f842ec87e4807b276c4f189df003600ac11d89e8807700c41028a3f1426277400d802b04762962015c07f0c760fda00cc019005608141138259142a090c4f0402b8056286c529803984862792015c3f502690066015801915262ef41218b488057279c52b8243143900661168b89167e090c54740138012003400082b50f8600840098727179e141c24e8663002a16940458231058e003c2fb8c771a86067c06c8123017600641b682fb13ea1c4c4008bed03ca074a00ccbaf179a05545e040158012141c3318bcf093a0ad40108133011e005418187130e2a2fb435d810902fd004e004800d00021f0c06b85a5037a08c416382ed03a200640538013003600ac0a183330a26073c0b78318805713540cf8437063a31dc20184790802020404f81c680370f5c2158c77033d004e009801b00620154528401b947a08145cd4015804200aa009ca551776088c5cf40118662187c0a3400d80021f0c005c2c70149000600487c30042022c000800d07a6118427881a3002a0384005838701ca057c29c8267002201840f9824e801b00043e1808b00120084006872f002a004c07b801b1b6600f41974029964e0874349401b8016041c0ce40158042068c0ae80690051004e004808b002a00e405285a508ba1cbc0108db30662))) (q (q (ReplayFast.packedGroup 5 0x4c3318669083220fa009c1ab05fe1c4c5f586ed174620fc20c867505e2184c203883d0b561884125400d8002008400980211032003400082bb0006003e440884f08320494445400d804200040048663001e004c40c8865001a044c051877d0fe9004e0f48818801f000401080450342008440c800305fe1c4c4408beb00020aec15a884f001e00465d1888a801f00241e884b505e2184c2038cf918de054c0a580b300b1003633182ff112e1c4c2cb859517d621d45d1867510ed002e051877d1011000e01080031031001601a8008800700040f48db10d8a2fb435d87130132000c002840504ca0bfc15d86630cd220dc39888930016214a002c003000207a46d88bed0e26026436286e705fe077c13282bb000a200c3f187e700170bc40f540058cc62cac613858f01460902001c0011b622fb438981e901820bfa000c0211032002400187c308c206f422e8001096a0f445e78021000a13d400581ad01ee02dc5ed83770b2602d433b82cf059a065c0cc818d04ea03641c98d73055200a401286610df232da005c7c3001200041e8800b17b2022c00180050cc6117425a8bcf001a1fdc441887d03ca053425582ff01761c541b480d8801b098c3fa400b820a000c00487c302f600143318001096a0f445e782ff0e261c545f68beb0d76022c163800b01760364051800d12da048c0ce80eb03721fd2006cba31109002e17f871317da05346bb8884800b002400084b507a2141426b888b0f86002400084b507a22f3c44086690f86022c0048001096a0f442828689098e000c22e8461087621ec1ea832914e216bc3cb8bb514c62c44347805d00ed000e3e180090002000c07b800907a229fc0818507034e002c00680050cc6131c16381a302461fd40f28074801b00241e88111096a0344046808700b5002e08a8676800b002453f84c702060f44010800501b202ec06f85070cc6045a002c009014602b425a83d1179e040c283866300422b1416380eb0742068c0a0800500261f62002c0410d71000e0048001096a0f445e780a500120f44283810317b619da000c00100121f0c04582c5001e002c07b82550006118422e828b001a001409d821f04521bbc00880150cee0ba40fc8285064a06341574015801230c4019401188c2135c6cb82f101f20622002c00d058a002422e84610516022c06a80cf09e613fc27c80150022087c0028d970065005600484f909fe13cc06a800d058a1174230828b0116003c0a0818d026e00540ff8d20802b06f40048015006630c40778047015216140734011858a0a2c004808b001e067407f8011041a082c1d081b3002a00cc61880a90b0a) (ReplayFast.packedGroup 2 0x3400080210012001c20c86750c26101c2d5801103d207bc41287dd045e04b4409804510110046003800d06061c4c37686470006091c124804f003a18242ac803f0ef5001e00680010042001c0f48010800f001c413401186061c4c5f58010801b000415e82b5000605840108009001a0c2c057880903d2)) (q (ReplayFast.packedGroup 1 0x85c096800a8007000c006800100420014444866f02ce11b442783731031000e00188810522000c00080210022198c3348419104e07a400740118522) (ReplayFast.packedGroup 0 0x40b880070003003400080210012000c0f481ef006a1f74412866f0b2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23822 : (runProg 6 (evenMask 217) (s23822,get4 s23822 0) p23822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h39 h60 h72 h80 h84 h88 h103 h124
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u120 := (R u88 (R u84 (R u72 Z1246 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u22 := (R (R (R (R (R Z5485 u39 39) u60 60) u86 86) u103 103) u124 124)
  have u23 := (R (R (R (R (R Z5563 u39 39) u60 60) u87 87) u103 103) u124 124)
  have u32 := (R (R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103) u124 124)
  have u56 := (R (R (R (R (R Z5832 u39 39) u60 60) u103 103) u120 120) u124 124)
  have u21 := (R u29 (R u23 (R u22 Z1044 22) 23) 29)
  have u30 := (R u32 (R u29 (R u22 Z1502 22) 29) 32)
  have u31 := (R u32 (R u29 (R u23 Z1555 23) 29) 32)
  have good : Claims4 f s23822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5190 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z924 84),(R Z6784 u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,Z2180,Z3015⟩,⟨⟨(R u72 Z174 72),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1352,Z7030,Z1352,Z1352⟩,(R u109 Z2314 109),Z3319⟩,⟨⟨Z489,Z6272,Z489,Z489⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z7470 u80 80),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,(R Z2483 u80 80),Z3585⟩,⟨⟨Z582,Z6588,Z582,Z582⟩,⟨Z1861,Z7748,Z1861,Z1861⟩,(R Z2705 u21 21),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5296,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1023 84),Z6831,(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2218,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z244,Z5968,Z244,Z244⟩,⟨Z1394,Z7207,Z1394,Z1394⟩,(R u45 Z2331 45),Z3359⟩,⟨⟨Z510,(R Z6342 u80 80),Z510,Z510⟩,⟨(R Z1763 u97 97),Z7531,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2522,Z3633⟩,⟨⟨Z615,Z6652,Z615,Z615⟩,⟨Z1947,Z7783,Z1947,Z1947⟩,(R (R Z2782 u86 86) u120 120),Z4920⟩⟩,⟨⟨⟨Z87,Z5666,Z87,Z87⟩,⟨(R (R (R u22 (R Z1119 u21 21) 22) u24 24) u30 30),Z6853,(R (R (R u22 (R Z1119 u21 21) 22) u24 24) u30 30),(R (R (R u22 (R Z1119 u21 21) 22) u24 24) u30 30)⟩,Z2247,Z3207⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z6046,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u84 Z1441 84),Z7345,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2363 109),Z3456⟩,⟨⟨Z546,Z6430,Z546,Z546⟩,⟨Z1822,Z7592,Z1822,Z1822⟩,(R u113 Z2555 113),Z3730⟩,⟨⟨Z714,Z6683,Z714,Z714⟩,⟨Z1974,Z7824,Z1974,Z1974⟩,(R u56 Z2846 56),(R (R Z5030 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5786 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,Z6879,Z1307,Z1307⟩,Z2286,Z3263⟩,⟨⟨(R u65 Z434 65),Z6192,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),(R Z7446 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2435,Z3505⟩,⟨⟨Z565,Z6528,Z565,Z565⟩,⟨Z1838,Z7711,Z1838,Z1838⟩,(R u113 Z2604 113),Z3806⟩,⟨⟨Z776,Z6738,Z776,Z776⟩,Z2136,Z2942,(R (R Z5119 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5244 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z960 u17 17) u20 20),(R Z6789 u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z2185,(R Z3022 u60 60)⟩,⟨⟨(R u72 Z180 72),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1356,Z7088,Z1356,Z1356⟩,(R u109 Z2318 109),Z3324⟩,⟨⟨Z497,Z6280,Z497,Z497⟩,⟨(R Z1734 u33 33),(R Z7475 u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R Z2487 u80 80),Z3593⟩,⟨⟨Z593,Z6609,Z593,Z593⟩,⟨Z1867,Z7755,Z1867,Z1867⟩,(R u113 Z2719 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5590 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z6839,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z2225,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z269 u8 8),Z5992,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1407,Z7271,Z1407,Z1407⟩,(R u45 Z2335 45),Z3405⟩,⟨⟨Z522,Z6370,Z522,Z522⟩,⟨(R Z1789 u33 33),Z7542,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2526 49),Z3644⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6664,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1956,Z7793,Z1956,Z1956⟩,(R (R Z2786 u86 86) u120 120),Z4981⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5677 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u23 (R Z1172 u21 21) 23) u24 24) u31 31),Z6860,(R (R (R u23 (R Z1172 u21 21) 23) u24 24) u31 31),(R (R (R u23 (R Z1172 u21 21) 23) u24 24) u31 31)⟩,(R Z2265 u60 60),(R Z3233 u31 31)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z6084,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z7403 u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u45 Z2383 45),Z3465⟩,⟨⟨Z551,Z6440,Z551,Z551⟩,⟨Z1826,Z7612,Z1826,Z1826⟩,Z2575,Z3759⟩,⟨⟨(R Z720 u80 80),Z6694,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u56 Z2044 56),Z7832,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u56 (R Z2862 u24 24) 56),(R (R Z5039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5796,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1316,(R Z6936 u80 80),Z1316,Z1316⟩,(R Z2293 u124 124),(R u56 (R u32 Z3273 32) 56)⟩,⟨⟨Z455,Z6212,Z455,Z455⟩,⟨(R u93 Z1533 93),(R Z7451 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2456,Z3531⟩,⟨⟨Z570,Z6544,Z570,Z570⟩,⟨Z1848,Z7726,Z1848,Z1848⟩,(R u113 Z2614 113),Z3829⟩,⟨⟨(R u32 Z783 32),Z6743,(R u32 Z783 32),(R u32 Z783 32)⟩,Z2152,(R Z2968 u60 60),(R (R Z5157 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5279,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z988 u81 81) u87 87),Z6801,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z2189,Z3043⟩,⟨⟨(R u84 Z187 84),(R (R Z5850 u60 60) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1360,Z7138,Z1360,Z1360⟩,(R u109 Z2322 109),Z3335⟩,⟨⟨Z501,(R Z6298 u80 80),Z501,Z501⟩,⟨Z1751,(R Z7485 u80 80),Z1751,Z1751⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3613⟩,⟨⟨Z600,Z6616,Z600,Z600⟩,⟨(R u109 Z1905 109),Z7769,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 (R u22 Z2738 22) 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5622 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z6843,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,Z2235,Z3169⟩,⟨⟨(R u72 Z284 72),Z6008,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1411,(R Z7294 u80 80),Z1411,Z1411⟩,(R u45 Z2339 45),Z3422⟩,⟨⟨Z536,Z6408,Z536,Z536⟩,⟨(R (R Z1813 u97 97) u103 103),Z7548,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2531 49),Z3675⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6673,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1962,Z7810,Z1962,Z1962⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5686 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1267 29),Z6864,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2270,Z3244⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z6110 u80 80),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1486 93),(R Z7417 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2395 45),Z3491⟩,⟨⟨Z557,Z6500,Z557,Z557⟩,⟨Z1830,Z7631,Z1830,Z1830⟩,(R u49 Z2579 49),Z3765⟩,⟨⟨Z729,Z6704,Z729,Z729⟩,⟨(R u72 Z2071 72),Z7836,(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z2893,Z5046⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z5804 u60 60) u124 124),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1327,Z6951,Z1327,Z1327⟩,(R u45 Z2299 45),(R u32 Z3280 32)⟩,⟨⟨Z471,Z6220,Z471,Z471⟩,⟨(R u93 Z1592 93),(R Z7456 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2461,Z3540⟩,⟨⟨Z574,Z6556,Z574,Z574⟩,⟨Z1852,Z7736,Z1852,Z1852⟩,Z2626,Z3849⟩,⟨⟨Z790,Z6760,Z790,Z790⟩,Z2165,Z2991,(R (R Z5165 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),Z35,Z35⟩,⟨(R u84 Z1019 84),Z6810,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2199,(R Z3048 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5872 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,Z7166,Z1370,Z1370⟩,(R u109 Z2326 109),Z3352⟩,⟨⟨Z505,(R Z6324 u80 80),Z505,Z505⟩,⟨(R Z1759 u97 97),Z7496,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2511 113),Z3618⟩,⟨⟨Z607,Z6634,Z607,Z607⟩,⟨Z1936,Z7776,Z1936,Z1936⟩,(R u22 Z2754 22),Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5631 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),Z6849,(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,Z2241,(R Z3183 u30 30)⟩,⟨⟨(R Z298 u86 86),Z6020,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1416,(R Z7304 u80 80),Z1416,Z1416⟩,(R u109 Z2359 109),Z3451⟩,⟨⟨Z542,Z6423,Z542,Z542⟩,⟨Z1818,Z7560,Z1818,Z1818⟩,(R u113 Z2551 113),Z3716⟩,⟨⟨(R Z692 u30 30),Z6678,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1969,Z7817,Z1969,Z1969⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z5026 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5753 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z6874,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2277,Z3255⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z6150,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1490 93),(R Z7440 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2412 109),Z3498⟩,⟨⟨Z561,Z6516,Z561,Z561⟩,⟨Z1834,Z7701,Z1834,Z1834⟩,(R u49 Z2590 49),Z3794⟩,⟨⟨(R Z771 u80 80),Z6712,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u109 Z2116 109),Z7846,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2927 113),(R (R Z5065 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5816,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1345,Z6991,Z1345,Z1345⟩,(R u45 Z2303 45),(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z483,Z6244,Z483,Z483⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R Z7463 u80 80),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,Z2472,Z3574⟩,⟨⟨Z578,Z6580,Z578,Z578⟩,⟨Z1857,Z7742,Z1857,Z1857⟩,(R u84 Z2670 84),Z3856⟩,⟨⟨Z883,Z6771,Z883,Z883⟩,Z2174,(R Z2996 u124 124),(R (R Z5171 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5191 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z934 u81 81) u86 86),(R Z6786 u80 80),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,Z2182,Z3018⟩,⟨⟨(R u84 Z175 84),(R (R Z5826 u39 39) u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1353,(R Z7075 u80 80),Z1353,Z1353⟩,(R u109 Z2315 109),Z3320⟩,⟨⟨Z491,Z6274,Z491,Z491⟩,⟨(R u32 (R (R Z1632 u24 24) u30 30) 32),(R Z7472 u80 80),(R u32 (R (R Z1632 u24 24) u30 30) 32),(R u32 (R (R Z1632 u24 24) u30 30) 32)⟩,(R Z2484 u80 80),Z3586⟩,⟨⟨Z583,Z6592,Z583,Z583⟩,⟨Z1862,Z7749,Z1862,Z1862⟩,(R u113 Z2708 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5300 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1024 84),Z6832,(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2220,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z247,Z5979,Z247,Z247⟩,⟨Z1395,Z7240,Z1395,Z1395⟩,(R u45 Z2332 45),Z3373⟩,⟨⟨Z512,(R Z6343 u80 80),Z512,Z512⟩,⟨Z1765,Z7539,Z1765,Z1765⟩,(R u49 Z2523 49),Z3639⟩,⟨⟨(R Z616 u80 80),Z6654,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1948,Z7789,Z1948,Z1948⟩,(R (R Z2783 u86 86) u120 120),Z4925⟩⟩,⟨⟨⟨Z88,(R (R Z5669 u60 60) u124 124),Z88,Z88⟩,⟨(R u23 Z1167 23),Z6856,(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2249,Z3208⟩,⟨⟨(R u72 Z328 72),Z6062,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1442,Z7374,Z1442,Z1442⟩,(R u109 Z2364 109),Z3460⟩,⟨⟨Z547,Z6432,Z547,Z547⟩,⟨Z1823,Z7607,Z1823,Z1823⟩,(R u113 Z2556 113),Z3732⟩,⟨⟨Z715,Z6684,Z715,Z715⟩,⟨Z1976,Z7825,Z1976,Z1976⟩,(R u56 Z2851 56),(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5790 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1309,Z6880,Z1309,Z1309⟩,Z2290,Z3264⟩,⟨⟨(R u65 Z440 65),Z6200,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),(R Z7447 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2442,Z3506⟩,⟨⟨Z567,Z6532,Z567,Z567⟩,⟨Z1845,Z7714,Z1845,Z1845⟩,(R u113 Z2605 113),Z3823⟩,⟨⟨Z778,Z6739,Z778,Z778⟩,Z2138,Z2946,(R (R Z5124 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5249,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),(R Z6791 u80 80),(R u84 Z970 84),(R u84 Z970 84)⟩,Z2186,(R Z3023 u60 60)⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1357,Z7089,Z1357,Z1357⟩,(R u109 Z2319 109),Z3325⟩,⟨⟨Z498,Z6284,Z498,Z498⟩,⟨(R Z1735 u33 33),(R Z7477 u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2490 49),Z3594⟩,⟨⟨Z594,Z6610,Z594,Z594⟩,⟨Z1868,Z7761,Z1868,Z1868⟩,(R u113 Z2720 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5592,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1030 84),Z6840,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2230,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z275 72),Z5996,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1408,Z7274,Z1408,Z1408⟩,(R u45 Z2336 45),Z3413⟩,⟨⟨Z531,Z6372,Z531,Z531⟩,⟨Z1799,Z7543,Z1799,Z1799⟩,(R u49 Z2528 49),Z3645⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6668,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1957,Z7797,Z1957,Z1957⟩,Z2787,(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5678,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,Z6861,Z1254,Z1254⟩,(R Z2266 u60 60),(R Z3234 u31 31)⟩,⟨⟨(R u72 Z383 72),Z6086,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R (R u29 (R Z1483 u21 21) 29) u30 30) u31 31),(R Z7404 u80 80),(R (R (R u29 (R Z1483 u21 21) 29) u30 30) u31 31),(R (R (R u29 (R Z1483 u21 21) 29) u30 30) u31 31)⟩,(R u45 Z2385 45),Z3471⟩,⟨⟨Z554,Z6444,Z554,Z554⟩,⟨Z1827,Z7623,Z1827,Z1827⟩,(R u49 Z2576 49),Z3762⟩,⟨⟨(R Z721 u80 80),Z6696,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u56 Z2047 56),Z7833,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u56 (R Z2864 u24 24) 56),Z5040⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5799 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R Z6938 u80 80),Z1321,Z1321⟩,(R Z2294 u124 124),(R u32 Z3274 32)⟩,⟨⟨Z459,Z6214,Z459,Z459⟩,⟨(R u93 Z1536 93),(R Z7452 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2458,Z3533⟩,⟨⟨Z571,Z6548,Z571,Z571⟩,⟨Z1849,Z7733,Z1849,Z1849⟩,(R u113 Z2615 113),Z3830⟩,⟨⟨Z784,(R Z6749 u80 80),Z784,Z784⟩,Z2156,(R Z2970 u60 60),Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5282 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z6802,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z2191,Z3044⟩,⟨⟨(R u1 Z195 1),(R (R Z5851 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,Z7152,Z1362,Z1362⟩,(R u109 Z2323 109),Z3337⟩,⟨⟨Z502,(R Z6312 u80 80),Z502,Z502⟩,⟨Z1755,(R Z7486 u80 80),Z1755,Z1755⟩,(R u113 Z2506 113),Z3614⟩,⟨⟨Z601,Z6620,Z601,Z601⟩,⟨(R u109 Z1906 109),Z7770,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u22 Z2743 22),Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5623,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z6844,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,Z2236,(R Z3180 u30 30)⟩,⟨⟨(R u72 Z286 72),Z6010,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1412,(R Z7297 u80 80),Z1412,Z1412⟩,(R u109 Z2356 109),Z3427⟩,⟨⟨Z537,Z6412,Z537,Z537⟩,⟨(R (R Z1814 u97 97) u103 103),Z7553,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2532 49),Z3677⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6674,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1963,Z7811,Z1963,Z1963⟩,(R (R Z2835 u87 87) u120 120),(R (R Z5013 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5690 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1278 u17 17),Z6865,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2272,Z3245⟩,⟨⟨(R u72 Z392 72),Z6140,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1487 93),(R Z7421 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2398 45),Z3493⟩,⟨⟨Z558,Z6508,Z558,Z558⟩,⟨Z1831,Z7689,Z1831,Z1831⟩,(R u49 Z2587 49),Z3767⟩,⟨⟨(R Z745 u31 31),Z6705,(R Z745 u31 31),(R Z745 u31 31)⟩,⟨(R u72 Z2074 72),Z7839,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u49 Z2895 49),(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5805,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1330 u30 30),Z6982,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u45 Z2300 45),(R u56 (R u32 Z3284 32) 56)⟩,⟨⟨Z472,Z6224,Z472,Z472⟩,⟨(R u93 Z1595 93),(R Z7457 u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2466,Z3542⟩,⟨⟨Z575,Z6564,Z575,Z575⟩,⟨Z1853,Z7737,Z1853,Z1853⟩,Z2628,Z3850⟩,⟨⟨(R u32 Z793 32),(R Z6764 u80 80),(R u32 Z793 32),(R u32 Z793 32)⟩,Z2171,(R Z2993 u124 124),(R (R Z5166 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5290 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z6811,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z2209,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z232 65),Z5935,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,(R Z7191 u80 80),Z1375,Z1375⟩,(R u109 Z2328 109),Z3353⟩,⟨⟨Z506,(R Z6330 u80 80),Z506,Z506⟩,⟨(R Z1760 u97 97),Z7514,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2512 113),Z3619⟩,⟨⟨Z611,Z6636,Z611,Z611⟩,⟨Z1937,Z7777,Z1937,Z1937⟩,Z2768,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5640 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1114 22),Z6850,(R u22 Z1114 22),(R u22 Z1114 22)⟩,Z2242,Z3195⟩,⟨⟨Z300,Z6024,Z300,Z300⟩,⟨(R u32 Z1419 32),(R Z7305 u80 80),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u109 Z2360 109),Z3452⟩,⟨⟨Z543,Z6424,Z543,Z543⟩,⟨Z1819,Z7580,Z1819,Z1819⟩,(R u113 Z2552 113),Z3719⟩,⟨⟨(R Z694 u30 30),Z6680,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1971,Z7818,Z1971,Z1971⟩,(R (R Z2839 u87 87) u103 103),Z5027⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5758 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z6875,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2279,Z3258⟩,⟨⟨Z406,Z6168,Z406,Z406⟩,⟨(R u93 Z1491 93),(R Z7442 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2420 109),Z3500⟩,⟨⟨Z562,Z6520,Z562,Z562⟩,⟨Z1835,Z7707,Z1835,Z1835⟩,(R u49 Z2591 49),Z3797⟩,⟨⟨(R Z772 u80 80),Z6713,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u109 Z2121 109),Z7848,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2928 113),Z5066⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1347,Z7018,Z1347,Z1347⟩,(R u45 Z2305 45),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z485,Z6252,Z485,Z485⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R Z7466 u80 80),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32)⟩,Z2473,Z3575⟩,⟨⟨Z579,Z6582,Z579,Z579⟩,⟨Z1858,Z7743,Z1858,Z1858⟩,(R (R Z2675 u120 120) u124 124),Z3857⟩,⟨⟨(R u22 Z901 22),(R Z6780 u80 80),(R u22 Z901 22),(R u22 Z901 22)⟩,Z2176,Z2997,(R (R Z5175 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5192,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R Z6787 u80 80),Z936,Z936⟩,Z2183,(R Z3020 u60 60)⟩,⟨⟨Z176,(R (R Z5827 u39 39) u103 103),Z176,Z176⟩,⟨Z1354,(R Z7080 u80 80),Z1354,Z1354⟩,(R u109 Z2316 109),Z3321⟩,⟨⟨Z492,Z6276,Z492,Z492⟩,⟨Z1712,(R Z7473 u80 80),Z1712,Z1712⟩,(R Z2485 u80 80),Z3589⟩,⟨⟨Z584,Z6596,Z584,Z584⟩,⟨Z1865,Z7750,Z1865,Z1865⟩,(R u113 Z2713 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5310 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z6834,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z2223,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u22 Z266 22),Z5980,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1396,Z7241,Z1396,Z1396⟩,(R u45 Z2333 45),Z3375⟩,⟨⟨Z518,(R Z6344 u80 80),Z518,Z518⟩,⟨(R (R Z1787 u33 33) u39 39),Z7540,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u49 Z2524 49),Z3641⟩,⟨⟨(R Z617 u80 80),Z6656,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1950,Z7790,Z1950,Z1950⟩,(R (R Z2784 u86 86) u120 120),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5673,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R u23 (R Z1169 u21 21) 23) u24 24) u31 31),Z6857,(R (R (R u23 (R Z1169 u21 21) 23) u24 24) u31 31),(R (R (R u23 (R Z1169 u21 21) 23) u24 24) u31 31)⟩,Z2253,Z3209⟩,⟨⟨(R u72 Z331 72),Z6080,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u84 Z1447 84),Z7390,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2365 109),Z3462⟩,⟨⟨Z548,Z6434,Z548,Z548⟩,⟨Z1824,Z7609,Z1824,Z1824⟩,(R u113 Z2557 113),Z3756⟩,⟨⟨(R Z718 u80 80),Z6688,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z2030,Z7828,Z2030,Z2030⟩,(R u56 Z2852 56),(R (R Z5034 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1311,Z6894,Z1311,Z1311⟩,(R Z2291 u124 124),(R u32 Z3268 32)⟩,⟨⟨(R u65 Z441 65),Z6204,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),(R Z7448 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2453,Z3527⟩,⟨⟨Z568,Z6536,Z568,Z568⟩,⟨Z1846,Z7718,Z1846,Z1846⟩,(R u113 Z2612 113),Z3826⟩,⟨⟨(R u32 Z780 32),Z6741,(R u32 Z780 32),(R u32 Z780 32)⟩,Z2150,Z2953,(R (R Z5130 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5255 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),(R Z6792 u80 80),(R u84 Z971 84),(R u84 Z971 84)⟩,Z2187,(R Z3024 u60 60)⟩,⟨⟨(R u72 Z185 72),(R (R Z5837 u39 39) u103 103),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1358,Z7130,Z1358,Z1358⟩,(R u109 Z2320 109),Z3328⟩,⟨⟨Z499,Z6288,Z499,Z499⟩,⟨(R Z1736 u33 33),(R Z7481 u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2492 49),Z3595⟩,⟨⟨Z595,Z6611,Z595,Z595⟩,⟨Z1869,Z7762,Z1869,Z1869⟩,(R u113 Z2726 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5595 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1031 84),Z6841,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2231,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z277 72),Z6000,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1409,Z7285,Z1409,Z1409⟩,(R u45 Z2337 45),Z3417⟩,⟨⟨Z533,Z6382,Z533,Z533⟩,⟨Z1800,Z7544,Z1800,Z1800⟩,(R u49 Z2529 49),Z3649⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6670,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1960,Z7808,Z1960,Z1960⟩,(R u56 (R u23 Z2791 23) 56),Z4992⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5680 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),Z6862,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2267 u60 60),(R Z3235 u31 31)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z6092,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1484 93),(R Z7409 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3488⟩,⟨⟨Z555,Z6448,Z555,Z555⟩,⟨Z1828,Z7625,Z1828,Z1828⟩,(R u49 Z2577 49),Z3763⟩,⟨⟨Z722,Z6698,Z722,Z722⟩,⟨(R (R Z2052 u8 8) u39 39),Z7834,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u56 (R Z2865 u24 24) 56),Z5041⟩⟩,⟨⟨⟨Z139,Z5800,Z139,Z139⟩,⟨Z1322,(R Z6941 u80 80),Z1322,Z1322⟩,(R u45 Z2297 45),(R u56 Z3278 56)⟩,⟨⟨Z460,Z6216,Z460,Z460⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z7454 u80 80),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,Z2459,Z3536⟩,⟨⟨Z572,Z6550,Z572,Z572⟩,⟨Z1850,Z7734,Z1850,Z1850⟩,(R u113 Z2616 113),Z3843⟩,⟨⟨(R u32 Z787 32),Z6753,(R u32 Z787 32),(R u32 Z787 32)⟩,Z2158,Z2979,(R (R Z5162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5283,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),Z6808,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2197,(R Z3046 u124 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z5866 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,Z7153,Z1368,Z1368⟩,(R u109 Z2324 109),Z3339⟩,⟨⟨Z503,(R Z6316 u80 80),Z503,Z503⟩,⟨Z1756,(R Z7488 u80 80),Z1756,Z1756⟩,(R u113 Z2507 113),Z3615⟩,⟨⟨Z605,Z6628,Z605,Z605⟩,⟨(R (R Z1920 u97 97) u103 103),Z7773,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u56 (R u22 Z2749 22) 56),Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5625 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1039 84),Z6845,(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2237,(R Z3181 u30 30)⟩,⟨⟨(R u72 Z288 72),Z6012,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1413,(R Z7299 u80 80),Z1413,Z1413⟩,(R u109 Z2357 109),Z3428⟩,⟨⟨Z539,Z6416,Z539,Z539⟩,⟨(R Z1815 u97 97),Z7557,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2549 113),Z3689⟩,⟨⟨Z671,Z6675,Z671,Z671⟩,⟨Z1966,Z7814,Z1966,Z1966⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5696,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z6869,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2273,Z3246⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z6144,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1488 93),(R Z7436 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2409 109),Z3495⟩,⟨⟨Z559,Z6512,Z559,Z559⟩,⟨Z1832,Z7692,Z1832,Z1832⟩,(R u49 Z2588 49),Z3774⟩,⟨⟨(R Z747 u31 31),Z6708,(R Z747 u31 31),(R Z747 u31 31)⟩,⟨(R u45 Z2084 45),Z7844,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u49 Z2908 49),(R (R Z5055 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5814 u60 60) u124 124),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1341,Z6984,Z1341,Z1341⟩,(R u45 Z2301 45),Z3293⟩,⟨⟨Z475,Z6228,Z475,Z475⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z7459 u80 80),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,Z2467,Z3555⟩,⟨⟨Z576,Z6568,Z576,Z576⟩,⟨Z1855,Z7738,Z1855,Z1855⟩,(R (R Z2652 u20 20) u60 60),Z3854⟩,⟨⟨(R u32 Z796 32),Z6766,(R u32 Z796 32),(R u32 Z796 32)⟩,Z2172,(R Z2994 u124 124),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5291 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z6812,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z2211,(R Z3050 u124 124)⟩,⟨⟨(R u65 Z233 65),Z5960,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,(R Z7195 u80 80),Z1380,Z1380⟩,Z2329,Z3355⟩,⟨⟨Z507,(R Z6334 u80 80),Z507,Z507⟩,⟨(R Z1761 u97 97),Z7517,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2515 113),Z3620⟩,⟨⟨(R Z612 u80 80),Z6640,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1940,Z7778,Z1940,Z1940⟩,Z2777,(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5650 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u22 (R Z1116 u21 21) 22) u24 24) u30 30),Z6851,(R (R (R u22 (R Z1116 u21 21) 22) u24 24) u30 30),(R (R (R u22 (R Z1116 u21 21) 22) u24 24) u30 30)⟩,Z2243,Z3205⟩,⟨⟨(R u23 Z314 23),Z6028,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u32 Z1425 32),Z7312,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u109 Z2361 109),Z3454⟩,⟨⟨Z544,Z6427,Z544,Z544⟩,⟨Z1820,Z7590,Z1820,Z1820⟩,(R u113 Z2553 113),Z3726⟩,⟨⟨(R Z695 u30 30),Z6681,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1972,Z7819,Z1972,Z1972⟩,(R u56 Z2841 56),Z5028⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z6876,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2281,Z3260⟩,⟨⟨(R u1 Z408 1),Z6172,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1492 93),(R Z7444 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2421 109),Z3501⟩,⟨⟨Z563,Z6524,Z563,Z563⟩,⟨Z1836,Z7708,Z1836,Z1836⟩,(R u113 Z2602 113),Z3799⟩,⟨⟨(R Z773 u80 80),Z6727,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u109 Z2122 109),Z7851,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2933 113),(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5821 u39 39) u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1349,Z7023,Z1349,Z1349⟩,(R u45 Z2308 45),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z486,Z6256,Z486,Z486⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),(R Z7468 u80 80),(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,Z2475,Z3581⟩,⟨⟨Z580,Z6584,Z580,Z580⟩,⟨Z1859,Z7745,Z1859,Z1859⟩,Z2681,Z3861⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6782 u80 80),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z2177,(R Z2998 u124 124),Z5176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5239 u39 39) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u23 Z954 23),(R Z6788 u80 80),(R u23 Z954 23),(R u23 Z954 23)⟩,Z2184,(R Z3021 u60 60)⟩,⟨⟨(R u72 Z178 72),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1355,Z7087,Z1355,Z1355⟩,(R u109 Z2317 109),Z3323⟩,⟨⟨Z496,Z6278,Z496,Z496⟩,⟨Z1723,(R Z7474 u80 80),Z1723,Z1723⟩,(R Z2486 u80 80),Z3591⟩,⟨⟨Z585,Z6600,Z585,Z585⟩,⟨Z1866,Z7754,Z1866,Z1866⟩,(R u113 Z2714 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5311 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z6835,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,Z2224,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u22 Z267 22),Z5988,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1406,Z7267,Z1406,Z1406⟩,(R u45 Z2334 45),Z3385⟩,⟨⟨Z519,(R Z6348 u80 80),Z519,Z519⟩,⟨(R (R Z1788 u33 33) u39 39),Z7541,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u49 Z2525 49),Z3642⟩,⟨⟨Z618,Z6660,Z618,Z618⟩,⟨Z1951,Z7792,Z1951,Z1951⟩,(R Z2785 u86 86),Z4935⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5674,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u23 (R Z1170 u21 21) 23) u24 24) u31 31),Z6858,(R (R (R u23 (R Z1170 u21 21) 23) u24 24) u31 31),(R (R (R u23 (R Z1170 u21 21) 23) u24 24) u31 31)⟩,Z2255,Z3211⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z6082,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u84 Z1453 84),Z7396,(R u84 Z1453 84),(R u84 Z1453 84)⟩,Z2382,Z3463⟩,⟨⟨Z550,Z6436,Z550,Z550⟩,⟨Z1825,Z7611,Z1825,Z1825⟩,(R u113 Z2558 113),Z3758⟩,⟨⟨(R Z719 u80 80),Z6692,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u56 Z2042 56),Z7829,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u56 Z2857 56),(R (R Z5035 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5795 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1315,Z6895,Z1315,Z1315⟩,(R Z2292 u124 124),(R u56 Z3272 56)⟩,⟨⟨(R u65 Z447 65),Z6208,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1532 93),(R Z7449 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2454,Z3528⟩,⟨⟨Z569,Z6540,Z569,Z569⟩,⟨Z1847,Z7725,Z1847,Z1847⟩,(R u113 Z2613 113),Z3827⟩,⟨⟨Z781,Z6742,Z781,Z781⟩,Z2151,Z2965,(R (R Z5135 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5274 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z972 84),Z6798,(R u84 Z972 84),(R u84 Z972 84)⟩,Z2188,Z3038⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z5840 u60 60) u124 124),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1359,Z7131,Z1359,Z1359⟩,(R u109 Z2321 109),Z3333⟩,⟨⟨Z500,Z6292,Z500,Z500⟩,⟨Z1749,(R Z7484 u80 80),Z1749,Z1749⟩,(R u49 Z2496 49),Z3596⟩,⟨⟨Z599,Z6612,Z599,Z599⟩,⟨Z1870,Z7765,Z1870,Z1870⟩,Z2734,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5614 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z6842,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,Z2233,Z3158⟩,⟨⟨Z282,Z6004,Z282,Z282⟩,⟨Z1410,(R Z7293 u80 80),Z1410,Z1410⟩,(R u45 Z2338 45),Z3420⟩,⟨⟨Z534,Z6400,Z534,Z534⟩,⟨(R (R Z1812 u97 97) u103 103),Z7545,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2530 49),Z3651⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6672,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1961,Z7809,Z1961,Z1961⟩,(R u56 (R u23 Z2796 23) 56),(R (R Z4994 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1266 29),Z6863,(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2269,Z3242⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z6100,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1485 93),(R Z7416 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2394 45),Z3489⟩,⟨⟨Z556,Z6496,Z556,Z556⟩,⟨Z1829,Z7626,Z1829,Z1829⟩,(R u49 Z2578 49),Z3764⟩,⟨⟨Z724,Z6700,Z724,Z724⟩,⟨(R u72 Z2069 72),Z7835,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u56 (R Z2866 u24 24) 56),(R (R Z5044 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z5801,Z141,Z141⟩,⟨Z1323,(R Z6944 u80 80),Z1323,Z1323⟩,(R u45 Z2298 45),(R u56 (R u32 Z3279 32) 56)⟩,⟨⟨Z470,Z6218,Z470,Z470⟩,⟨(R u93 Z1591 93),(R Z7455 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2460,Z3538⟩,⟨⟨Z573,Z6552,Z573,Z573⟩,⟨Z1851,Z7735,Z1851,Z1851⟩,(R u113 Z2617 113),Z3847⟩,⟨⟨(R u32 Z789 32),Z6757,(R u32 Z789 32),(R u32 Z789 32)⟩,Z2159,Z2990,Z5163⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5285 u39 39) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1018 84),Z6809,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2198,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z5867 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,Z7165,Z1369,Z1369⟩,(R u109 Z2325 109),Z3351⟩,⟨⟨Z504,(R Z6322 u80 80),Z504,Z504⟩,⟨Z1757,Z7493,Z1757,Z1757⟩,(R u113 Z2508 113),Z3617⟩,⟨⟨Z606,Z6632,Z606,Z606⟩,⟨Z1924,Z7774,Z1924,Z1924⟩,(R u56 (R u22 Z2750 22) 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),Z6848,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2238,(R Z3182 u30 30)⟩,⟨⟨Z291,Z6016,Z291,Z291⟩,⟨(R u32 Z1414 32),(R Z7300 u80 80),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u109 Z2358 109),Z3430⟩,⟨⟨Z541,Z6420,Z541,Z541⟩,⟨(R (R Z1817 u97 97) u103 103),Z7559,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨Z682,Z6676,Z682,Z682⟩,⟨Z1967,Z7816,Z1967,Z1967⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z5021 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5705 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z6870,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2275,Z3254⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z6148,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1489 93),(R Z7437 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2411 109),Z3496⟩,⟨⟨Z560,Z6514,Z560,Z560⟩,⟨Z1833,Z7697,Z1833,Z1833⟩,(R u49 Z2589 49),Z3793⟩,⟨⟨(R Z748 u31 31),Z6710,(R Z748 u31 31),(R Z748 u31 31)⟩,⟨(R u109 Z2110 109),Z7845,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2921 113),Z5056⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5815 u60 60) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1343,Z6987,Z1343,Z1343⟩,(R u45 Z2302 45),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z478,Z6232,Z478,Z478⟩,⟨(R u32 Z1625 32),(R Z7460 u80 80),(R u32 Z1625 32),(R u32 Z1625 32)⟩,Z2469,Z3566⟩,⟨⟨Z577,Z6576,Z577,Z577⟩,⟨Z1856,Z7741,Z1856,Z1856⟩,(R u84 Z2664 84),Z3855⟩,⟨⟨(R Z799 u8 8),Z6770,(R Z799 u8 8),(R Z799 u8 8)⟩,Z2173,(R Z2995 u124 124),(R (R Z5170 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5295 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z6813,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z2217,Z3051⟩,⟨⟨(R u65 Z239 65),Z5964,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1383 u31 31),(R Z7200 u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u45 Z2330 45),Z3357⟩,⟨⟨Z509,(R Z6341 u80 80),Z509,Z509⟩,⟨(R Z1762 u97 97),Z7523,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3632⟩,⟨⟨(R Z613 u80 80),Z6648,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1943,Z7782,Z1943,Z1943⟩,(R Z2781 u120 120),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5651 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u22 (R Z1117 u21 21) 22) u24 24) u30 30),Z6852,(R (R (R u22 (R Z1117 u21 21) 22) u24 24) u30 30),(R (R (R u22 (R Z1117 u21 21) 22) u24 24) u30 30)⟩,Z2246,Z3206⟩,⟨⟨(R u23 Z317 23),Z6036,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R Z1437 u20 20) u60 60),Z7323,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2362 109),Z3455⟩,⟨⟨Z545,Z6428,Z545,Z545⟩,⟨Z1821,Z7591,Z1821,Z1821⟩,(R u113 Z2554 113),Z3729⟩,⟨⟨(R Z696 u30 30),Z6682,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1973,Z7823,Z1973,Z1973⟩,(R u56 Z2845 56),(R (R Z5029 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5776 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1304 u81 81),Z6877,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2283,Z3261⟩,⟨⟨Z429,Z6184,Z429,Z429⟩,⟨(R u93 Z1494 93),(R Z7445 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2424 109),Z3503⟩,⟨⟨Z564,Z6526,Z564,Z564⟩,⟨Z1837,Z7709,Z1837,Z1837⟩,(R u113 Z2603 113),Z3800⟩,⟨⟨(R Z774 u80 80),Z6734,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z2133 u97 97),Z7852,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2934 113),Z5071⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z5822 u39 39) u103 103),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1350,Z7029,Z1350,Z1350⟩,(R u109 Z2313 109),Z3318⟩,⟨⟨Z488,Z6260,Z488,Z488⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R Z7469 u80 80),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,Z2478,Z3582⟩,⟨⟨Z581,Z6586,Z581,Z581⟩,⟨Z1860,Z7746,Z1860,Z1860⟩,(R u49 Z2682 49),Z3866⟩,⟨⟨(R u84 Z923 84),(R Z6783 u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,Z2178,Z2999,(R (R Z5180 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23822 ok23822)
