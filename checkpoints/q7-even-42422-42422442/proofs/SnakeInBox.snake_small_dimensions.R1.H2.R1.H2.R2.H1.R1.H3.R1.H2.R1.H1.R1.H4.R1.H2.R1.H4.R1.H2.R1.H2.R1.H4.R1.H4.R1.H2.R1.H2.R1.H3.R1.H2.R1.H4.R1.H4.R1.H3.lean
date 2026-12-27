import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s42172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 1130531062973005892) (lf 57349)) (node (lf 95119232770189) (lf 954863182198366262) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 9371765731446508404766) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429645) (lf 8265096207105371308084) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7453250302387237781643) (lf 98966985793588) (lf 936826793187459080) (lf 7453250302387237781643)) (node (lf 31339772796951) (lf 117658683621454) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416787) (lf 9297969753449839362088) (lf 16443416787) (lf 16443416787)) (node (lf 16309182643) (lf 9298122889031309770816) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650327059) (lf 954852741804097566) (lf 7674737324360576057356) (lf 30238650327059)) (node (lf 12953559221) (lf 9371702679952213475356) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 9297969755648862617644) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 10402332680) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412490009117514285188) (lf 1144008874291871788) (lf 891820483057057848) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 1008892084881047580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 7527136368864564609070) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 137999715434516) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3408225) (lf 1130534361642156102) (lf 1204363)) (node (lf 96218744414351) (lf 918839882200670272) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 7822338308443889827870) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 9371810780636921724982) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 878301993364799516) (lf 108856349229064) (lf 112711552966797)) (node (lf 1107989974220161190) (lf 1135023665269669972) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967038151) (lf 9371810772940340330536) (lf 14967038151) (lf 14967038151)) (node (lf 139104664330421) (lf 9371954905720602493000) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478020865789331144716) (lf 783718705078321192) (lf 7674737325460087685134) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 7379481341585722294300) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 8265006130714777223212) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 135250333057032) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875298439) (lf 107214061289518) (lf 140753058463800) (lf 127005875298439)) (node (lf 57729259987013) (lf 7084306415907579953182) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 9371864819434403758126) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 138004682096662) (lf 3260711) (lf 3260711)))) (node (node (node (lf 78582687194285503361908741) (lf 3195245) (lf 140754334384208) (lf 78582687194285503361908741)) (node (lf 368681) (lf 1135014321366990912) (lf 368681) (lf 368681)) (node (lf 5436465225) (lf 9298167906335885885470) (lf 5436465225) (lf 5436465225)) (node (lf 13503584176538450182190) (lf 1144014369366589494) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 96217938911371) (lf 963856087936163868) (lf 1107994367903711240) (lf 96217938911371)) (node (lf 516147) (lf 1144037461594194016) (lf 516147) (lf 516147)) (node (lf 761939) (lf 1008898681950814248) (lf 761939) (lf 761939)) (node (lf 69826975162455) (lf 9372081008709192351820) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1581215) (lf 1008913530189774888) (lf 140751447654422) (lf 1581215)) (node (lf 1581121) (lf 9297969746852769595420) (lf 1581121) (lf 1581121)) (node (lf 193520556818512) (lf 963864884029276204) (lf 193520556818512) (lf 193520556818512)) (node (lf 17249050817) (lf 1130512367516958732) (lf 17249050817) (lf 17249050817))) (node (node (lf 3825541157) (lf 864790095440904244) (lf 1153055658179723332) (lf 3825541157)) (node (lf 128107132035271) (lf 8264916051025648255006) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 7084369478396991160372) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 1130537657895387172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 140754334629998) (lf 11208351879)) (node (lf 31339638464533) (lf 112155421147203) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 6715398561528040243240) (lf 14430150867) (lf 14430150867)) (node (lf 17248919785) (lf 918839882334961728) (lf 17248919785) (lf 17248919785))) (node (node (lf 663565) (lf 878297595452440606) (lf 1152999579327774732) (lf 663565)) (node (lf 2056371) (lf 7895918118056491204636) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 7379481350381815316524) (lf 1728715) (lf 1728715)) (node (lf 7986913385) (lf 85221681618958) (lf 7986913385) (lf 7986913385))) (node (node (lf 29140078370853) (lf 900814488306475052) (lf 8707800041680603316260) (lf 29140078370853)) (node (lf 46734143692805) (lf 9298023790048298139676) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 810743595673223214) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 137998239203342) (lf 3547567) (lf 3547567))) (node (node (lf 3154485291) (lf 1008905283517022260) (lf 1153055658985029712) (lf 3154485291)) (node (lf 44535388921925) (lf 7379508364282998194206) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241481) (lf 9371810779537410097204) (lf 15638241481) (lf 15638241481)) (node (lf 3342661) (lf 140754334040102) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 1130537660042870852) (lf 286739)) (node (lf 1062952877763674276) (lf 963877534855512118) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 7822284265248361283614) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590604) (lf 9298122882434240004148) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 24740957888523) (lf 774708756574732316) (lf 90163711868936) (lf 24740957888523)) (node (lf 65424767508503) (lf 123158389325902) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 819747496393097256) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679221) (lf 9372081002112122585152) (lf 7852679221) (lf 7852679221))) (node (node (lf 10256632915856606773254) (lf 963877533244899358) (lf 1153035863212032012) (lf 10256632915856606773254)) (node (lf 12685058221) (lf 7084324429206577840156) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 7527091331768779194412) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 108862053597192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811084653856798556166) (lf 878300895061114926) (lf 140750642249784) (lf 88859811084653856798556166)) (node (lf 47834057990151) (lf 9298113862040845713436) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 8265006131814288850990) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 138002668584980) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 140750777180230) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 107215269249088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61029271330887) (lf 9371864810638310735902) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906480301) (lf 8265042165009354391606) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828892453707914) (lf 878307490923020316) (lf 135247849521160) (lf 918828892453707914)) (node (lf 35737953558569) (lf 1144030862041055299) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 7896107275837910876200) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135041812513849524) (lf 1008918473160114252) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663780156267462668) (lf 864783498371137576) (lf 1153055654555844622) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 7895990175650529263644) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 900814488709169196) (lf 8523603999) (lf 8523603999)) (node (lf 141304358887647) (lf 17181925384) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8486322021408760414342) (lf 1008901984982138926) (lf 140753863868472) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 8264898036627138740254) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1135002771931119662) (lf 7449944167) (lf 7449944167)) (node (lf 3326251) (lf 137999715598372) (lf 3326251) (lf 3326251)))) (node (node (node (lf 107763146522757) (lf 3162479) (lf 1108013062084804712) (lf 107763146522757)) (node (lf 1466419) (lf 918844288233209928) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 6641602578033813061672) (lf 6510223437) (lf 6510223437)) (node (lf 17114718439) (lf 8265105215404137693238) (lf 17114718439) (lf 17114718439))) (node (node (lf 95667109314694) (lf 1008913529384468508) (lf 1098992666072973320) (lf 95667109314694)) (node (lf 94905178124558540946620442) (lf 1144052852273938499) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778267) (lf 8265096200508301541416) (lf 778267) (lf 778267)) (node (lf 140204310421687) (lf 1135024762163740750) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843393) (lf 1144006675268616232) (lf 747687701855387684) (lf 1843393)) (node (lf 17248559293) (lf 7527091322972686172188) (lf 17248559293) (lf 17248559293)) (node (lf 15101305041) (lf 8265096202707324796972) (lf 15101305041) (lf 15101305041)) (node (lf 3187075) (lf 1130533258238197772) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999397) (lf 900818886352986164) (lf 9076734941847163109446) (lf 57728185999397)) (node (lf 15638077641) (lf 6715398556030482104350) (lf 15638077641) (lf 15638077641)) (node (lf 16040911015) (lf 7822239241346715402292) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 1130511269750145062) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899020805) (lf 3416479) (lf 140754334695542) (lf 4899020805)) (node (lf 93089501971846011145191444) (lf 963882476215304259) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 7822203205952626606120) (lf 14430134419) (lf 14430134419)) (node (lf 140753462198504) (lf 9298077853035035983936) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 7674584201973245181964) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 6346436651858344083484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 7895990184446622285868) (lf 1663131) (lf 1663131)) (node (lf 206716105818216) (lf 137998104625160) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 88255274414891845003001860) (lf 107213927071788) (lf 1153035864822644772) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 7822320292945868685340) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 9297969756748374245422) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 1130512367651176462) (lf 3293449) (lf 3293449))) (node (node (lf 15772000427) (lf 1135006070465912884) (lf 1153056760107286632) (lf 15772000427)) (node (lf 44535388872717) (lf 7896017198347805163550) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 9298059832039456702516) (lf 7449976939) (lf 7449976939)) (node (lf 3293511) (lf 127553751547960) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 140750642700356) (lf 1138821)) (node (lf 1062952877763625100) (lf 1135014320695902262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 9371810767442782191646) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944442740780) (lf 9372080995515052818484) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 5167751181) (lf 783712101566103580) (lf 1098968476816801800) (lf 5167751181)) (node (lf 93696104730989123407855638) (lf 139646433083459) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 9371765736944066543656) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852564533) (lf 9371864833728054919240) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 1134996726899245086) (lf 1153055654421626892) (lf 1269787)) (node (lf 16980091053) (lf 7822194192156302082076) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 8264961094718503436332) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 127553751547912) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 96218610196615) (lf 864786790463569966) (lf 1107994367903711288) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 9371909845535072895004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 900815588220796974) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 138005219033108) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 1130531063778312272) (lf 2483101701)) (node (lf 1071961176664227982) (lf 963875879145463872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364581849158054887438) (lf 1134993975838097438) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127393965) (lf 7896125297933001785398) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080497675) (lf 918841536836894748) (lf 1044942872669356040) (lf 2080497675)) (node (lf 4362543157) (lf 1135024764781297750) (lf 4362543157) (lf 4362543157)) (node (lf 1843415) (lf 918826688195428392) (lf 1843415) (lf 1843415)) (node (lf 2023543) (lf 8265096220299510841420) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 918841537642201128) (lf 140751447654420) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 6715425576528734748700) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 9371846803936382615596) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 85221546573836) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31338833174565) (lf 1135014320159031342) (lf 1153030369411907652) (lf 31338833174565)) (node (lf 57729796874249) (lf 6641602572536254922782) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 9298113871936450363438) (lf 7986864231) (lf 7986864231)) (node (lf 3375413) (lf 1130512369127571492) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3309935) (lf 1130537662727225452) (lf 2617319431)) (node (lf 12148170899) (lf 954873085252239432) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 7527046293573482151976) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 9372080996614564446262) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1006739465) (lf 1144000075715338268) (lf 1108013059601661960) (lf 1006739465)) (node (lf 1548443) (lf 6420178592157042720796) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 9298122875837170237480) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 1144052852273938510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 878297596391964716) (lf 936838887815708708) (lf 319523)) (node (lf 614467) (lf 9297978754052024352796) (lf 614467) (lf 614467)) (node (lf 2105569) (lf 9298122878036193493036) (lf 2105569) (lf 2105569)) (node (lf 3326211) (lf 1130538755796418572) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999369) (lf 98961281540148) (lf 9076870049835984470086) (lf 57728185999369)) (node (lf 7181295691) (lf 783713201815928862) (lf 7181295691) (lf 7181295691)) (node (lf 9076870068535266164902) (lf 9371765743541136310324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 1130517866820010022) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006739467) (lf 3539325) (lf 936825693675814920) (lf 1006739467)) (node (lf 134702859460773) (lf 1008918479804039244) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 9371729708147047514152) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753327947984) (lf 1008911876090347584) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 46731190509587) (lf 878307491057238046) (lf 882782497342423052) (lf 46731190509587)) (node (lf 4362575901) (lf 7084306414808068325404) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 6715425585324827770924) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 8254554120) (lf 2056315) (lf 2056315))) (node (node (lf 99517145063557) (lf 963877534184423468) (lf 936839987327336486) (lf 99517145063557)) (node (lf 117111747322053) (lf 918820091125661724) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 7527091332868290822190) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 1130531059349127182) (lf 3277077) (lf 3277077))) (node (node (lf 8633859947400709554314) (lf 1144021519816441908) (lf 1153056760375722092) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 7084369466302363254814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 8265060178308352278580) (lf 15906726091) (lf 15906726091)) (node (lf 3293515) (lf 138005084799032) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1130531063107223622) (lf 1138823)) (node (lf 7449468943) (lf 900825483422728227) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898132620) (lf 8265042151815214858270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 7822284278442500816950) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 810733699330375708) (lf 1044926379994693640) (lf 112711552835723)) (node (lf 1107989974220161190) (lf 963886881576763476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12618104422856248672278) (lf 7822284270745919422504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576181) (lf 1144024264971239496) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 1144001175226966046) (lf 1098956382189060110) (lf 1302683)) (node (lf 4362592311) (lf 9371720694350722990108) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 7527136367765052981292) (lf 6510338127) (lf 6510338127)) (node (lf 2089087) (lf 130852286480392) (lf 2089087) (lf 2089087))) (node (node (lf 127004935774343) (lf 918829992434565166) (lf 1107999865461932088) (lf 127004935774343)) (node (lf 8486466154191170060422) (lf 6346436652957855711262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 7822338317239982850094) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 138001863180310) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 1130534362313244752) (lf 4630618117)) (node (lf 4362461225) (lf 1008913531800387648) (lf 4362461225) (lf 4362461225)) (node (lf 1712209) (lf 9371900839435329765406) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 954863182198456374) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5301854223) (lf 954848888547205148) (lf 140750642249736) (lf 5301854223)) (node (lf 516157) (lf 1144031966183538774) (lf 516157) (lf 516157)) (node (lf 1745097) (lf 9298077839840896450600) (lf 1745097) (lf 1745097)) (node (lf 7986798679) (lf 9298122895628379537484) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966579343) (lf 954870334661230632) (lf 134148203675670) (lf 14966579343)) (node (lf 17114325175) (lf 810733700068573212) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 8265060173910305767468) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 137998104985612) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7046766631) (lf 819754099167117364) (lf 9076734940747651481668) (lf 7046766631)) (node (lf 114912455614661) (lf 7527046288075924013086) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 9371909855430677545006) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 1130531060825522212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3277175) (lf 1130538762238869612) (lf 4764852231)) (node (lf 16308920467) (lf 1135017065582231619) (lf 16308920467) (lf 16308920467)) (node (lf 7718215763) (lf 8264916056523206393896) (lf 7718215763) (lf 7718215763)) (node (lf 16040960209) (lf 7896107289032050409536) (lf 16040960209) (lf 16040960209))) (node (node (lf 5435940873) (lf 774706001822973982) (lf 6124958620587021942796) (lf 5435940873)) (node (lf 1564827) (lf 7379409283991684235292) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 9372080988917983051816) (lf 1827027) (lf 1827027)) (node (lf 1144050111280234678) (lf 9298167937122211463254) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368227) (lf 878301994438541356) (lf 140748494667812) (lf 1368227)) (node (lf 1663171) (lf 864776895597117468) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 9372080991117006307372) (lf 843843) (lf 843843)) (node (lf 3449251) (lf 1130493675953225742) (lf 3449251) (lf 3449251))) (node (node (lf 127554691580068) (lf 954870335466537012) (lf 9076861048134287851600) (lf 127554691580068)) (node (lf 13758980235) (lf 9297942726354516951070) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 7822284277342989189172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195205) (lf 1130533259983028262) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476770955) (lf 3441023) (lf 738668406630367240) (lf 11476770955)) (node (lf 134152566751396) (lf 1144026463994478659) (lf 134152566751396) (lf 134152566751396)) (node (lf 12544308438262509879364) (lf 810740297138339880) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662547) (lf 8265096213702441074752) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801122309) (lf 918841536971112478) (lf 1098955282677432332) (lf 46732801122309)) (node (lf 8389107765) (lf 7822176177757792567324) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 810742496161595436) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 90170355646472) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 1135001675037114412) (lf 1153035864956862502) (lf 125906229502117)) (node (lf 117111747289221) (lf 9298077833243826683932) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 8264961095818015064110) (lf 1990819) (lf 1990819)) (node (lf 3326231) (lf 1130534357884059662) (lf 3326231) (lf 3326231))) (node (node (lf 3020201997) (lf 918841538581725238) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 7822239229252087496734) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1008905279020580916) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490125) (lf 891820488761327684) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 1062957274601717828) (lf 548869)) (node (lf 103915460010125) (lf 954870335600754742) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 7379562407478526738462) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429613) (lf 9298113875234985246772) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 734173611149213724) (lf 140747017928712) (lf 1155085)) (node (lf 65424767508531) (lf 117653516173379) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832804037) (lf 9371756729744811786280) (lf 14832804037) (lf 14832804037)) (node (lf 9224480056519836713138) (lf 9371909865326282195008) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371475) (lf 954849988058832926) (lf 8707800028486463782924) (lf 47830836371475)) (node (lf 12953559213) (lf 6420241642551826022428) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 9371756731943835041836) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 16844783624) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526037914533249156) (lf 1144008871808360492) (lf 936856480001851448) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 1134992876326469660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 864786791201767470) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 16844783636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3440993) (lf 1130537660177088582) (lf 1335435)) (node (lf 131403384971431) (lf 918841539252813888) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 7896125284738862252062) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 7527172402059630149686) (lf 15906676909) (lf 15906676909))) (node (node (lf 774704907278172292) (lf 864776894657355804) (lf 114354578456584) (lf 774704907278172292)) (node (lf 35737953558581) (lf 1135023662652096579) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650887) (lf 7527172394363048755240) (lf 16577650887) (lf 16577650887)) (node (lf 134705544077493) (lf 9372081006510169096264) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164980977407000588) (lf 878297596123529256) (lf 8560226076996030562318) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 7527055294175667142684) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 9298023798844391161900) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 138005219033096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6715398561535624495238) (lf 954870335063883822) (lf 1099008059235991608) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 7379454321087469649950) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 954858784151945262) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 135250333057046) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 1130533264412213352) (lf 11074117765)) (node (lf 532525) (lf 1144019866924638272) (lf 532525) (lf 532525)) (node (lf 6510223439) (lf 9371954882630858309662) (lf 6510223439) (lf 6510223439)) (node (lf 13503516619794991923246) (lf 8265096208204882935862) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96217938911367) (lf 963877533110681628) (lf 140750776483848) (lf 96217938911367)) (node (lf 516123) (lf 1144037459110920259) (lf 516123) (lf 516123)) (node (lf 761931) (lf 1134999473396236328) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 1135023662652096590) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843359) (lf 1134999476013858856) (lf 140753058463766) (lf 1843359)) (node (lf 4362592313) (lf 9371756723147742019612) (lf 4362592313) (lf 4362592313)) (node (lf 193520556802128) (lf 1008900880974069804) (lf 193520556802128) (lf 193520556802128)) (node (lf 17248821441) (lf 936833944040112140) (lf 17248821441) (lf 17248821441))) (node (node (lf 2751766537) (lf 864790088998453300) (lf 8560226107782356140102) (lf 2751766537)) (node (lf 15638012103) (lf 9297933719155262193694) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 7379517383576880857140) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 140748495478820) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 1130538762775740532) (lf 13355835527)) (node (lf 64325255864357) (lf 112163272900684) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 7084333443002902364200) (lf 16309199059) (lf 16309199059)) (node (lf 15906709713) (lf 7822338327135587500096) (lf 15906709713) (lf 15906709713))) (node (node (lf 663561) (lf 810737553727979550) (lf 738667308461096972) (lf 663561)) (node (lf 1400987) (lf 8264852999531353325596) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 7527055302971760164908) (lf 2056403) (lf 2056403)) (node (lf 7986913337) (lf 137999849668635) (lf 7986913337) (lf 7986913337))) (node (node (lf 29140078338053) (lf 900827139401121836) (lf 8781587017975575740452) (lf 29140078338053)) (node (lf 55531042086981) (lf 9371810766343270563868) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 7822230230848925761582) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 882790748645785614) (lf 3383707) (lf 3383707))) (node (node (lf 90068884478223274941366282) (lf 1008905279020490804) (lf 1153056758496673872) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 7527082316872943042590) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241449) (lf 7527172400960118521908) (lf 15638241449) (lf 15638241449)) (node (lf 3162439) (lf 138001863180344) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 1130538759554515012) (lf 548883)) (node (lf 1062944631225090188) (lf 1008906378532118582) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 7896071241543333707806) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590572) (lf 9371909858729212428340) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3020005381) (lf 774704902311346204) (lf 936838887815544840) (lf 3020005381)) (node (lf 65424633258007) (lf 138549404860494) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 7822239234749645635624) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 918844280381472840) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256777031044682629126) (lf 1008895937332641822) (lf 9076842996352382992396) (lf 10256777031044682629126)) (node (lf 12685058205) (lf 7379472334386467536924) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 819749695416352812) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719085) (lf 138001997414408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811120682653817520134) (lf 819750793317302307) (lf 936857579513495608) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848834) (lf 9371900838335818137628) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693605) (lf 9298023799943902789678) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 138004279394324) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3539297) (lf 140750776918086) (lf 1089541)) (node (lf 1071961176664260774) (lf 954868679756505152) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 954849988058923038) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 9298059833138968330294) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046286980775231620) (lf 900805692213452828) (lf 17180327944) (lf 7527046286980775231620)) (node (lf 4362543159) (lf 1144030866671910996) (lf 4362543159) (lf 4362543159)) (node (lf 15101255893) (lf 8265042157312772997160) (lf 15101255893) (lf 15101255893)) (node (lf 1103514964915290292) (lf 1135019264605536332) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14832345229) (lf 878307491728326696) (lf 936838887815544852) (lf 14832345229)) (node (lf 8523341855) (lf 8264925057125391384604) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 7896107278036934131756) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106334) (lf 698136016963354636) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707295297670) (lf 1008901980485607470) (lf 140753998102584) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 9297915704756752678942) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 1144009971320078382) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 882795697320525860) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3211631) (lf 1130538761970434152) (lf 1105927)) (node (lf 3691421747) (lf 109956397858883) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 6715389554328785485864) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 9298122883533751631926) (lf 16040911023) (lf 16040911023))) (node (node (lf 95668115988618) (lf 1134996726765027356) (lf 1107999865461932040) (lf 95668115988618)) (node (lf 1564861) (lf 1144052856904466556) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 9298113868637915480104) (lf 680011) (lf 680011)) (node (lf 135805995245751) (lf 1144031961552699470) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 123158188507292) (lf 1144006672785104936) (lf 7674593222366639472676) (lf 123158188507292)) (node (lf 140750441922748) (lf 7822239228152575868956) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843421) (lf 9298113870836938735660) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 1130534357749841932) (lf 3195139) (lf 3195139))) (node (node (lf 3825541129) (lf 900827139937992756) (lf 1153035867104346182) (lf 3825541129)) (node (lf 1044949476249747652) (lf 7084333437505344225310) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 7896026217641687826484) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 891803996086911014) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899282953) (lf 3441021) (lf 639588113840177160) (lf 4899282953)) (node (lf 93091568025198314593337380) (lf 963882483530252364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 7895990182247599030312) (lf 16309182611) (lf 16309182611)) (node (lf 130857723298000) (lf 9371864829330008408128) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3422740499) (lf 819741998096760862) (lf 9002749775282748817420) (lf 3422740499)) (node (lf 1548349) (lf 6420223628153316507676) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 8264925065921484406828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 206716105818168) (lf 85221680726024) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 99517413531813) (lf 954857684640227372) (lf 1153049058962374692) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 8265042150715703230492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 9371756733043346669614) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 936833944174329870) (lf 3326217) (lf 3326217))) (node (node (lf 11745452171) (lf 1135014320561684532) (lf 9076870070726705397868) (lf 11745452171)) (node (lf 59928820162573) (lf 8264952079822667284510) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 9371846808334429126708) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 138004279394360) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 140754334285892) (lf 1204357)) (node (lf 1433647) (lf 1144014371850010678) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 7527172388865490616350) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484331) (lf 7379562420672666271798) (lf 16980484331) (lf 16980484331))) (node (node (lf 42334217805837) (lf 878297595318222876) (lf 140748494503944) (lf 42334217805837)) (node (lf 135801968418983) (lf 139651063988302) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 7379562412976084877352) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 954873077803106376) (lf 7852433461) (lf 7852433461))) (node (node (lf 237595) (lf 1134993975838007326) (lf 7674584203072756809742) (lf 237595)) (node (lf 16980091037) (lf 7895981168451274506268) (lf 16980091037) (lf 16980091037)) (node (lf 9298167940976408625308) (lf 9297978762848117375020) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345000124) (lf 138004279394312) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005338443943) (lf 878307492130979886) (lf 140750776483896) (lf 127005338443943)) (node (lf 1035945575462789314) (lf 9298167905236374257692) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 8265042160611307880494) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 17181138964) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 1062963871671484496) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 963877535526600768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 1144001175227056158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 8265060179407863906358) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080497671) (lf 85767142006812) (lf 1071964470836232200) (lf 2080497671)) (node (lf 3825639465) (lf 1135024762163740739) (lf 3825639465) (lf 3825639465)) (node (lf 1761481) (lf 7822338313941447966760) (lf 1761481) (lf 1761481)) (node (lf 8523800691) (lf 9298113888429124780108) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777399830) (lf 92364211552291) (lf 1108015258624950292) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 7084360458003596869660) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 918828887218683948) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 1130493675819008012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 22542605918217) (lf 1144009973803499566) (lf 8560226106682844512324) (lf 22542605918217)) (node (lf 12101532530700077023300) (lf 6715389548831227346974) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449927751) (lf 9371900848231422787630) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 936838892849070116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 1108015258624950299) (lf 4764803079)) (node (lf 16308936883) (lf 963880284506996808) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 774711500119310376) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144045712696983726) (lf 7527172407557188288576) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 122893) (lf 1144021518205829148) (lf 140753058463752) (lf 122893)) (node (lf 2056381) (lf 6641539521041959993372) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 9371909852132142661672) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 9298167936022699835476) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 810742501865848876) (lf 1044925280483213348) (lf 352291)) (node (lf 680003) (lf 9371765730346996776988) (lf 680003) (lf 680003)) (node (lf 843877) (lf 9371909854331165917228) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 140754333827084) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402149) (lf 107214463942708) (lf 1153055658313941062) (lf 128104447402149)) (node (lf 5302214667) (lf 7822203200455068467230) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 7379562419573154644020) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 1044926383417786406) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885787659) (lf 3359103) (lf 1098955282677071880) (lf 2885787659)) (node (lf 103366241173668) (lf 1135019264605519939) (lf 103366241173668) (lf 103366241173668)) (node (lf 46734814781461) (lf 7084360464600666636328) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 1135012667535769664) (lf 1990771) (lf 1990771))) (node (node (lf 46732801122323) (lf 900827138461597726) (lf 891789696731381772) (lf 46732801122323)) (node (lf 8389140541) (lf 7379454319987958022172) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 7084360466799689891884) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 16844488712) (lf 1024123) (lf 1024123))) (node (node (lf 125906229469349) (lf 1008900885470511148) (lf 1044926379994841126) (lf 125906229469349)) (node (lf 125907840344261) (lf 7822338307344378200092) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 819750794927980590) (lf 1990891) (lf 1990891)) (node (lf 3162391) (lf 1062934733740933134) (lf 3162391) (lf 3162391))) (node (node (lf 1417261) (lf 864791188510081078) (lf 1153056760912593012) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 7379517371482252951582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 9371864822732938641460) (lf 16040943819) (lf 16040943819)) (node (lf 3375437) (lf 135250333057080) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1062958374113345606) (lf 1204359)) (node (lf 61026049810471) (lf 900825483422752832) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 9298059819944828796958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 7896071254737473241142) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049477) (lf 878300893853155356) (lf 1107976775717404680) (lf 95118293049477)) (node (lf 135252682399922) (lf 1008922875703066708) (lf 135252682399922) (lf 135252682399922)) (node (lf 12618104422856248573974) (lf 7896071247040891846696) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 134706483601589) (lf 9371900862525073948744) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 1144021518340046878) (lf 1107963581578018830) (lf 1269907)) (node (lf 4362592303) (lf 6641611578635998052380) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 864785691690139692) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 138004682096648) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100617059360903) (lf 918841538044854318) (lf 140751447654456) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 6420223629252828135454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 7896125293534955274286) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 138001997414422) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 1130537660848177232) (lf 2483200005)) (node (lf 385065) (lf 1135012667535654947) (lf 385065) (lf 385065)) (node (lf 53331750412365) (lf 8265105202209998159902) (lf 53331750412365) (lf 53331750412365)) (node (lf 61029808201775) (lf 963870381587415094) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 5301985295) (lf 954870333855924252) (lf 936857579513495560) (lf 5301985295)) (node (lf 499763) (lf 1135030262339436640) (lf 499763) (lf 499763)) (node (lf 1843401) (lf 9371864816135868874792) (lf 1843401) (lf 1843401)) (node (lf 7986667575) (lf 9371909871923351961676) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581552459918) (lf 963877533915988008) (lf 135247849521174) (lf 999903581552459918)) (node (lf 12819226783) (lf 7822230220953321111580) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 9298077842039919706156) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249067233) (lf 882790748511567884) (lf 17249067233) (lf 17249067233))) (node (node (lf 31338833174537) (lf 819754092724666420) (lf 1153035866970128452) (lf 31338833174537)) (node (lf 13490512069) (lf 774706002561171486) (lf 13490512069) (lf 13490512069)) (node (lf 6912794663) (lf 9298167915131978907694) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 1130533259848810532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3424633) (lf 140754334613612) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 1135017070347386952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933395) (lf 9297933724652820332584) (lf 5704933395) (lf 5704933395)) (node (lf 17248936169) (lf 8265042170506912530496) (lf 17248936169) (lf 17248936169))) (node (node (lf 663567) (lf 878296495940796446) (lf 639588116658765836) (lf 663567)) (node (lf 2056383) (lf 7526983236581629083676) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 6641611587432091074604) (lf 1827019) (lf 1827019)) (node (lf 1112522164304265398) (lf 9371954913417183887446) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1400995) (lf 864785690750451747) (lf 7674728330355460833316) (lf 1400995)) (node (lf 1728707) (lf 7822284264148849655836) (lf 1728707) (lf 1728707)) (node (lf 876611) (lf 7084360467899201519662) (lf 876611) (lf 876611)) (node (lf 3457285) (lf 747682759824424974) (lf 3457285) (lf 3457285))) (node (node (lf 15570641062) (lf 963869287243235380) (lf 1153051260938453072) (lf 15570641062)) (node (lf 15772246155) (lf 9371729702649489375262) (lf 15772246155) (lf 15772246155)) (node (lf 15638257865) (lf 7896071253637961613364) (lf 15638257865) (lf 15638257865)) (node (lf 3227973) (lf 1130534359494672422) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624254603) (lf 3473791) (lf 747675606019325960) (lf 13624254603)) (node (lf 1098981675319574692) (lf 1144026468625399884) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12544308438262509879316) (lf 7822230227550390878248) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662515) (lf 9298113881832055013440) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931262867980292) (lf 89620801503262) (lf 1107962482066391052) (lf 10182836931262867980292)) (node (lf 4094009373) (lf 7895963154052764991516) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 7822230229749414133804) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 137999715434504) (lf 2056435) (lf 2056435))) (node (node (lf 125906229436549) (lf 1135001672419401772) (lf 1153049059096592422) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 9371864809538799108124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 9297978763947629002798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 1130537656418992142) (lf 3375389) (lf 3375389))) (node (node (lf 7315234853) (lf 100060793167926) (lf 7315234853) (lf 7315234853)) (node (lf 114912724082829) (lf 7896026205547059920926) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1135006070466002996) (lf 1941613) (lf 1941613)) (node (lf 3539277) (lf 1130512371275055172) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 1130533261996294212) (lf 155655)) (node (lf 130303739076749) (lf 963870386754863158) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 7527136360068471586846) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930162339885) (lf 9371900851529957670964) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1946263563) (lf 711654507528044572) (lf 17180033032) (lf 1946263563)) (node (lf 31339772698647) (lf 117660831105102) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482325) (lf 7084369471799921393704) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 9298167925027583557696) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371463) (lf 954870333990141982) (lf 9002947933666353479692) (lf 47830836371463)) (node (lf 12953559197) (lf 6641602571436743295004) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 7084369473998944649260) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 107762541953032) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113556504708) (lf 1144021519279570988) (lf 1044942872669356088) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1144000075715428380) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 7822284274044454305838) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 138001863180308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3473761) (lf 1107994370387132486) (lf 1597579)) (node (lf 131403384971407) (lf 105564055650368) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556295) (lf 8265060166213724373022) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484301) (lf 900819986267308086) (lf 16980484301) (lf 16980484301))) (node (node (lf 918820095354028164) (lf 864780749122306076) (lf 127550328602632) (lf 918820095354028164)) (node (lf 31339772813353) (lf 1135023667417153620) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 900812289685913640) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980628) (lf 954875276826361932) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10478164998020038606868) (lf 878300894658461736) (lf 1153035863346249742) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 783712102304301084) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 9371810775139363586092) (lf 8523604047) (lf 8523604047)) (node (lf 141304358953199) (lf 17181138952) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8486322024707362447522) (lf 963877534318641198) (lf 1108015258624950328) (lf 8486322024707362447522)) (node (lf 57729796874311) (lf 7822176178857304195102) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 963865983540903982) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 138005219033110) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 1130534363923857512) (lf 13221601413)) (node (lf 532521) (lf 1144021520621748288) (lf 532521) (lf 532521)) (node (lf 53331750395977) (lf 9372080983420424912926) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 9298113876334496874550) (lf 17114718443) (lf 17114718443))) (node (node (lf 783713206178758790) (lf 1008895937198424092) (lf 1044949469739221000) (lf 783713206178758790)) (node (lf 1007679) (lf 1144037463741677664) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 1144006672785195048) (lf 778323) (lf 778323)) (node (lf 113039213249465437307715638) (lf 1144030862041055310) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1581213) (lf 1135014319756378152) (lf 1108015258624950294) (lf 1581213)) (node (lf 1441187619047702584) (lf 7084369465202851627036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 1135001672419491884) (lf 1843423) (lf 1843423)) (node (lf 1157564759124213952) (lf 1130517865075179532) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 7046766629) (lf 878307492533633076) (lf 8707800060372300988486) (lf 7046766629)) (node (lf 14027399365) (lf 9371720695450234617886) (lf 14027399365) (lf 14027399365)) (node (lf 16577847527) (lf 7527091336166825705524) (lf 16577847527) (lf 16577847527)) (node (lf 3506491) (lf 140754334023716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 140753864188020) (lf 13356032135)) (node (lf 64325255864341) (lf 954875276826345539) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 7379481348182792060968) (lf 14295916691) (lf 14295916691)) (node (lf 17248919761) (lf 7896125303430559924288) (lf 17248919761) (lf 17248919761))) (node (node (lf 1225023080049508360) (lf 810734798842003486) (lf 7231862344203410636812) (lf 1225023080049508360)) (node (lf 2056363) (lf 9297870667660967264284) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 783720898397323308) (lf 1728667) (lf 1728667)) (node (lf 7986815033) (lf 138005084799003) (lf 7986815033) (lf 7986815033))) (node (node (lf 55528894275589) (lf 918841537910636588) (lf 9002947946860493013028) (lf 55528894275589)) (node (lf 46734412128261) (lf 7527172387765978988572) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 7896017207143898185774) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1130511268139532302) (lf 3178761) (lf 3178761))) (node (node (lf 11745468587) (lf 1008913530995081268) (lf 9076861061328427384936) (lf 11745468587)) (node (lf 59928551710733) (lf 810734799580200990) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638012073) (lf 900818886755680308) (lf 15638012073) (lf 15638012073)) (node (lf 3211591) (lf 138001997414456) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 140750642249755) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 1008913531129298998) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 8265006123018195828766) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429720636300764741676) (lf 9298167918430513791028) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3020136461) (lf 878296495806578716) (lf 1044925280483049480) (lf 3020136461)) (node (lf 65424633159703) (lf 138546787237955) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 7896026211044618059816) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566549) (lf 8265060189303468556360) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777044238822162438) (lf 1008893184392585246) (lf 9076861010750892507148) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 7527046286976412385308) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 7822239236948668891180) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653533) (lf 114359611817992) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811120685952352403462) (lf 819750800632234030) (lf 1044943972181000248) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 8265105201110486532124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 9371810776238875213870) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 138004547862548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3162467) (lf 140754334302278) (lf 872488965)) (node (lf 1071952929991475342) (lf 954870336271843392) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929465414) (lf 963857187447881758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 9371846809433940754486) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828892453707908) (lf 900827138327379996) (lf 891820483057057800) (lf 918828892453707908)) (node (lf 3825655849) (lf 1008923970718318659) (lf 3825655849) (lf 3825655849)) (node (lf 14430150857) (lf 9298059825442386935848) (lf 14430150857) (lf 14430150857)) (node (lf 9298262528114529304756) (lf 1144026463994495052) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990895282651873420) (lf 900827139132686376) (lf 134148203675668) (lf 990895282651873420)) (node (lf 12953575607) (lf 9297942725255005323292) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 8265042159511796252716) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099734106302) (lf 85221546557452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1384489) (lf 1008913530592428078) (lf 7674737355146901635140) (lf 1384489)) (node (lf 44535120437257) (lf 9371702681051725103134) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 7896161322331974303790) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 1130511269615927332) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 140754334580840) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 109964249645128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027432137) (lf 7084324435803647606824) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 9298167919530025418806) (lf 17114718383) (lf 17114718383))) (node (node (lf 95668115988614) (lf 1134992876326379548) (lf 140751447654408) (lf 95668115988614)) (node (lf 1548467) (lf 6198817663272125448220) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 9371900844932887904296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323415) (lf 1135030259721961550) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1335331) (lf 1144021519011135528) (lf 8560036937906308562980) (lf 1335331)) (node (lf 565315) (lf 7896026204447548293148) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 9371900847131911159852) (lf 17248821457) (lf 17248821457)) (node (lf 3219847) (lf 1098963530625744908) (lf 3219847) (lf 3219847))) (node (node (lf 7046897705) (lf 918833290969448500) (lf 1153049061244076102) (lf 7046897705)) (node (lf 1663051) (lf 7379481342685233922078) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 8264961099116549947444) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 1130512369261789222) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152082650513412) (lf 3473789) (lf 738667307118723080) (lf 9740205152082650513412)) (node (lf 93091568025198314593337364) (lf 1008918477656555596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 8264925063722461151272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753462198480) (lf 954868679756595264) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 115460667555987) (lf 878301993499017246) (lf 9076536751577721241612) (lf 115460667555987)) (node (lf 4362575925) (lf 6641584557038233780252) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 9297942734051098345516) (lf 1810525) (lf 1810525)) (node (lf 206716105719864) (lf 137998238859272) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 95119098552453) (lf 954870334929666092) (lf 9076861023945032040484) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 9298059818845317169180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 7084369475098456277038) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 1130517865209397262) (lf 3457297) (lf 3457297))) (node (node (lf 15772016811) (lf 1144013272338382900) (lf 9076897092324469669996) (lf 15772016811)) (node (lf 59929625468997) (lf 9297969747952281223198) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960523) (lf 7822338320538517733428) (lf 7449960523) (lf 7449960523)) (node (lf 3457353) (lf 129752774836280) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 936857584546742342) (lf 1335429)) (node (lf 3154436111) (lf 1144014369366499382) (lf 3154436111) (lf 3154436111)) (node (lf 8117504253868195217548) (lf 900806792127774750) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 7527136373262611120182) (lf 15906726093) (lf 15906726093))) (node (node (lf 95118293049483) (lf 810733698323603484) (lf 91263223513096) (lf 95118293049483)) (node (lf 135802505322663) (lf 963886879429279828) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672326) (lf 7527136365566029725736) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329169461) (lf 1008916274136858696) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253979) (lf 1135014319085289502) (lf 1153012773601722382) (lf 253979)) (node (lf 9298023808193998979228) (lf 8264916049926136627228) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 9371765739143089799212) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 129752774836232) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100616656707719) (lf 900815587818102830) (lf 1044949469739221048) (lf 100616656707719)) (node (lf 963880284776317062) (lf 9371954881531346681884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 9298059828740921819182) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 17181925396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1130533262801600592) (lf 1409392645)) (node (lf 4362461229) (lf 1008911880586788928) (lf 4362461229) (lf 4362461229)) (node (lf 100949364644900102929432590) (lf 8265096195010743402526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 9298077847537477845046) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 107212853329948) (lf 1098986069003108360) (lf 5301723143)) (node (lf 4362543145) (lf 1135024766928781398) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 7896125290236420390952) (lf 15101239497) (lf 15101239497)) (node (lf 8523800663) (lf 9371900864724097204300) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960982613777399822) (lf 92369916117032) (lf 140753863868436) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 7379508363183486566428) (lf 12819292335) (lf 12819292335)) (node (lf 1144037465621446814) (lf 7822338316140471222316) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17249067261) (lf 747682759690207244) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825541159) (lf 1144009971319988270) (lf 8707800059272789360708) (lf 3825541159)) (node (lf 12101424440460528091144) (lf 7084324430306089467934) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927719) (lf 8265105211006091182126) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 1130517866685792292) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1108015261108060268) (lf 1543626759)) (node (lf 12282388627) (lf 1008916280780783688) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7822194198753371848744) (lf 1728595) (lf 1728595)) (node (lf 16040960233) (lf 900825483825446976) (lf 16040960233) (lf 16040960233))) (node (node (lf 5435940877) (lf 878294296917508126) (lf 1108015258624950280) (lf 5435940877)) (node (lf 1564851) (lf 6715326497336932417564) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 9298167911833444024360) (lf 2056413) (lf 2056413)) (node (lf 1144050111280365782) (lf 9371954912317672259668) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 417827) (lf 878300894926897196) (lf 1098968476816965668) (lf 417827)) (node (lf 1614019) (lf 7379562406379015110684) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 9298167914032467279916) (lf 876645) (lf 876645)) (node (lf 3391749) (lf 85221680775182) (lf 3391749) (lf 3391749))) (node (node (lf 11342758052) (lf 954862087988478004) (lf 1153056757825585222) (lf 11342758052)) (node (lf 99740291179273090748661770) (lf 7895990176750040891422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047258185) (lf 7527136372163099492404) (lf 7047258185) (lf 7047258185)) (node (lf 3547567) (lf 1130531060959739942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033287691) (lf 3383707) (lf 1107962482066030600) (lf 5033287691)) (node (lf 1098981675319574692) (lf 1135019269370642508) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135158293) (lf 7379508369780556333096) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 1144019866924728384) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465157) (lf 918823944785068062) (lf 936825693676175372) (lf 29139004465157)) (node (lf 4094074925) (lf 7527028272577902870556) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 7379508371979579588652) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 10402054152) (lf 1040507) (lf 1040507))) (node (node (lf 125905424130181) (lf 1008900880973979692) (lf 140748628885542) (lf 125905424130181)) (node (lf 112713432342661) (lf 7896125283639350624284) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 7822239238048180518958) (lf 1925315) (lf 1925315)) (node (lf 3211543) (lf 1130533258372415502) (lf 3211543) (lf 3211543))) (node (node (lf 3020251173) (lf 878307492667850806) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947084) (lf 7527091324072197799966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 954862082686828596) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 138005219033144) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1130533262130511942) (lf 1335431)) (node (lf 61026049777679) (lf 900827140743299136) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 9371846796239801221150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 8265006136212335362102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093893) (lf 819744752848519196) (lf 140748628738056) (lf 112710479093893)) (node (lf 135252212596902) (lf 1008922871206674499) (lf 135252212596902) (lf 135252212596902)) (node (lf 103367511432038389123694614) (lf 8265006128515753967656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461525) (lf 9371909869724328706120) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269899) (lf 774711505823563816) (lf 140747018272782) (lf 1269899)) (node (lf 4362592287) (lf 6715398554930970476572) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 7822284272944942678060) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529086) (lf 134150821412872) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005875364007) (lf 95668451000366) (lf 1099005860212703288) (lf 127005875364007)) (node (lf 1646665) (lf 6641584558137745408030) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 8265060175009817395246) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 138004279394326) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 1130538760359821392) (lf 4630683653)) (node (lf 532527) (lf 1135012670153392192) (lf 532527) (lf 532527)) (node (lf 5436465229) (lf 9298122870339612098590) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 1008906378532208694) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43432789794823) (lf 963856087935901724) (lf 1044943972181000200) (lf 43432789794823)) (node (lf 499739) (lf 1135030259721961539) (lf 499739) (lf 499739)) (node (lf 123159665344712) (lf 954855485617061928) (lf 123159665344712) (lf 123159665344712)) (node (lf 69826975260759) (lf 9298167931624653324364) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302685) (lf 1008898686447255592) (lf 17180327958) (lf 1302685)) (node (lf 17114325167) (lf 7896017197248293535772) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818524) (lf 9371864818334892130348) (lf 193520556818524) (lf 193520556818524)) (node (lf 17249067201) (lf 1130511268005314572) (lf 17249067201) (lf 17249067201))) (node (node (lf 57728185999399) (lf 878301994975412276) (lf 1153049061109858372) (lf 57728185999399)) (node (lf 128106595147973) (lf 7822194193255813709854) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 9371954891426951331886) (lf 16040927463) (lf 16040927463)) (node (lf 3522871) (lf 1071946881670430756) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 1130537662861443182) (lf 4764917767)) (node (lf 1482805) (lf 1144024264971190339) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 9371720700947792756776) (lf 7718232147) (lf 7718232147)) (node (lf 16040927441) (lf 9298059838636526469184) (lf 16040927441) (lf 16040927441))) (node (node (lf 106505) (lf 783713199668355102) (lf 7674485122781442850828) (lf 106505)) (node (lf 1466539) (lf 711654508266242076) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 6715398563727063498796) (lf 2056415) (lf 2056415)) (node (lf 1144050110474928310) (lf 9372081014206750490710) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1466531) (lf 864785697394393132) (lf 7674737337554715590692) (lf 1466531)) (node (lf 1613893) (lf 7896071240443822080028) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 7379508373079091216430) (lf 942147) (lf 942147)) (node (lf 3482023) (lf 1130494775464869902) (lf 3482023) (lf 3482023))) (node (node (lf 15570641060) (lf 963869282075697204) (lf 1153052360450097232) (lf 15570641060)) (node (lf 1053954476615417994) (lf 6715425577628246376478) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257833) (lf 8265006135112823734324) (lf 15638257833) (lf 15638257833)) (node (lf 3260741) (lf 1130537658029604902) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11476787339) (lf 3506559) (lf 78069083783176) (lf 11476787339)) (node (lf 134153036538020) (lf 116553870327875) (lf 134153036538020) (lf 134153036538020)) (node (lf 102762974726246480931749908) (lf 7896017203845363302440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 9371900858127027437632) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046450943836164) (lf 86866653634590) (lf 140746884055052) (lf 10182981046450943836164)) (node (lf 8389107757) (lf 8264898035527627112476) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 7896017206044386557996) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 91269867290632) (lf 2056427) (lf 2056427))) (node (node (lf 6641602578041397330052) (lf 1135014320024813612) (lf 9076861025044543668262) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 954848888547295260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 9371765740242601426990) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 140754333843470) (lf 3391773) (lf 3391773))) (node (node (lf 7315234829) (lf 107214598160438) (lf 7315234829) (lf 7315234829)) (node (lf 130305886871749) (lf 8264961087021922041886) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 1144013269854961716) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359055) (lf 936856485035114564) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 548871) (lf 3424597) (lf 1130534361507938372) (lf 548871)) (node (lf 846771849111306380) (lf 963870381587324982) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 864777995108745246) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 8265105214304626065460) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3020005387) (lf 878288799225069596) (lf 127550328324104) (lf 3020005387)) (node (lf 65424767508519) (lf 123151745400899) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416773) (lf 7379517376979811090472) (lf 16443416773) (lf 16443416773)) (node (lf 8389566579) (lf 9371954901322555981888) (lf 8389566579) (lf 8389566579))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 9076734909961325903884) (lf 47832447049751)) (node (lf 16980123837) (lf 6715389547731715719196) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 7379517379178834346028) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050138345532) (lf 138001863180296) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 810743601377476654) (lf 1098986069003108408) (lf 1368103)) (node (lf 47834058006599) (lf 8265096193911231774748) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 7896071250339426730030) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 138001997414420) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1130538759688732742) (lf 1597587)) (node (lf 131403384938639) (lf 105558351306816) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 9298077834343338311710) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484269) (lf 7896107283534492270646) (lf 16980484269) (lf 16980484269))) (node (node (lf 918828891447050372) (lf 864776894858919964) (lf 134148203675656) (lf 918828891447050372)) (node (lf 3825655861) (lf 1144030864524427348) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 7822320299542938452008) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980596) (lf 963882476215320652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478164998020038606860) (lf 819747502097350696) (lf 9076861011850404134926) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 7822203199355556839452) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 7527172396562072010796) (lf 6375989279) (lf 6375989279)) (node (lf 141304358953183) (lf 17180876808) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8486285992611741450374) (lf 1008901980485435427) (lf 1108019656671526968) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 7895963155152276619294) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1008901980485697582) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 17181925398) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 1130537662458789992) (lf 13221798021)) (node (lf 1369129474180087848) (lf 918844280247222339) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 5436448841) (lf 6420241649148895789096) (lf 5436448841) (lf 5436448841)) (node (lf 16040943791) (lf 9371900852629469298742) (lf 16040943791) (lf 16040943791))) (node (node (lf 86871016292486) (lf 1008892084880957468) (lf 1062963868517138440) (lf 86871016292486)) (node (lf 417835) (lf 1144052854756982908) (lf 417835) (lf 417835)) (node (lf 778315) (lf 7896161319033439420456) (lf 778315) (lf 778315)) (node (lf 140204310421719) (lf 1008923970718318670) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1843357) (lf 1144006672784883747) (lf 140753863868438) (lf 1843357)) (node (lf 17248559295) (lf 7379517370382741323804) (lf 17248559295) (lf 17248559295)) (node (lf 15101321425) (lf 1144008871808450604) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 1130531059214909452) (lf 3162371) (lf 3162371))) (node (node (lf 31338833158153) (lf 900818892459933748) (lf 9002947965552190685254) (lf 31338833158153)) (node (lf 128107132035269) (lf 6641611579735509680158) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 819754093462863924) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 137999849816102) (lf 3522875) (lf 3522875)))) (node (node (node (lf 108862792384647) (lf 3391869) (lf 140754334679156) (lf 108862792384647)) (node (lf 64324987297813) (lf 954875284275494988) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 783718699374067752) (lf 16309215443) (lf 16309215443)) (node (lf 17248886993) (lf 8265060184905422045248) (lf 17248886993) (lf 17248886993))) (node (node (lf 1204243) (lf 878300893987373086) (lf 7305649320498383061004) (lf 1204243)) (node (lf 2056347) (lf 9371657643955939688476) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 7822203208151649861676) (lf 2056395) (lf 2056395)) (node (lf 7852597305) (lf 85221546491912) (lf 7852597305) (lf 7852597305))) (node (node (lf 88255274378863047984037892) (lf 94563235029036) (lf 9076734923155465437220) (lf 88255274378863047984037892)) (node (lf 55530505150469) (lf 900805692616146972) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876163) (lf 8264952088618760306734) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 891797947900542990) (lf 3211529) (lf 3211529))) (node (node (lf 11611234443) (lf 1135006073083625524) (lf 1153055660595642472) (lf 11611234443)) (node (lf 59928820162629) (lf 7822230222052832739358) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 8265042163909842763828) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227975) (lf 138002668585016) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 140750642962500) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1135007169977540662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 9298023791147809767454) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845393964) (lf 9371954894725486215220) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5167620109) (lf 783715955829489692) (lf 1062939679260966920) (lf 5167620109)) (node (lf 93696104730989123407855654) (lf 138551552344142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 8264961092519480180776) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566517) (lf 9298077857433082495048) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546408279781031942) (lf 1008913529518686238) (lf 1153051256375050252) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 774704903049543708) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 7896026213243641315372) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131228) (lf 138002668584968) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100617059377319) (lf 864786790262095907) (lf 1098987168514752568) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 9298122869240100470812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 7527172397661583638574) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 138005084798996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1044949473161969744) (lf 1409359877)) (node (lf 1071961176664260750) (lf 963875879145439267) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100948774286038799349235726) (lf 1008893184392675358) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 7822338321638029361206) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 918820090991370268) (lf 936856480001851400) (lf 1171471)) (node (lf 35737953542185) (lf 1008923977362178134) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761493) (lf 9371846801737359360040) (lf 1761493) (lf 1761493)) (node (lf 1135041811574325428) (lf 7896161338824648720460) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1302559) (lf 918826693899681832) (lf 1098992666072973332) (lf 1302559)) (node (lf 12953575599) (lf 9371729701549977747484) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 9298059827641410191404) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 137998104690700) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2751782949) (lf 1135002774548742190) (lf 8560181070686570725444) (lf 2751782949)) (node (lf 57729259970569) (lf 6420241643651337650206) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 8265096203806836424750) (lf 7047274535) (lf 7047274535)) (node (lf 3195187) (lf 891802896575283236) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1130534364192292972) (lf 1543577607)) (node (lf 12282405043) (lf 954873077803057219) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 7379472340983537303592) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485231) (lf 9371954895824997842998) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783713206178758790) (lf 1135014318951071772) (lf 1099005860212703240) (lf 783713206178758790)) (node (lf 1548459) (lf 6346391615862070296604) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 8265105207707556298792) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 1144037459110920270) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 783720904101576748) (lf 1153012775078117412) (lf 303139)) (node (lf 581699) (lf 8264961085922410414108) (lf 581699) (lf 581699)) (node (lf 1843409) (lf 8265105209906579554348) (lf 1843409) (lf 1843409)) (node (lf 3260675) (lf 1130537656284774412) (lf 3260675) (lf 3260675))) (node (node (lf 7046766601) (lf 918841538447507508) (lf 9076861042636729712710) (lf 7046766601)) (node (lf 5302231115) (lf 7527055295275178770462) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 9297978767246163886132) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 936839992360697894) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3506557) (lf 76969572139016) (lf 1138699)) (node (lf 134702322573477) (lf 1008918473160097859) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 9297942731852075089960) (lf 1744981) (lf 1744981)) (node (lf 140753462165712) (lf 963875879145553984) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 29139004465171) (lf 864777994370547742) (lf 1153011673955860492) (lf 29139004465171)) (node (lf 4362575917) (lf 6715371533333206204444) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 9371729710346070769708) (lf 6510321749) (lf 6510321749)) (node (lf 206715971502136) (lf 10402037768) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 125905692598437) (lf 963864884029186092) (lf 1153055656032239652) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 9371846795140289593372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 7379517380278345973806) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 1044920335231418382) (lf 3195157) (lf 3195157))) (node (node (lf 15771984011) (lf 1144013269854871604) (lf 1153055660864077932) (lf 15771984011)) (node (lf 59928551661581) (lf 9371756724247253647390) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 7896125296833490157620) (lf 16040960235) (lf 16040960235)) (node (lf 3244363) (lf 138004682096696) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1130517868967493702) (lf 1597573)) (node (lf 7449468967) (lf 1144021519950659638) (lf 7449468967) (lf 7449468967)) (node (lf 8707800064226900869260) (lf 7822320294045380313118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 864791189248278582) (lf 15906726061) (lf 15906726061))) (node (node (lf 112710479093899) (lf 810737553593761820) (lf 936839987327189000) (lf 112710479093899)) (node (lf 104465887019174) (lf 963886874261880899) (lf 104465887019174) (lf 104465887019174)) (node (lf 12617996332616565440534) (lf 864783492666884136) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664576213) (lf 1135017065582280776) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 1144003926154002462) (lf 936826793187803150) (lf 1286299)) (node (lf 1564735) (lf 9297933718055750565916) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 7379562415175108132908) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 138004547862536) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005875314855) (lf 900827139535339566) (lf 1098992666072973368) (lf 127005875314855)) (node (lf 1035937878814244998) (lf 9372080982320913285148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 9371846805035894243374) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 16844783638) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 1071971070926241872) (lf 2483134469)) (node (lf 385069) (lf 1008911876090257472) (lf 385069) (lf 385069)) (node (lf 100949364644899552838074382) (lf 9298113863140357341214) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 9371864823832450269238) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3154370575) (lf 954852741669879836) (lf 1107993268392067080) (lf 3154370575)) (node (lf 11511056563710617616424) (lf 1144031961552699459) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843413) (lf 8265060171711282511912) (lf 1843413) (lf 1843413)) (node (lf 8523800631) (lf 8265105227498765598796) (lf 8523800631) (lf 8523800631))) (node (node (lf 86441664369572064459407374) (lf 107213658636328) (lf 936838887815544854) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 7527082315773431414812) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 7896125292435443646508) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 85221546852364) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 2751782921) (lf 1144021519413788718) (lf 9002947964452679057476) (lf 2751782921)) (node (lf 12101532530700077023240) (lf 7379472335485979164702) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7986798663) (lf 9298122879135705120814) (lf 7986798663) (lf 7986798663)) (node (lf 3522869) (lf 1044925283906158628) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 1108015258960576620) (lf 2617368583)) (node (lf 16308953267) (lf 1135017068199903304) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 7895981175048344272936) (lf 5839167571) (lf 5839167571)) (node (lf 17248936173) (lf 7822320312737077985344) (lf 17248936173) (lf 17248936173))) (node (node (lf 122889) (lf 774708756708950046) (lf 140753863868424) (lf 122889)) (node (lf 1564843) (lf 7084261378811794538524) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 9371954888128416448552) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365750) (lf 9372081013107238862932) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351843) (lf 819749701120606252) (lf 1107975676205924388) (lf 1351843)) (node (lf 1630403) (lf 7527136358968959959068) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 9371954890327439704108) (lf 827459) (lf 827459)) (node (lf 3416479) (lf 738675560569667598) (lf 3416479) (lf 3416479))) (node (node (lf 127554691580068) (lf 954862082686738484) (lf 1153049061915164752) (lf 127554691580068)) (node (lf 15772262603) (lf 8264925058224903012382) (lf 15772262603) (lf 15772262603)) (node (lf 7047028777) (lf 864790089736650804) (lf 7047028777) (lf 7047028777)) (node (lf 3178821) (lf 1062940781927301158) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597722763) (lf 3408255) (lf 140746883694600) (lf 9597722763)) (node (lf 134153036538034) (lf 1144026466477916236) (lf 134153036538034) (lf 134153036538034)) (node (lf 64327135043605) (lf 7527082322370501181480) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 7896161332227578953792) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 918821190502998046) (lf 1044912086343680012) (lf 46732801187861)) (node (lf 4094074909) (lf 756690504540028956) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 7527082324569524437036) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 16844505096) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499013) (lf 1008913530458210348) (lf 9002947947960004640806) (lf 99517413499013)) (node (lf 125908377247941) (lf 8265060165114212745244) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 7896026214343152943150) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 1071941932995690510) (lf 3277079) (lf 3277079))) (node (node (lf 7315234859) (lf 900827140072210486) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939107644646129676) (lf 819741998834958366) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15772246187) (lf 963869282075787316) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 17181925432) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1071965573368102982) (lf 1597575)) (node (lf 91277957943849737030778894) (lf 918839888039215168) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806791) (lf 918821190637289502) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484325) (lf 9298023804341949300790) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552835717) (lf 819740898585133084) (lf 107756703383560) (lf 112711552835717)) (node (lf 135252682399910) (lf 1008922877850550356) (lf 135252682399910) (lf 135252682399910)) (node (lf 14430134471) (lf 9298023796645367906344) (lf 14430134471) (lf 14430134471)) (node (lf 139104664461493) (lf 9298167929425630068808) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286173) (lf 878296496611885096) (lf 7674728318260832927758) (lf 1286173)) (node (lf 8523358271) (lf 7084333436405832597532) (lf 8523358271) (lf 8523358271)) (node (lf 6376054863) (lf 7896071249239915102252) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902398014) (lf 138005084798984) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005338427527) (lf 95662746656814) (lf 1108013059601662008) (lf 127005338427527)) (node (lf 44535120453701) (lf 6715371534432717832222) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 9298077843139431333934) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 129752774836246) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 140751448268880) (lf 4630814725)) (node (lf 4362444841) (lf 1135012667535679552) (lf 4362444841) (lf 4362444841)) (node (lf 53331750412361) (lf 9371909846634584522782) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182222) (lf 1135007169977630774) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 43433863667727) (lf 963859940924637212) (lf 1098987168514752520) (lf 43433863667727)) (node (lf 1007677) (lf 1135030264486920288) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 963862685006020648) (lf 778333) (lf 778333)) (node (lf 65428660084791) (lf 9371954907919625748556) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12953313437) (lf 1008898681950724136) (lf 1098992666072973334) (lf 12953313437)) (node (lf 17114325151) (lf 8264952078723155656732) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 954857684640317484) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249050849) (lf 891797947766325260) (lf 17249050849) (lf 17249050849))) (node (node (lf 57727112241161) (lf 864790088797028387) (lf 9076861041537218084932) (lf 57727112241161)) (node (lf 14027399367) (lf 7895981169550786134046) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 9372080992216517935150) (lf 16577798375) (lf 16577798375)) (node (lf 3277113) (lf 1130534359360454692) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 1130538762373087342) (lf 4765048839)) (node (lf 31339638579221) (lf 1144024269602144328) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151123) (lf 6641611585233067819048) (lf 5839151123) (lf 5839151123)) (node (lf 17248936145) (lf 9371846814931498893376) (lf 17248936145) (lf 17248936145))) (node (node (lf 5435924489) (lf 783715955963707422) (lf 9076437672385918910476) (lf 5435924489)) (node (lf 1466523) (lf 7822131141761518780444) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 7084333445201925619756) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 9372081019704308629600) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351717) (lf 878307491996762156) (lf 8560226089090658467876) (lf 1351717)) (node (lf 46734412161093) (lf 8265006121918684200988) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 7527082325669036064814) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 85221681070094) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 963877534721294388) (lf 9076897076931306881104) (lf 1400875)) (node (lf 1679437) (lf 7084360459103108497438) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 9298023803242437673012) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293509) (lf 1130538757541249062) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13624270987) (lf 3539327) (lf 891790796242665480) (lf 13624270987)) (node (lf 1499191) (lf 116561319460942) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 8264952085320225423400) (lf 14295916741) (lf 14295916741)) (node (lf 16577880243) (lf 8265105220901695832128) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645083369476) (lf 107212987547678) (lf 1153029266142167052) (lf 10182981059645083369476)) (node (lf 8389107741) (lf 9297915703657241051164) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 8264952087519248678956) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 137999849668616) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855906) (lf 1144008871808172067) (lf 1153055656166457382) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 963856087936253980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 7379562416274619760686) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 90170355646484) (lf 3440925) (lf 3440925))) (node (node (lf 59926403915789) (lf 954863187500105782) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 9297978755151535980574) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 7896161325630509187124) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408207) (lf 1130517868833275972) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p42172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd54022837f070200a420683ff08ca4dc20d5c1590b7e4d4c3368227052a06aa9a9cfb31f6a178c2f2937322b64d6c029865b0aa2458c2d99352a6e701dc1aa804506fe0e0420683ff08fe4dc62758139018d0a5603b818f01910a4e149829505d14dbe431882f0abd4db60ac81a8877b17041de85970bcd4c163f48643103a21422dcc5b926094dae10b8642a6d30d34019836ca6cf19dc38586a4a6cb19848b453638efa1e229b0c1ed05d10e5e2e0835707860e5a9afc1510b76062a9aec5e90c814d6e017912aa6b308540c45357801e007c2d0848707014d563f188610eca01b29a9c06d069a1d9c3b588630f921f643f5836d072211bc24584bca6a320743d1534f89b6104a9a6d2e310694d2e10b8188a693459c36c872522d149fe032927e8f3b0d543ce5339851a4ce29a3c5b709260e429a2c83d268701b414fc81d0ed10a7614e82d5053d4d062ca85e6a5b3053c96c533f8d4a094c354533982a24ce299ec1510376062499dd2f900d94ce62d7805b03150e4e1ab8392a66f0544074828503164cd608687a10eef213c3bb533380c60e5a13ec17104f309f41668278a4ab019492a533189460e4a997d32f1bbe0bf4679532f85e60bb41778d00a65b135426783390e5d05f60ab804302f91abe05c80bb17351aa635785650d514cae34786931cf54ca62d28184a64f01dc05153258cee1a9a991c6770b421a9a990c091220507fe19a829682cf053c01b81ff02cd4c7e33b9312818b01dc062531d80ee029a98dc6f90dee1d1236ec6770d551b6636c856d0db94c661979276a62f03240f38077041d1f1e43f82c90faa1f1a98ac8790f7721743dd53138b8a1c9436b5311841208440f380a4a61f01dc052530d823a045c052530b88c61a0a984c077018d4c1e0ad81e700514c16143818aa60700742bd53018b760e3e1a7838ea5ff0d3c02f8390a5fb093c17452fb82b217242bd52f9819a1d923cac79510c61d9a41cc8390f5b215c3d652f78bb2062497ac0cd10694aa600d92a8a5e70ec41d28f0aa5e3079411452ef9fe209847c752ed88f221ac403c85d100d219e2bd86fb0cfa13aa3abc8670eae208429e52eb85e20d1242dc86b0dd61d663ac885aa5d30bcc38152e789e61c021b5c34d06d50e2e1a7838aa5cb1e4c971c8610fc54b861438c86a5bf053c0b347038de61c0a96dc6fb25b54b761a6858307560daa96dc67909d54b661308585007605a296bc6a10e254b561e784f107e54b4e298813a815b14cc19f8730815302a400880aca5a3141c1b88414a59f1be429786d10e5d4b3608a8327017e04d2965c69d0d2e15ea964c6f50d6a1c6a963c2fd0c0e1c1a962c82710521f42961c3330e614b0624c924b0f151c5628687148e9b1bdc38987150cee166c2bd474b801a1d343a552bf8be60f7295ec07b07f6029a95dc53f0e424ae68ff881ea56f0cf439952b58b2e0dea959c58502cd4ac619c872ca55f128c1cc52ad823e4aae29b814aa553008406352a788fe120c27552a584ae0ba2951c50708314a8612782988e671be439947bf909e1efa94fc35502ae011c014529d88c213aa3b7c8630edd21264308848a5370c040a54f779ef23ddc2755299a52a20da94bc5a5008e0dfa3efc81d0fbd4a564318794a52719dc36d529187821e6e2e0928e8ea71d4c3cd4081823a0202926c07f018d1e1e9268786872b0d5c1ca528f86ae0e5a946c5c72517173c115527f86ae49fa944c16d00514a1e28084f51aa949ee93d8786a50b18d41175283885e1d743c6520b8cca0d2a3b1c7630f0d1c0637987009003482c40052818df206ac2e485cd0e6549fe2e78396a4fb05640d547fd8ffa49ee43a881ea4f304f458f527783ca08ba93ac51909ea10bc939c7630ff949c6278853ea4df0d5c1cd526da49e14fa935c3570b9e0e6a934c1590b9e06aa933c1411d09499639a92638e7a3a12930c4610911497e39d873d1ccd497643a87fc8ee3213c3b8484390ae210a92dc6770d491ede31286291aa91d863b087b6a4b31bdc38a525790c61f6292ac5cf0351494e40f880b90ea202a928c77d10411d763ae88008ec71d8c40f853ea49f481c410524d90ea2192407c829101d492e3ac880ca49305146025243a48630440a28ae6a48705049215247860648a2922c7b510ba1dfa921c13d16c51cb637c872ca4831f644318836a47f046408e80c6a47b1a3c17c870490e71ed442e886a8f6321cc43a87b0a4770794115523983ca18bc0b78208a46f158436b52358ebe21ba919c0830bf648a2918c5c50dad48be8ff8864a45b481c911c2f7244508ce15082dd046548ae0ad815d05d148a60f2820ca44f0b3c11552258dee0c443188716905b1bcc41652238de614043478704a443483c1a2521f8f9a1df6434877ca43b05ac1848206a4370bcc1778d2e8f6721a43d9521986b20d6c275521788ae126290ac24f2427079418482e8a423044c2808124a41f481c3e6520d84960a42416c5010e091e762d08380819b21843ce40cb8196006406647d38ec21f4a3a4c749105a157a905c85510f51eae42a87aaa41305c40ec520790d2219a902c7cb240721d43c3520190fa1e3e414878ea3ff21d443951fd810608328fdc309041147e643988750f951d7e3af8782a3ef044c27a82f1024947d608a851d063a04ca2a1c3d7082515062a184bf0a81) (q (ReplayFast.packedGroup 6 0x564940483186aa456a414c05f26a1209e1a79346903b017c92a414f829e4aca40dc6f3258d206637b92d6902f1484964481588764b52409c73b24c904960898124826b045409a47098de61c220b4c14f02d1049e08981268253044c094412182260482091c11302450da61a6836886df0d341b74137822a04da099c115026504c608a8130831b05440c64391869e0e420c4c15103111c7637a871c8e471bd4391471f8dea1c7a38dc6f50e351f56379923c8e0b1bcc382438d869e0e32383c6f30e0d1c8637a87208f7b1f543de47918faa1e423c2c7d50f091fe641488268f9320a43fc47558f921d523a8c7c90ea11dae3e4876a8f4f20743d347e9903a1fa2020c85500811fde42a87f68fdb21543f6476d90aa1db23dac85d0f691ea643487a88eb721a43ad474f90d21d3a3fac8690fe91ebe43a87ae8f7321d43dc47f1909e21621eac85707a90936431824c83c7218c0f1474790c21d1a2afc8330abd1fbe418855e899b206c26647c5902e13323e1c81909991ebe40984cc8f53205426643d58fde0f523d3c7f107a90b263e282c88eb71f0c164424d8f5e09320f1c7a703c51d563d481e280831d6c020474f8eaa0102006c74f00191d1e3a3800c8ea31d4400652d38b8e0e4a967c05926b54b3602f935ea5870d5c99952bf82ae4ca295dc6fb2615059e2c58166a56b017c980529782324b4a935c359257d1c5637b8714a4d3149c966522583924b6290ac6f9258545a61aa92b481db046c07646838df61a0a0f8c15b03e11cae37c872a8e5f1be439747318df21cc20d3c159034d06960ac81a487bb0d641ee412d822e04b20c2c1570309060e0ab818282ff055c0bf418182ae06020d1c15903450df61aa837c87070d541c145f98dfa17e2389c6f70e251c4637b87108e1f1bdc387439986ae0e6212dc15d04b511b61ad846c8277046409d47178dee1c5a416c2ff10590dfe1aa837e86f70d541bd516786724b3a056c6f9015945960329268a2c70d5494b515d8a1a48928adc40706fd084616e82d70531082e10582cf042144ae0dc912aa2a3171c94744a58b3a12928a5c33524291e0e3c182c910521f123d2c7c90f4944de0e685d88ce71714339512b82a2085c97b45f1899a17c424c5113a69a1762845c5cb26613ed623c8fb3904220164348804901b00cc036436d869a0db20c5c15103151c9e18682e88ce71c9436a44a78b364d9a1cdc02f00d90a560a8934a8013002414a91510ce6422c004839b075e456c1ce829522a20d5c00484a70732172c39344a780124d5c37391648737422c14a912b22a20024339913700121c9c0178009039e013c03683570b96129c8a5806507351da624a84cd0be3203442e8816894f00242d78769103a1e8c2f884a6907f01ec275467389461c9a2f8c06324dd154e2c185a90bb1129e9ac9112852b4574845805300120ea42d6834f094e073c14a8391091619cc3b587690f92207441f87a30aa6452c9af827f22a205440c4821722c616e49a44553a2a200242d6834f0722122c2f884b90aa61c9e37291668ce7014c00483a9039e19ca2a9c0090bb21b9c2be857f22ca154c8b445f182b200242e98fb51f6624b437386e522ca459c8b486770b9a1b5439387250cd61cec2cd84bd0af6120424285f109d51f8e032926a894f00242e981dc852b00241d481cf0fc621843b286728013002484541ab894e06aa004c2950012018c9b8482f8c86157c4258863105d457e02d933680130a54004839d0f36457a957c51b25750a5614a908a908317a4321438190c6210214ad15d052a4abc1c0484d90ae21329a9c1fd0b120fbc9ba533580a603a4874c28d09264cd49af4295a2ba0a548458381a2a200241ce915f074607548ad85970bce16fc1c09166852b0a549b947c190ea1f04164438180120e748af83a322b60d542cb90e9070201149bb50e9890e1b8c8b24295a2be00241ce908b0746456c2cb8fb51f66037414a90e8801300249a9806326e74dcc8895353a6a600229acc151036e4d629bcc6770da94dce06b908a8ef31f243bc535b8b6610ac1c75353a26e422c8ae915100964d6c957914b03764be603692f924a94abe0309370a4ab0a149af40098012422a8b0c15924a91dce1aa83808aa74d9c8b0439790c21dca004d15f072e0022252c355008a1292004d37322ba002406b80dd222643a403b80530aa64d6c036876b0eca4abc3e4886122961fac429877326a6459c06380c9025e084c113913726f209fc08480e922554de68b185570aa60e4424585550db21c6432045b982a216e29bbc0dd21d14dd62f4860c801300249b9c1cb22a14dc606b9112801300241cb915ca55f05443b4881d0f464aba9a8c34f051a4d1c9af93510fd10026004916700a64d4c3f188610eca4d6c9b2c05300d94d4e1a79347226d1f663ec886326771d9c03644a5881e0dfa004d3650011103620683ff09d506ae25284ea801306ac004914b26b601448a8933b26be0a1489b52af8312084c0644009801206ae8ae81a986ae16fc1e192ae801305648b085bf00a606ac0d381a904fe44dc0048673a6b601b2004c21300a60d3c2df87670ed61d9443187c910c220bc3f588530ee6035c06e911321d2089c8b185e90b6619041c8871909164c2436a812f0ce60424004855e8357035c06e9113035643a214ac07702b2) (ReplayFast.packedGroup 6 0x148c08386bb242d4f7e0c3828ea7630be49d88704826f0c8c29181070d7604dc14893dd8f761e2a9e8c50527a14f6e2e481a4a7b3193419e822b00c208ba9ebd1ff0e414f5623280eca7a71e1440453d18e7e4ef29e7c6b50e3d4f3610393cb8b3e060a9e4c2ff0a0217ec38353c782d609d298ac71f262a0a3a9e2c6930dd54f0e3ea8b34a7831a1413b53bf80c200a29dec62724b14eee3fc8538a7730cac38f93b7a40204d29dad2db0d554ece31e8720a76321cc13653af90ee4eb690387d4a7571c844008432a7530b7410453a785ae08229d2c4f90d1a1c129cec52525014e56346882ca70348bc38253678dd61d6443c5355900e11e29a2c32f045d120624084ea89370e1c24d53018d861c7a940c32523cb1adc38f51a5a34a0fca094c0f70251473e917871ea34b1fdc3c0480f901e21f28bec6b10e3d1f263e4886ea28b168c0bf513390d61d6437750d587ba13aa82ac86d0fee0fd240ec6b105351eae0c782288f2f1d7421747278b3205fa037c79700dd0e5e2dd818881cf1aac352824f0e4d01be86a935500de473c07385c7274a018c93784b323e101be86a905521aa47941d493a501ce4c043b280cd072e4514037841d22fa089c10f827f274a44cc9b3812f019501be86a91e507524c043b29145019a4e549d280e700de09fc10f917d103a469210fc061250101be86a91e507524c043b292e30b5a45140668391071e0e5c3b3834f272a4e940738635259a45f4030806f26ce44ca037c213015e04bc9348103064e033c3c6806f0f561d2c0a9821ea6034e5403690d4a4d716142ec51f180c645428f6c477260147ae3ae87c2906316941e2883090d3018443451d9850a0ada8dfc04303010f1e2d283c68f2f1e5c073516d801e060a893c1d30305444e0d3914b26d94436022837ca0b31694023838280f701ec93547978cb647c22fac5f503e115f62b985630d5500de2c285a9270a00da073c0e7273a44321e3c0470ee50f06250849f09d5039e1e091e5272a4354073839d07620ea41d791d9239e46fc02284070772458c1be857d0b4245b423791ed006244cc8a2826701d21e5c0b440e7a1aa4d541e091e501ce45b42c2934523d616a49ca911321a9039e9a2939521aa039c893804d00da039c89383c7239e47ac1e091e50b524e543b2829f109220f48ad85d9237e15542be93370772108c8ec40e78086055c9a283c7239e0d5c1e091e5272a435403b80630052039c984812f270201b43b280cd072e4164245810b22894e0686a9355809e451282cc06321aa032493782130b9e41629a2c3c7239e0f0486a8031006645b48df85a50cd60ee61dc8830a617160c889d3450bb1416620e917ca0af160c9d343c7a1aa0f1c82ac02f22650f1e1e391bf20ae41548ec5057a1aa014c8f583c123ca16a49ca841f26aa0e3a82ac3c50a9e101c22950538b52107c88943c7a1aa014c9ca87d9078247942c190d500a6020c8f585a9272a414c82b806d0eca4b8c1c78391084a10a420f93a68783435407191d90792435407191d901ba44341e391bf00664e941e091cf27024e5482a804322da164482c836b07be153c2295059a1aa00cc9c080530fb1415686a80e323b2037488683c7237e00cc9d283c1239e4e04029939500da435407191d901ba44341e391bf00664e941e091cf2702014c03b939523d6416482a87670eca495c94a80cd052a45f4030937f22da164498543c78b2e0f1c418c04510614e9e1b6836b09ee115c1fa87f70f854dfe0e9937e852b16d414a53a5a1aa035c893458f84c6163a9d1c59106d50f062e083c08b1f163c0b453a187ae17e29cfc24f05351e5e3cb80fea70343549c083a3008a46fa9cec0dd21a90f061e092c2a737173c0d35381a1aa0e741d383a327014e5686a81cf273647949ca91d8a737038c86a5399874a1762889d113071d4e5e1b592410bb14e5633391f0806f00dc0fc92dea72700f413081688317016c142818aa723168c0c1538f849e0cd414d538d8ac24a3a9c5c56103014e261849228a70f16640c05385a52a20dc2ec53838fc21d4c0b45381a3b246fc2cb8830a6ff170c2cc937da6da069c0c1914b03014dee2d28182a6ef0b5c10653738b4a06023cbc7710f2d4c2e96f836b03e64c2a02bc5af00ad10762d781bf0311105e20b84d3083943a62dd805f042e107c8745281844e172493e4869844e21a28a6d28122994dc619b829a88d711ac33f80eca6cf03a4084535f903e14f29adc785024d4d66196834aa6a314f43d48820a69b093c139534b8b9a069a9a4c25725754d1e0f6857aa67b03b401453378432190a999c1b510394cc6237803d06d94b761f392dca6530ce417452658b8e49ba02bd26500ad4c2e1ef80a6a29b00e48a653018b1a0db21b4d24106d14bde2c18856a5eb16fc2f351498b7e4de243ac87522a606e48a452d989c2105296bc0710e954b5636d86d5066e4b26299813aa58f04b40a5408187b20202119c33504654ace16e82a0a50349048ad5265a5ea456a92ad15b0b0600f441b925706d948f62d6838e80af015c10a85af0311456e2c185d88733171c1cc514d87d24b72874d0e9256944ae19a8298a1d31fac3d2818890eb07340da914c90d317240d348638ee20032430c5cf073121762e0839890b3014499e48578b5e44aa42ac57f226d213e02f90e89067))) (q (ReplayFast.packedGroup 6 0x3cfc7b544e981c613a47adcfe9247e3daa274cf7f0b0648fc06b8f5b09d2215e02888569eff038c0268357010e3d340218fab00ca0b8c16c923f1efd3eae032949f29463daa7aac0d71ea93dfe11781dd1dcd13a627484df09ae139491f8f76829f046498441118b0616bc2ec404d810e0444026802b006600c401780e31e2a045c08e9003015608147bf404d8f423c5408b811d009a038c0528f3f0146053c0f982050fc23eac004414f87be3ef4801404d9e2a1e84007814f1f5e0f7c02692571f7a038c801414f8086003c3d081f3009a4a540a780d72981013699d811d0232014c028804d1f9652747b34faf822e02a27d5c753029d04460438f1509d2137c26b84e501ae038c7d781111eee40dc79f8ee1801e48fa214c14f25ca0e3a088c5ad0f423c5408b811120064c34054802b008a010c0f98fab0b0a4e12088c5ad00a6020c3d08111023200cc2a98583106e20d492b92e306d60e3c1c883df085210949869057001e4c247704faf8f423c5408b901f202a102479f939b015200ac0218ff903e63ebc2a99299029d400e204840f1ff93fb643e93e29f7b160c1b54f579eae4b3c7de4fe98cb23c527e1c6d109513ede93687068f433c540d68fc31fda3edc7cf94890f4201847f44fb7839e070c7db4fed9f8606b40438f111f3e071477c4fe99f86073c06b8f6e9faf073c7f44fc39f8606b40438f9f80863e7a7e1d4b9038619847e14fd38f423c4477e81bd1e013e8e36882a09f3f167c10281809ee703dc4644f3f88124c3278acf1520063cfc819939b010d3c567e98f9f00c23dcc06b8f149f3f52447e98f1500663e8c7cf8fd71e2a406c0db804b25f23fb27d1cfa31e29524678a83a320363e8e7e980631f454e6e022840726194cce17182d1022e047405280a9008608228ecc3a3071d3f4e78a923f1f47035c7b94f4d823604740ac806500513cfe0718f149e7712ec25883929e6f14a409a4f3580c65242798c50105fe1c1a796c1070d863e8a795d20506893b9e032939a90c71404383484f822e1efe08c814a8f4306dc0e78fd2856f1e14438870681ff0d040a540fd90c603fa043c08701a6035c7734087a912021c7738f2b2942018c0308f3f1e6a3cc40db8f3726661e843d187bf053e3cdc02581170232153c0a583411e5a4764017826500da3d341ce83a326ae3cea043c0dd1dd60374a4480611dfa05440318f09069e3bd40708f0d00960b8c168811705b20b7c08c854f295e052c7778f01052e0d040748035036a0a14999884f0f3e1e84790876f0e961efc0428087056e03f4583826508de08342538f1ca2bf16ec8af54c397aa02ec61654c1a47e3d5aa5fc5ad22b552f61318c48a977198481f54b98cc23c927f4c1cb1fd152d61518344a2a30e748a894b9075e0ea4a5a54b99e120e847824f6b81ae3daaa5bd4b7075e0ec47fe54b79e1a0eac782528b85c60b6408e8119019e4a2c96154b5a9463fe2a59c5730c6552c633294af85a2045c16c81190a9e0d2c0a554ad8cae3c92a50c0dd294152ae0298390a95317bc97d44058b3a0f14202837ea94f071c03654a59616023c69354a3877e4542a44d4891dce48fc0698eeaa943038c7a1548981ba5222a4fc11d0232527611380ce908b21143ef836aa937031c11754998a3a5132a4bc5c3034d5256251829aa927085c7bb5491823a0464067548f863a0d12a46d48d07d60f9c79d548d9e860fbc7fe548b83f2522a9c2d385029d522e4b2808f1119522608e811901ae031c79548198a120c3440c54878322064c93754858126049aa41c18f03b5520630a86210af551fe27992210e0d51f60c985d0a8f71eec3e754798dfa17cc275547782b60564114547583d608baa39c35506b2104aa38c4f107e951be30f86130af551b634c869f0af551ae28d91e5257214f2a34c56d0ac21aaaa33c625083551960c781ff03b60b7432d822aa8c713d4a2451e5864a4792a30c4f52892517e928853ca8bb110c28c945b89ea5166a249457a4a214faa2ac0b9088604d4a29d27b0a8151462d08773289f0274096544d826a512e93d853ca8930bec0468126a88f146c28e8c10a36746cc86283a3238551161cf83ad2141510e1d683ab21a551068dd90b9076246f2a1fc18f045950f60ca829ca8770c4c389543980f613aa9ffc51127fd50de03184a8a86b06440ea4231832a0752116c23105ae08b240dc4f124da206aa19c625082550c622b87aea85f063c14e542d8e7650ae326941ea8531b4414d542785620aac6e15425831e508e108822aa78b0ac49e254218ba61ba2a0fc33d0e61507631a8187065e08aaa0dc5a3030150662e681a4a82f13cc3ea541588d203b2a09c30724b1504603081a2a81f0cac2948720a81b0bf417d8b6ca817167c0c047c78dea1adc12587c70e3d502642d882ca50b02bc942417f8b3e05faa03c18f045550162778538a807168c2cf8716a3cb146c8f2540182c209aa9ffc31324b14ff627e881aa7f71a549d843f5879e0fd29fcc19b03fd4fde31186170af54fd618f93cf8a424f3a9f9c31f0e3d4fc617c86950e094fbe1288272a39f148c19586b5239e4e529e8c31127a14fb60f2833d045d4fae0b58272a7d3093c13b43e18f5e201c1f08478a7cf483c382476184da1d8440453e58d620a729f1c52925014f862708418a42f12c425b8e591cae) (q (ReplayFast.packedGroup 6 0x1abc6604383808a0e0aa5cc245047a31b2a5bc67d0af552c603e81f0a95f02e42938134a95b18d4a50c533067e1cca9dfc6510af511969cc8e0d1bba1194a3f85fb05e618a46f884fd0e0e21c43e993bf067a193491d94a129591e86364857a88cb37747069399277e51fc326833d05e6079491d94a1295a1f343be9207274a38042328df1089a50ec1b88417167e020c3d0446583ca48ec4f089e509fa10a43828b3f0d0a0c3c28592290412026c777908b08ca19ac1e28488a9430ad415594a0a95b0d1418c8245294337340c78c7ea93f02441fac43d07e952760f493a0a9230c6491054858fa60d12a3fc24319fd51c632685e50cd5519e2918134a8ab0c7409a54518efa10a2a1dc30f01420832a14c64f27414fc618780a124514f1e05c8134a77f08f46b35399a732383a9dcc33705d14e8e0b5939b9df209ca9ccce87048a090c66b8d57272717949805385820e148c099538382e607729b9c50128914dc69728668a687091411e824319ae36f46ab816b03ca47ea99dc1730af5083e16e820ea607093c9b8530182d6077297cc30902f24bde0f28208a5cb191c325857aa593091466b52af8dea4aba78ec32f1e394b06179947ea57f1464a2a529989de11ea829c3a520a54a462d69398a29b0eac8a64fcb8b423f2a8ecc05323b14a2e19c9428a4e310eca3852278a1a519a912c5292771485e1858276a4170c249e34037838a00da126c15504991d560a9875483c7054c0f143d586a20f523d3c3510f4d40be17d902ea02b14a480a4fe9864a3fa28f6c2ff0f410e5e01f93a280bf017c1cb515189f24fc2893c03d23d9422e2cc9126a0f30d5c845482780ba209a420c42b0b6608644205057808e4dca81bc511287521860328860a067011c95f502f89fe521280fc4ff068a487ca42501ba2c61294103501586561c7a801d207278220b27fec30d0d4209da7fcc18f03fd3fa629093009f9f14ac19c872e9f970dec28794509f5713eca244f7f8a52480c8ff813305121c7a214c4ff08513dbe28d853c9ed70794187820701360254a1a80289ecf3d7c2bd86fb04a6484a7b1c2511ddd3d7e0c9864b24753d6e13c82730cf609442bd864b1ddd126628e8107093247d4260944a9eaf1cf490a4f4d8a2e13d429e4f35a58204ca792c2cb041103f6038803501f93c76913834a9e3314f4784d2b90e3d1eae19a87aa9e0b14cc19f872e9dfb0cdc14b4ef985ba0b3477ac16b04113bbe115822f00ee4efa775c309275209d242bc2f327491e862808126883b0ccc19f8c03067a35fc72a92690f16492c20e8e5b0672485c70945ab85ae0b2c274c629041910762d5833f0666300c18b833d1afe02dc28e81352406207c29b82cb083a13a460180b70a3a04d4901881f1caa110c29f45ab867e0ccc95545918c621c52274c4ed025910a60478126883b396c6bf8e55088608dc68b80a124e2394a204c33d0c9a1cb21ccd31b20810b6619f92c8835f0ff420584ea8313166ca54414f80a2107202dd07b035e41e202bc11b023a3d6a026c4a30db100ee06d8eea80573c5402687a1029e0e7401d83bb1e0a0f0c788858306ae015c7a6802b010e3bbc0218ef908123c741df805b1e3216a42a99255106e11bc94a816904ba1aa4385866e80b70134a568f1480af0eec78283c31e220e7477e85af00ae456c7758835019a3cd4109818900b63bd20a7c14f009a021c78a84a500760b6478894b1296d0b6604388571ead053e026808700763c541cc8f11029e215c77594b11e1a0d5c17182d91e9a3bf411482150caa3c642118d908733013478a8087094a3c1401d87a109d2160c0078591106e154c2ec8f190b560e642518f2080773c54168811705b2046401d854f2416052a01dc04d007610a478a8087094a3c142c18f090b5a1e847869399106e13a42c8d29500863bbc77c92251e0113a60438f571e2910a6792804d1e2110268f68267270500ee1ce8f25009a3c5401d80871e123c4477e805f08124e6c32c8f0525ee3c62204cf25010e3c5427483ca80770e74792804d0f423c5408b80871e123c442d6803b273610247ab8f050152010c8ad81f31df220dc94a859080773c4478485ad02b20e743d08f150236045c08e83cb1e1a0d54022840f005202ac025806103e608147758eef1df2108401d84288b2300fc2c892de9e4b3c54330804d1e493d5e08b811d01463cfe31480a4829f018c0a7404d809a3c540438f3f1edd3d5603093089dc3007c981404d801e52240218045005601343d08f151efe3f2c7d58ee11ece014c7af8f551ec601b43cc876525c63d5a7afc0d71ebd1e667b593430f313d9e06b8f669f97013432a8f149f5f137c16c87370e613eae0079489008a198c7d583a3075a40527d5cff9074e3ff27bfc04d001e4a447b7c04d1e2a038ca5d4f6b8b224e4a42bc00f0f35013678a8087009a0e74252885707520ebca5b8ff91ed6003c8a8928b1ec53dae79f8f149eb7055c0218028809b013442bc0870232215c00780d726123dba42bcf1501c63cfc81744e9808a103c986404d81c6021c2748f6b1eb6021c02680e309d23dac1ab88571e9a01147d54857810e013407184e91ed63c5408d811d1f564a7c7bf8009206e3f3c2c288569f5748fc7b1c0d71ec53dfe2ce83b89ed73c54801800f261913a6071804d010e3c54274800f00c6) (ReplayFast.packedGroup 6 0x53427bfc15d29f13d6e0f2833d0c9a1024a7185cd2475231632680ac80e7544c18482c7048a01cc08b88c5049e0cd48a5921704e61bec37e85a302ae05ac4a0857b25ca067491d48c5863e079418482f3118a05ac90e951104f20824139809b10ca21c42cd861702ba0b543e98f5b068a28347bf813d121d231618494e905e6323c65b84fd027a2ea49428705118a1a1416a9216a50b0c7ca9c48c5861253a465b84fd127a1c1c38285fb0d0a4be490b82e104a653ea039c31f05e601cc1278ff9049e2bf4aa88877118945f6a0792851e6d231619a917d198101ce18f81e506120bcc039816b243a082404185fb0c52185c311802b29fa1c1c432886f10e21d7c3e991ed2a660d1446488c51efe3d9c19d8ae280e70c7c10982f315fa01ccaa6d51d068953eea8889412a9a4b942fd94faa2fb0a6c292917caaab020caa9c707246a47b2aa8d2070efa14048f687070106547e2fd9388aa270b1c184951f022e544c5608ac5048a4d0c66b86170c4605ac7b3954f85aa09caa89c30929d2045c17986f9067a1934a8994fb245617ec30b8623027a5374122954d10e21f4c1a2951d1ece0aac506554d8e0e544427e8cb6aa3f0bcca8f8b950a024d0c2fd86290e0e3afc437875f0851547e16381e505e61be419e864d27da53b491d8159048a544ca8f954d10de0c64a6e875f141a323ca99949f013e4872aa6c64d067a48ec0ac81e506120bcca8f886f10e21d7c3e983452a3a05ac90e8209010617ec30b862323da00ac4648f66aa3f547c326833d24760794a5085cd2a22538a163d4db058e093c184827302d652e2aa5c4fd27cd532e37e81e905d10b1e16394da9d6352ec79b4847a7c62f023aac5291d610b1ea65884705e61d5411e8dbd1af22f5c163953990ca21c42f5cf7f29090b1e1799511297101ce280830903e61f34163877d240e47b4214882d0e0e01cc2c385eaaa230c240b59510a9d30284a74552384a609ca423d4db0dfe0c24423824f2a72548c0a54847a996211c3aad4cb027a08f46bc8b2b0a020bcc15583450f9a1d54a82554999d64dcc595554787524652aa2c441070e10ba423c23d1af22f5ca5d82f305560d143e587cd2406481c423554388a619b2423c13510ae211c6d7551184e609e477c86852a2155060b581d6aa7f2ea4a9e8cce908f148c2578db48eab1f34903877d061207cc595882d23da10a4163868b010a17ae2f58755108e1832163c7cd0f961bcc089900304921f0210dc2c704360a3aa92c327026954169038706a9db046c1289212a9bf140417f95210249527e0619504a73305dc13c47c9a7fa1f24a4f44658a1e399a09bd4df026e3484232939929e1521e12781170616485c13985a329c2060495b80432a494e66a8a94ea88cb537c09b8465273238746908e71046e3624a768c0d0172149c19181350f121df43fa9373293e2d7c733830b0a1e04b4a75844d0bca51c40ed840f079612cca43553ba9d6348209bc465273204dca8995232a7554f605b832728cd542677e9509034d54ee1278309029654e619c86f902323bf417482d903ce54de03080c8826f537c23281372731548691a882c826f39c470e9393193a1be41569537181a02e4a67833d0c9a0794a9093ed27b24adc91f852f242639fc1248136aa6f14cc19f95370c9a548495b5537a726533aa9ac23b1b11537e23294df29b64e4ca5c551d856a5472a99cb4f085238caa98cb2b08523672a97c177261d0316062800f263954b63428704aa570c24a94c20104e550e609580a12871549e8018788aa470c2419c824f0df2045c90b82e904e605e4100812d0a161a94364829aaa2f1a9413b54fba5f253eaa6fd51727321194a919527240b090c90253c797fa38f42938bfd29be04d2902d4dd05e634446a18bc10556149c1a29205278d549e326833d061207949f6952127b2052c95b93092a4b133c09655238c9a528419e82432a42344415584b929a954860f2923b0b9a4e4ca71551f8c9a07949f693d926124e2490e85fb0c5232dca608cc115fa53f43c0808f0fee0fd2a8ec2ab191d546e16e822aaa331a143755517a7321194a8994d12a2b1794a41437186e2105aa89c24f0c9a0cf437c81e524264fb49ec923ea78f2f049e38d42aa2317ec381549f89fa181ca4f550f88ee4952a86d3092439542e18d831d17ad20ce419950980c20b62a83c2dd059e0b8c9a35505818200a2a81c2530d0554064b989770af553fe20d83c5083153f627e850116ed53ee0f28309247608bc9c4820902b201dc030933302d605dc9be92130ade53e61288028a9ef05e410454f5822e052aa79c309242648ac129857aa9e3348411b8d88a9db0bf409e94ec856f0bf428082b726e553be1fa8e70a9db2d7c9b9878510e24e9425c8e78a9d7090464e54e98a1e04b2a73c68504f51e8636787a0a9cb0644061822ca9c708aca69822ea9c30cf437c86cf0d924d1e915934705d1537e71e80b917f9537618e831917f9536e11e94d9848633aaa6bc043264d532e18d94caa9ab0bcc6888d490632488442b53c7863a4f1aa69c06126d95346122824318b1533e6c494cd84763272a65c3191af1532612982e89d6302dc09a4b87970e10a475854c78aca158436d420f841e09eaa62c2e9245607a42bd54bba976369c05c8bd6a98332dc2148afca97702dc05d8c2e8d5f)))) (q (q (ReplayFast.packedGroup 6 0x1cf488dcdbd0d6e52ec88d5595ab2a56960b581d4aaab05ac18482730a020bfc16e8ef9243a17ecaaa55a38bba15eaacad5952b43093c14b553f95fa549ca9f559f8b7e1ccaacac14524c60504184834b2b3e35e45eb8b2b0e7a36f435b93e32b2a4892acfc14106120d2cacec23b191e1abc5d4873d2b37335caccc6b72449565e0a080caab2b21dc069877d23d9564e0bc859504e907267fb904d03923f12ac8c5cd00c2069aac4c5bf0dad561e23684eaaab7148c1958fe9020e556a933c329279d453e8ba909d038e453a931d26319aa2afc55d957f1d0a499c19695892b0e563e0cd819d2b1a1bec37e92f90af556368a594ed023a00ac04380290bf6027c9995589a4ce093cabf8e85065a0a5aaaec057010d553e0f28229247602bc31a955d1e6d499eabf8e8524c6499c62095891c9a553c184832f2b09562e2e1822aab133354ac3c23b1b75560e97c86470c96560c972526382d60c249a69262ab0b1cf41a55263a4ce310472692632a9d560e37d94f2aa9f3b7c35b922501723b32931d54f2afe498aaa7c16b2afe3a14184954f0695499eabf9266ab034be430b8f66aaff0d04039555da402503a7adc33d1eb5553619d9212a5f3188c97c551d8136081aa73c33b0c9a558ca71541f8a1604b21f5c4fd07d61c1a9e3c33503ca0c240b5818f041248ec32a81d6a737539c41648338a660cfc4194f6b85e61c12111c6d10e6501ce12180731ed6088c9cd94db29a204f45e0897312ee0c7c9e386990d3e4b94a8e87cb2a9a093c19a943f031e02bca0f8298aa9b2f0418f88471a2221e415586b70f760d14abf9224aa3b2f0490191ff1e6e211c057943ea737045c37b954d22960c34122813d1dea1a6434f955d10f221f443f87bb0f1e1f4c9cd8245063e54744a0893d191e2ea41a292e50d6e3cdcabfc2bb051e02bc0c3822caabb0c349cd955d191d5536186939b297154ae0c985dd03b54f1e1868511025a485c13c90370e2e0b5416e80430c4a195c98e822e9ec72f043aa8cea9deb0c349e347b7822e54ac17440739ed6088c0398f630486536ca688b152a9a0c7c3db8d3908521df43e68345055655f468847b7861a14343db87170d423bd4abec24f1ff1507e35892249deb553418f8d1105560d143e587cd23fe1df477a8b4f0d6e1c7c2928b809deb3bd4a0f94490d6e1c7cab8c5251a85553617882ef16293d8e7b582230c4e091418686f7063e3d8cab694b915fa32dc0f2938905e210a41048043261a1df48a587cd2a993d8e186939b22ba1a7c34c86a10c4e0914186831f2972250457e893d199207949c492e505e213ec9d082090106010c7b1812728da1df43e683452a3a06740ff541f897e13ec38f86b71c8518469b187548c1f18442aa860ea7df189c77c421b84361c727b5c0732ae2507c1858073157e2aec122823d19aa36ec0b593ef1ed555ee30a93a0aadf415c13c54e18d6218d4391548782d6082aa0fc0732ae2088c38c874500e6213c5c982f1047a36eca0f8e4d049e452c7fb82b5029654cc66a541f863e0aac35b83450f9647fc38f85251d994f1e2888279025a081438b53438ca24ada7adc6510c9e53ca4d4c6290415088e039956f1352045c1858f5b049e485c13985a3278e452c1118511025a010c7fc81808447093c08b830b2ade0cd4174914b04e6485c2d18edf157e538414c818f0446521a7adc9a900e64f1c9a18f5b206e4ffc34c86272a261934204941f0a5e1b6c2e685bf03b653427adcedf1eb655c29a1c245048655ec39a93430c4e355aabdd56f1dbe2aec55f8cd51aaa0cf40b594ed1ed54f1e4d4807329b64f1c31393ff0e6a4d0aabcc33502323bf4174822105b155de9b18428aa7f54fc6365575a4321d32ab9d363295d55960b88272aac70cf4328822b2a1b1734a504ef59a223eac72149a980e655bc77a956313525434ab2556f8df21bdc76f55639dea01cc98d95632a1a55c439a9512aa67063c77e550d8f7e452a9e3c23d1b753bd603989a91dea39345a78e4f061a0bc43268735015a55aca6e953326c64f1a77ac9a900e63bd4a869565aa2623140a55561a40652baa86cf5b2ade3b7a7adc1e5118a19347ad93d92a1a4fb277ac319135201ccab082f105560d143e6877d08523bd4ab287352ae3090c6aa4ef583ca091477a87352adf189c9a14ef586123af466a86291de955b6186939b82d6189c9cd556b8c4a1c52ab4c629041126a64d494daaacf0bc421455659dbe355c75f830d0c4a3eac2868ed50d421c5a4d4c0730612558c0a5823d1b7a26a44d68dbb015a189c38886450c9251b2ab1c073047a36f439a8dbaaac32e4c39a8b94aabb4f8c5d453b38a4a4eca902d203058f0c74a57407380e60b1caae9204a50b521443f4847908e3442902c073240a4a12aafd4af1d9d3d8e16a82dd1ec5481609e9204a50b01cc16392852abb093c7fc94d0aab748040995539903a4052942c073250a090c688831f05e654e43be87cd05560d12a9cc073250a090c58a871923da0374a9c5559878e555e26884e1083554e668886ff0e8a0aac85554d586764a5a942c2c7250a5354127818f1dfa052aa6ac07329aa544e1218d56a9ab0b1c942807304862c540a58d11063225cc4bb864d067a0bcca7282ab29aa0d143e69207105a1a14a88c27d29f6527ca3a8028a9f709449ea528580e6) (q (ReplayFast.packedGroup 6 0x14347b14321aa4e0c84acd5527864256727b1c6250e2d3ac68ff901486430c841869527046e5614a938eb106420c343a0871309da1c442fd956b0076355c194957b0f1205047b1557b807634e404787f507ea350aa93ceb106420c343a0871309da1c442fd956b103200ec6758d9d011a2e1c3c087f707ea369a7f6c03b162a08dc59548478bca076a190d57f108d086e19091ff0f72086c3e04847807653c4180958506023fb40a0957b046e00eca93824f108d3fb601d81411fd956760398d88ab3708dc01d80731a413ac67589592ab2b483c4165593807601cca78558f846e3482aa4c507082552ee2e586d69d630504aa4958f046e3ac25c3c2fb1f562e1a758d58f0d420c046d794bb16563eac3bd920317ae36f41958eb0ab1f0c04ac2803b06021d046758bc1064e0d2c1968846ab1b173436b554982825522ac0c24f2515552618095492b0a55ecac6824f2b015486a909372ab0b0cccac2558daa9200ecabd8237108d560e76f95991881211e6ab8f632402211aac0c2372a4f00ec6aa8d57162a549c7b155498d0a00ecaa447098f0a1c22aa4cdbb16565484aa4557b864e0ca46215575a9620ba2ab9cbc1011a2b8aab6c6452af5555619195729fdb36f45eb832b1fd9554e3bd832924061d527f6cdbb1b7a2f5c7f69548aa3b05ac13c54ef8c4e4bda9d5c53324314e662de959ea427487c1a2511b8bf653ba79ac6bb08ae1ede2918f34807700ecab687b69deb14949d547bf816e566474347b7a23601cc51a8a392a3a00ec37b955329da07943db8ef52732052c3df949f2b0608ba3dbc03b2a3a554c37b92130a22189c3db5213a236079401d86f706121efc909826f0c4e0822aa9d51d22360cec19e83352a6301cc88ece1d1d0e447460647b7861254c43db953585ba09bc1045531861204b2a67c6f71e0a02b429985c52ae952e6a5c94ceaa3b446c03994cea2370c2401d911b02d64e9e3a08627274e0d2aa7ac30902ee547288dc03b0612446ca66c32f29831d041a5511b828200ec184911b29770ccc931c7390695467e184869f0c5a1c4288dd11b17ae08ec5d4511ba23600ec184874106960cb46bc823b191d446e01d8323223631b466b87550a521e3c43e893d12820c243a086272ad60d2c388941305ae1a6434f84d30d6e1c8c31a919ea237446c01d5231811e048a88dc14504fe0c243a086270e2a49641a5871109a60b5c34c869f041208340ab8177014a4c3c012823b055a467c918911aa33f19b433485f90af6176c229511d8d6e184688e9224826f0bfc214403b8c2255fc01d8317065e0cf419d8c0d066a3874743911d026d45ce0e581cf036e45ca88ec0b91ce1184601d82d506124facabf803b0c220ccc64e957f0076184419995349faf1ad49124f1185fe4842308d57f0c22362401d82d5061209cc0b594cc8c2300ec16a830927d600ec931830906620c5c16b81451e2208ec5d48cd70c223f5a788cdbd17ae3c447f6c77b24063ac2788cb2b05fe47b478895309faf2bf417f91ed29823c4604184e88d5f44540da911c8393566c5d441379e223cda01dcfd72afe00ec51a8a390d5e072437c81370336563209bc6af0392193409b4f5baaa2052a09bc6af03ca00ecabf8e1d24c63f5c0e48719146a28e412e81371eb6396c64e94e300d6175c2e182ad214907267eb957f007628d451c86af2b1e00ecabf81c9146a28e4357919f0d5e55fc01d8e1d1d0e0724606832b0a52079411780af026a3c463c78fec839300ecabf8fd7146a28e435794f5049e066c0ce818f2b1a3c4464e931b02f252ec0e454f5807655fc74386af24c638747388525027a2d7caa9887725013f5eabf803b0d5e3f5ca7a5551861253a2a7ad23b146a28e48cfd4f52b053f5eabf803b147228d4357923b0232560a560d0d3038a424a01dcac10d5e498c01d955502b205144648f5b83ca0c240b582090bf600acac04f0d8d6a392201dc14106121abc1a58ac102b2498c0a2803b0336067497c873d1e22243c4648ac515120cac2948f0c9e23563437d86fd0af500ee357814502820c241a5926300761cf46218e4f1d9e3d6c5ca4f0d8172554c3c481349e033f5c78881cd1e0100ee93186af02820c241a581452aa22b040ac81e5233e007c030822f0cb6197cac18fd700763c328cfc14526da192c2e685c3263202bc8cf832b1e6e1e243c7887d2aa6564a8cfcba917fa0ab435b90a9039e467aac9d3e3169d3f4e1d090ba9583569418486af069605040f282292476564c560801f003a1cf432d95831fa6335aaa8cba9191e2bf46608f5b86460bfca5795510f112b067ad923f15813d6e0f283090df2031c91f9309004a081c0bc8f5aab2748ecaa7890b121e2ea432d8fd32b05553e195954eaaa70bfcaa84ac1958a2b04ac1553f85fe1404aa9470990e21c2279fcf3f040d1abeabf86af2a7e533c0b58a3514720c2413981dd04a63be42e193f6aa7f5694abf94cf0d5f0c24aca86af02d64d340b581dd0b8649f40a2816b061209cc007801905ba094c77c921d0b26029430e8ee08d5f565493181410d5d506678181cd1e251abe184834b028a5064127829b0d621abc5958bd7200621dc80a873d1b791abe184834b028a5064127829b04761abaa5dc3092b251abe358824f2a7e1abc5d486d1244a335aa0cd419282256746368d79055a) (ReplayFast.packedGroup 6 0x45f2ae2c1e5246621dc3c4917cab87057c13555bfa44648bc9e755bd8bf6105a3c3c7870fa90dc62268370ab6f1e144389222ab6b057c10555ab85ee13ec07b8124a7f7140407b93faab4f0c641a2523385fe14043be9207246545f6195917ca70b0c8c9c255738d1e54829eec68d2a414ebe43287d4a46747b49198706a6f714049d793e28eff011c9bd42698efe1ed413452118efa481c908826510590a46083852305224f74099552b8b2a1a9a152c2a51b9a0abc70e42a5854a0aa46ee5245865e0d2a136d24504d91c2628082ff0e1247b2a60c20d0412010c9c8511d80460054052487590ea44749dfc1c50386429288ec1c110e9446e02182729e1b1cd44624eb1970e3c347274b878d6e1aec76d4a358d4255cca72485fa6c640ba190ceb10f95072632793be80e71adc9b3403b946a217c01d94c100e6072437f8321102655f488e4a3590be00eca608073146a28e40e4832127fe40dc34c952b28dd00eea6083210296217c14594c100e62d7c01d8d2103920c3437f8e1d170e569c7b18e67223640baad3c1c90076348437f86a11cf23eac88dce710ef647fcad34b878642217ca60803b00e634845af808d0296072418688192ad639e47338b8709f61e043fb95ab22361c42ad5c30d2ad6399c40c8e7914720cec37b811924561a6434f8e71079e10f41fa83f30bf60d7c9b885e51cb5217ea60803b10bd569e409939d1d0d567698480630795560e1868276aae73e7c13c55718032003c05355398db246aaa98c025002e028aa88c529065604caa72c30d0d42142438b4f3786563cdaa60c321065e072418694c0a76f141c20d84e1091144f63bd91ff27c5442e2cc859504f1441618f8525068a47e4940485fa9a254ea3e4c635015e08b23dec5730ad61b6a0e4d10b03920c8401d80731a420904abe8c9c8393442c0e495a688cb1ef442f41c9a20a0b7489e910b03920c2c190803b00e604f469093b70c9a4f641178e7126121f24232812ca8ef173436d54758cd219bc30a8452a20b442cad381c9221644f49db830b022e1be49158321050600ec039813d242e348451c8e1d181a55fc17e94750d3639e49d291051ce151d6352857b2a5643ea9f3c6b7017248929dbd10b03924476039813d22394d869428720a50f4f9c1a2513da2160c8419d833d2a61442e0a281c8a20f056c0ac822aa20b1e1c83a50fb861646fca0f50f7a81e0cac29493b69eab08bc7aa822aa1db031ca3b50df84e655fc0c04723832608b215bc6c30e450a0e37e936083930c8401d81c9029601cc6908b5f048232741418e1d0517093ca994283807601cc6908e8526e61dec1208c9d02260bf43798a3514720c8419d9521056e1a140fb8e7105061d14346864d1cf25394a884283a3fe231474383250a4a1f0438f8283051644f20e4c1c906020c84197834b0e7a437c120824f06420cbc18093c1064256ac871c18f2b41437e01d8d57049e00ec6aa8301162a400c43b8321065e0504a9c8bc0a0eb0c8ca5741c986020c84197834b0e7a437c87181c90cb6197c83a9475028243b4043830106420cbc1a5928729924c4c87b910b21f543de37186e121ed43b6ae180db2209438e069808d2b7a0504ada41c9a1be090483a830106420cbc1a5873d28ea05048839571015e0724ac190ed2b7a0adc0fd9287065e08ac37186e121c6074c87b50ed86020c84197834b0e7a09040a080af039256d4943808706020c8419794c90456064c36b90fb056e07ec87681d322171b9c885557186020cbc117928785ba09da883d5c301ae41ca86fc03b06020c84197834b0e7a355458a82ff250e437c3bd812701a656dc0a09572a1bf0c04197834b0e7a355cab88d10a0eb0c04190832f06961cf4a3a80870d0a5674adf90750cbe195c98f806f03f607f48768f51220e09bc06d82e9044a437a83ac30106420cbc1a5873d0d0a56740a095c3015e034c83a55c3ab7e570cac1d5831c99570ea9095b5972a4894571507582820c04190832f06961a1439e959d048256aca3a9477045e08b416e81ed032609cc34295bf0b4656d4a908abf1c9a15ec83a9582ab6b2e544648ae30af6489483ac67701ae41d2acec03b1aaa355c6888b15105a2194ab8d1ff2ae24a02a3ac03b06020c84197959d2b764c9c05195b528ee009408e81eb28ea532497295c182e609e2a64c6fb299156ee0218278ab3b0c04190803b2b76567416e81eb2aca028aacec0a906020cbc1a5959d03ba075433085dd0bc6196c0ac822f27424c9c00b95230af55676197830102ae09bc2d18171264e028c1178025023a567497255bfab7a548472686b71dbd56f65a786b7172956ee1808321065e00ecada800f008609cc16e81412b7556aead58cd4ab770c8419795b9a61256ca0e4c1c9191d56de6ab95991a2156cead9822eab6b4c9c051801903d651d4ad9c2290b924db294ec507253917d603e85f4ab63144408b93ff299e17bc05655af8a1e0c2ca2755ad8efa5122ad5d52115f948de33b92370d4956a64078494ab270c2cab243218642564aad3c0731d09569696d86a494db29b45388028a37f55fc8df8272ab3f481c9d2559d8df60ba2acdd1ff2a7155fe13985a304ed55ee3fa880507e6132c23c5527849e485a9dcc24f2771536ea6d94f0a677485c13c825326753fb605b9224864305141908fec9ec7))) (q (ReplayFast.packedGroup 6 0x4282b50c1cf039646168c283a323190df6b50837cae27479471753bba77621f2784cf090a7d4f5e9eb881eae2308dc692570f8a364fcab86c23d048633bab85c2d5059609d2b76c1572dd954be18482092a5e0832b84c5110e2d5c1e18f92aeae0b13cc2788cb8ae0747945a8570189e613d45b656ff85ba093ca7156fd85fe348ab7dc44908962d92b7cc30b283d5bde05281772752446a242c25309094ee608c93b8a03f0bec80f56f58c4e5392a0cd4190396073c7f556f38ec63cdab78c35b0aee15bc36b84a8addf0bc409356ed82b60822b75c4f109de398ab4dc4f109de3662b3cd679048a5a6ab74d5bb26395ae623496b8adcb5b9458496e7847a2c0ab72c243046e2c7ab71d1e51ab15b861959498adbf07ec004510383f607e488156dda2c60dec2d08278adb747945cf56d98b2a166413a56d78b2e1dcab6ac4f309de39eab69cb63011e39aab68d24f0e094596196832f22c95b3e27a84f109de2dcab50c0472d415b3635b8b4cad9741bc07090a2aa6b0c24a9a56c989e213bc53356c789e251aa494c91d048624a28b9c30d28da1c5a84cc51b1e3142568b990990372073484a5099a2e642640da90a4ad8b1434209558784a2561aa59c5652965561e17082532b0d5b0e2878412ad83045c3a2931b0a2213aaa46c15729195afe28e876302615af60b88048ad77090c11e894ead730944076544b8a3a512c09856b78d4609d25bcc4f309ea13c45bc44858d364aea240c4850901531618494c4ad6b201423c566389e613d42778b88acbf598cb2f548d82b2075278ad48d1e295ace2cd86a4ad6316741bd43838b3a0e0ab39d673056a0aac5cf56af86721b24b0c56ad8a3a49b2b55c2f105de0bcc58b56a9a4f604cab53c51d289604cab52c091011a2b6a994c6f9049e4ca2b51cd0528c22d12b50c309008a083ab48d67f2d215a7e0bc85951dd55a7603095a0ad37090c5cc569989e613c46135697a70a35b2b46c2371b0d311e623968cad2b13cc2788e68a9f348aca7c82e8ad27175c1db5691976a5a3e11b8bcaad1b5a3411d823718995a3666f824118c55a2e2ca866aad1315b42b086a4ad0f4cfc13c56858bae1bbab41d683047a09145cd5683979608ec5d0568190ae0bcc910567f848608f45d7567d8a3a0c74b3dc53f24f604d2b3ccba104822ed2b3bcf2b026959d61939498ace72e841568bf0ace30aac5d9566f89e613c42778eb2acdb1124732544d8a3a0c74a26566b84ee19dca8bd57f2a2d59a63fc8540988f090c11e8245188d599e28b8494accb337c17e8d8aacc7327c17e8c4cacc315dc2b786daacbf32649d28c9ea2fb47fc90181e5066a45f2b2ec5770ace1aaab2dc31f063a310ab13c50925961c4a134c0f704d256aa431c2ff0efa481c8f688630106589ab19c6932c6559669549650ac93065c0ed56298b461a9a96fd2df2c52383296fc68f2c911e6601987988f2b01b43ca92de854b0a946478c7f05463272ad8c33f022e1be4189922b2b61578600895e0acaf004400780c6a96f4864a5b84ea8dbb1b74397565584b60ba2b29c17103a9594633f825aac9f092c148c323052158ee29280bb2c755936284925882530bdc27d8128ac97044c08a8ae2a9d30c3ca7442b7864a0ada3aac3290ea9571e19a95c6ac931a347005145a28a05fc3885647849658caaafc31d2abd591617682ef19fd13261798706843747fc10d84c92501219e2e58866ac871ac4375564188ae0d7c23c563f86460cac727563d83c20bd43ad543b8c5250eab1dc63d2be916461888590aaef3caca57547b84960c64ad3947b051d43b6abb94ae803b008c00e90ecac730c44174563782de082ab1ac16f03ad568e2f195a2ac670bdc13695aaac631aec375407f80fe0f72a67c33f0df2046491594cf24b158be010801b019158b61bc8048ac570c0c1a554cf8c36533a1ffc50709d60ffc24456298d263b4ab13c5fb0415589633d86a6ac47092c3c146818d0211a412d5621862218c4a60915cac3f189ca608710ab8b0cbc18195c4ac3b1adc190561bac3637741558dccac370ac41538e1cac33095c14c5617831e0cd4aa75615849609aab09c18f066a48ea9b0c31f26c15846b0580e101c641dab07d1252c1b035c866560ba21203748665335a19a44c48bc91e323964cd48a056098df6096417456078042004c0525605a40647fc8be56038a421494763560185da57ba15bc521056d086e125821aabff56ac91a915090ff0bfc43f55fd82da0772afdd235026d21fe43b887f2bf34844a4255f782ae05640eb55f5879e10f4219426d81ee09b2af9c16d013e082aaf8c0c90275086e37a86b7043557be18f95ed85620d12af5c7cb23fe4f3a9efc6b727bd57a618c831f1c9d579e1aa83592a62489aaf2c2cf1ea94f7e19282a7049604542949015244a1f1c43c80af03be1eec9ef82288d2313fc1fa42238672088a344c6890d22157aaf1c5c10af5570e34295c2abc3003c06455df866e4a5aaeec67728d21b5a119c18f0465508e19a818f2bba1e3c43e9015281e1ac431a9422abbb3cdcaedc0af2bab57543d555d98bf619a2aebc22b2bab0b747fc55d39aaa090c742521185fe48422fac2551ff1089611285f4aba3132c24a475181de03d43a855cf8e7a2312ae6c19b0451572e0218599030557267aa9228ab8f480c8ff959b05ba) (q (ReplayFast.packedGroup 6 0x414c2d1816f02ea3d8406e80d71e8e453c7b84f6186ae037406b8f7b0dce3d847f34f7b85c2138c7a78f7b229f01dc99e5027809e20327b0cf610aa6528c7f747eba04e000414281d302ae3fec7f1900120a6168c3f5502780020a140e981570b4a3f7482985cd1fca40643729026a0c74bec33550538dfa1bec1ab97209063038c20247eb8dce4022202c001050a074c37e86fb02ae3c4c7818f0b06ae173c2bd85a30dce3c7a016c65f1e510006202828503a600b478985ad1e061fac78380011e1e20c43f4883d10aa3c5c3328f28906300b477b8405050a074c0168f130b5a017441383911e46122cbd24001850a074c0168f130b0610142d681ad2522453441b88351dd2495c97190531e3620c4bb780010b3e3c5a418c5c90dfa1be42108653044e3bb2000c5ad0dfa1bdc91e976f00023c5c4188fbca0a70a140e9802d1e26160c0d69291106a4b8c41b92570b5a453477484050dfa1bdc20f90532ede000478b979b1f7920c610290628fd70a140e9802d1e263c0c7ee85cd0dca3c8a017c2d305c20f140174405850a074c0168f13070a0b4c170839d07424bcc7838f0f005f10141e3402d870a0a140e982d305c200bc016839d074e5dc41e39031080b121c13b8404805b0a140e9802f00a6453cbd487eb0ed64bfc0168f4710625e5abd4c02f050a074c8a78fdd0b9a5ea28a7c28503a600bc029900100664bfc3b292e3229e5ea682588271f395e9e37e86f90b92194c1138f71084240c4bc4c65f2099453e37e86fb0df21734bd286d70916063ca5585b30ca64112831c3df0c6500be142802f1fba17348a786e70dca5e3c831514f850a00bc7ee85cd2f163fd2017c3a90b5a06b4bc4802f1fc63fc4bd3817102d6456c7b0c033106e495c7de83df01ba035c79c931d1ec100be01783a900a6453abd3c6fb0dee58a2017c3a90b5a014c0d6802f2f4e52aa017c7eb0ed601b40178f84af4f0a141d48f9909161bec37c88272f46402abc4d7890dce3f8abc4c1ad0752014cbc494beaf4b1bec37c97a38b9a1b52bd0c6fb0df25e7aa5dc6fb0df252eabcfc5cb09461b52bcec583075e4da2bcdc3df0b3e08143194405a066011e02382e505a61012bccc6fd05ca0b6c37c85c723e208a432944059062101410643b98b4a03747a383b92f2f038c8185427a84e384c1538dd2af2b0eb480b97938cce40b2bc8c6671e51578e37e86fb06ae578a3ecc7d926d15e3e2d286fb0dee5e12bc6c5c103b55e2e37b86e11fe2121cb445789907a0a7c4065787ae560f1abc2c4870d4920361d7880c8dbf0d5c37e86fb0df2055c2bd85a32f0a1b7c3739062af0b1bec37c904b0dbf128c36f578387520ebc7fd428583b6177414257819aee1ad46be4fdfa05a3e9680983a31e510a160ab82e105b60a5c0ed85992b121bf437d8fdd0af6076c26e84e306ae12a417082db052e17941428fa51fbe3c8c81383a320153f7e37c8a09050e0a347cb4fa59dfe3f341d18fc89413285c35a8a08850b1374271835709520b8416d82970df227dc5298a5f0d863fd47ef82851f49562637d86f92b115dfe3739022aefb3fdc3729068aef7168c3524fdd8dfa1bec0ab83550b4a15ea088cfdd1f8e04447f14fdd86ae1bf427386fb05ce137426a81571fba219c2bd85c72ef61b94805577b8aa65de6372905eaeef413c2a990049fbb167c2d197770b5e1b9c7ee577790aa1b9c82857759f8e1b947ef57738dca418abb8d01920020e8c789576f873e0f9c2c4838f00020daa96cc50725b21222bacc31f09e65d62bb6c4ef1edd5dae05c84432cf95da615595a6a61700cc2c4836c8f2b07ec0e18794a29f00cc0e885ad2615424e0da917e8363453c0dd81b121254d4e130826322694bfe0d6806c908b16ec97f403987de00e44229352aecf141c20d5285a50a4fcabb2c51b27764fcabb1c1b1212d3c2628d8f08aec300248f0826323355d7e1838710aebb0c240b5820eaeb7140429c924f105956f6410877d240e47b479880832b795d661798f6f2132208441592070fa65d5e7b586e306895d5642d8f6aaea71a3427e86f308ae145ca02881f1042201490384790e0a1c0415e83e30f5d5d4631287350e1d5d3e18387412ad55d3619e872ca743150496295ee8c3318649d0574b8c561a7438b574986564f3aba3c2ed2bd95d1628b853cae870bdc09250d98652426283dd0d901ba41ea8b6c1a5034615848b6523189fe48c2b7ec2f12df9580e28d9602a85307b4a1454fd89e653f29d9c32927655d06171802b0bf60b441064eefa20e3bba3e3c3250f8d126635d8498a8cb0cd4a32521385e2484ab04c11b2c114f5e28d93d70a795cfe18f831b063235f2ad2c5132b495cf65a8946b172d5cee17e8704ae730bec09357378a3614745d65735849e09dc165829aadfb0becb7e573397e23fa460857319a4a51ac6825213a426049ab97c51b0a3a145c61f572d877612f2b95c48704ed59d605b9674a46b48d49fe57298efa47b40418309041a0b748015727a00647b416e91fca5d70c749754f198a3a0cac78c5525816e5492b92c0d701a6036c8385723904214fa835c0e301c241aa051c019001e028ab54d6a90a7d5c862e7857aae3f14743bd877d24062084b8ec13501b614fab8dc32b255d0e0e2078382ae3313c42778cb283df07bc2fc571782821d12b8ad09f0742) (ReplayFast.packedGroup 6 0x11bc1b687e10ed64d9478744e98df61bdc35243b98dfa1bec26a84e3091240ec2748477127216021b5c369037a00f401c87eb005e000426a84e306d6168c24483b90b5a17c4a87903a8be34b7492094be877340c482383e708ee32ca1b5c3690b1206f401e8039005e1bec37b83b90b5a176492a883708de11dc92b92dd06d50ee61b480390fd60e14017800120620f9c1e58ca286d306f401c802f0df61bdc1b490350b3e0ee481885ad24aa11bc23b836b8d4a40ea1b4c1bd00721fac3b287ad0be20dac00083e9196611dc82883690caa411a2f8c5ad229a06f43b287ad0b5a00bca8785f08f5b1bec37b977a8ecb06f401c87eb005e000426a84e309121d943d684ad09561f6e6518cab087632923d6c02f00021be43d687db101a32a425a8ccf087632fa406c6f90d6a32bc25a8cd7087633123edccbb0d6a32d23d6c02f00021eb47cf87db01c23d423edc6fb0df24524bd286d51faa171487490448f5b1be4821914900dd1d9623785ad24a917c600090511f3e3d3a2d7c3e7194624c42c0c5db0af513a637b8ca70d1a32b21dcc66120810e6e7cf86611ea50dae000836b1f3e038c78b436b81c63ba21b4d05d083e32c20dec1bd00723e241c887eb005e000426a84e308de12241b58f8b06d23e0a1c8c00107ce0fa47c68f9f1e5d0dae37c8ca3197612b465a91490d6a3e421b4c5ad06d2453479743698b0600bc0008f9f1f1a0f9c1b48854837b00e43f58f89037a1bec37b86a500723e2400082d305c209dc0c180431de6037c79741bd80020b4c26a86f705c2138c2cf85a32afe3e347c7848907ce32cc65c869518ed06ee0e78f1680db10943d74039807201b41dc802f0b0216b4a0c85d9107a0a7c3738fe3101a3c0a036c4e90772412c80086fb05b61be417081bb0ac21b5436b848b1f3a0a5c789805d005e00cca0c806d0eca4b8c1c8838d0b665e9c82241bb89d20ee482580391fd6400434280010dfa1bec16984d505c2138c0ab827709123e2c0c1826508ee005c63d857b1e2617340dd8fd4807313a41dc81bd1fd6411c825803906d63f540dd8f1286d71bdc2d186fb1ec100e60de83b9208e1bdc2d186fb09d2412c352836b208658a40009001005e11bc7c5803d0b120db43ed87ad0fae4b8c16982e1209a153498d865f0682411401c92cf1e8e3dc48df81f3048e084c10b95911fa90dae332904c837b06f42c1857f0b5d06f6274802f0de23d0441b8835107a495c971829f037a3fc47729009039a3c7c2d6803326d2409ca5591d906d6115c28f83cf09ee17c20dec02f037a3dec7c28f0700a60e6a02fd2e3019a1bf437d86f9125a32bc2bd85cd0b8a3f2480392b50c7a017a7bdc5a3005e1bec37b86a508de0db4bce803d1de53d062d6802f1e8206f42ec480d80a620320dec5a30b5a13a401786fb0dee06f47fa8fe31f0600f4352846f06da1f5c9718f7b2f4a3e5c245805d07213dee7e381bf1e0506f60e881bd1dfe168c37d86f71e463d8635284af2f493d0601791371fe1209e6568ca70d2a31d23eec03b18fd13a627483b900021f747f586b1070a137416d82e109c63e74254829b09260a2464647dd87725062274c4e9077250642db802f22b620d497188270dca3e5a3d2ccaf08a2335a274c3b90f4a40021dcc3c92f2213a400085990cba00bc37e82e50df60b6c0ab86670fba24b42bd85c304560ee47f047dd8cce1f742e18831836e3f823eec5990002179a274c65d0cce41821dcc21718c900be1ce83b909d2458c01787dd0cce3e923eec7dd074e0e8c7ff47dd9e1e0e7c783402f873a13a48b1802f07723c2cbca8ffa89d30ee4017839d09d20f1c3ee87eb8002139c26a84151f3e104a274c3b900020b4c17084e92b965cac1dc800109d23e7c01784e709aa104c3eec6671fbd13a600084e709aa13a482b84150cc6106a274c2e505a613a21dcc3b9005e0e7400082d305c25dc4bc3877e877300bc1ce8001031a1dfc1e3818d05a60b84b95418daf063c2c1d08f06808f4bcc78783a9202d00be0c6802f080a011c80084050771011e01783b10fba3f7402386e52f15011e26e835702ae135437e84e705ce1694433800120ae011c81e47dd8df61be43d2979f20151e963728fe28b5f40143329012831b055c0178f070b4a13741ab84d50dfa139c17388671e461014789839d078e121c3708f1e805f00bc1d78157031a414c77f86fb0dfa0d5c2bd85c709ba135427382e710ce3c8c00082db05c23bdc150828d043b3c6c77f82e505b608ac0dc8284831b00bc1d7839d0b46167c2b08583069a4b0c9c6804b00ca3bdc77f8f171e3e3bb42d797991e3617a410e818d0ee35e84791418d82a219d4146855f0f4a0632017c405005e3c4a202c1570b32578a017c39d00020b9416d97a120963e7401791611faa0a34bcc9045045606dc142c21718c100bebd082db05c249fc1504005a2c252544304001850a00141ce927f000a000414281d31e1640641d883af202e00bc7fd41758cbe40b2002c17500020a140e990191fca20c400293010df61bdc3739629204500160ba8001080a0a1406e8f410086035c7b487eb03a640642c18033035a0614993931d04ba047c1ef8f8706d61f743f087710ed603ec002880c906305d4000828503a640647f285a32efd05d63f58831080a0a140e981ad05c2138c0ab835700ca))))) (q (q (q (ReplayFast.packedGroup 6 0x10e410e854f14aa14f4bad83691042141c3be8a5108ee3c421b4c50106aa0d6c29e975b10421a143be8f1108ee1224528421d843a0b9e2808355037a140c52a95bd0a79087610e8a55037715342a481ba843b10e41aa85412eb62084342877d240e47b479880830bf64edc3468a50837b0d641aa9473082a17ec041953e83770d5480790130a8e48620dcc47706dd05d62c58794829f013c01894a6805b1a849f4400583824652000c001000a1dfc16982e1005a0f14bc3402d805a05d40a7903a82eb5e3c002414f800a00043bf82d305c24f0201cc2ff24423cc2017cf23050e0872016c0e3000a00b4000877f20ae0b4c1708f170c525cac82c402d887200147ee85fb01c6053c0168f0b000a00bc7ee80e3029e3c4c2d3838502ea3bfc01c81b90b8a3c8c4148ef682eb053c00285fb087216941aa86fd0df6418a0a7c00501c63f742d3802f080a16f42e18038807b108420f8f7880733c2c78d8eff0bd2107c10b9305256900b62e3866a800b00b40718004805b00e401e8039005a3c2a02ec4231ed100b6002800102ae00b402e8f171e0e3e7c2cf81751dd2414c2d4814f1dfd05d61ab800500021bf437d81571f3e167c829857b0b4e171c7a58fdb029f06e48a6405d805a001400090431f3e0da2016c02d06ae1bf437d81571e263c6c2e3857b0b463c7c3708770805b17ec31a8005087219aa002c039000a00b4789803d880a3c2a016c005007a00e4016901900725e4a016c405000a00b48008033007a00bc1b58feb208a3f542da821710b100b600284052f1200f2002c05d007a00140168f1a800b017401e8005007205d4810400580ba00f41df81bb077e174c017800105b60b847f781d1029e001414b8fa1190e0a2436f414f8b965de202ec03d037a16a402e857f005e0b9c78381cf0bb220d4066814f06d63f220a7c217029d0b9e173802f0ba650642a9883724ae00f42d4805d2616495477942e7805e174ca0c8553106a212401e81bd0b5201742f4800105ca0b6c173838b26ba190c1df836c8717084c10b8ee71dfd0b9e0178553106a212441b9257069a00f40de85a900ba17a42bf803900021bc437c80331f7a0f8c1f680d705ce251c9ae863f0e921e9410982170a3210bc22c8ee71dc647aa173c001005e00f402e8553106e495c0198fbd037a035c1f683e3106a0d342d485e90afe00e417382e505b632941b6c6350c7a49fc1158c6485cf1bdc228836d0a4a10bc173875d19aa209429f436d90921bc4499864319821d2410982170a3614fc22c8ee710423b8c3d442e78a4a10bc3ff875d240e20948a8853f0fb906f601c802f1ff606f42a9883d053e3c2c8138f9a837b00e40e68fe480bb00e402e901d0cca40b202ec001080a01748218f9f1e8e0374789405d86ae1bf437d815700ba171c2bd859f0cbe416a0ddd27f2f3101760ab805d0222414c2cf81ba822306e40de405d805e055c02e97770b3e414c088405d906a03341ab86fd09ce0b9c26e84d502ae0174827859f20a6219c7ed905f26723e8202ec835019a01741b5c3bf24fd017602e86651fb2085c0a78f1680bb3f8410b814f1e5100f601c9017080a40c401e8039202e101481883570dfa139c17384dd09aa055c2d1886700b340f43728fe6807b40ec37097a1207900e602c8039007a3f9c0e58f0e80b300f4000805900ba196c06d8f7d10d220c4794405d80b200f4000805d01b63dc44348fd5036e3c4a02ec059007a017406d81cf1dd9017601e800110d201740dec1cf1dfd01760dc803c80b301640718f1a80b300e43f5805900ba06f402c80011f3e0da401e836b07d2073479c436b883e00e43f58385005e0f2c745436981c23d1a0dec0390fd6016402e866a82a30ca4279909880bf0fa4531405d883e16cc01780010dfa1bec37c81570b32017c2bd8ee11526298c1f383e900ba05440d38213037a0e2c24586b52f4a01ba0dec3e7005e1bec37b87e50fce495c42686430aaa06f482886a526620e420dec02f224e0e420a8c2e505b63f6411582171341017e20f85c30b3200bc37e82e50df60b6c0ab85db02a20f9c1f4805d1fb208ac10b8d9080bb00041cd405980be400402c90050cc2404a02cc0391ffe0164803841f00b2401c2d9802f037a21443f4838f00ba3e6202cc059000221a47e4803d036a3f8a0dec05f2002166401c87eb005e000437e86fb02ae05440de85a70b7a170c8038fc90bd24daa0dec6fd0df61bdc2bd8ee1151e17f4809865b200e16cc3218213042e525c7e441519d16298c2c0405980be400401c8fff005e3d94210805902a21f9a02cc0590df61be41c7838d0b4e16dc24586d5201505464268841200e196c809405f807a07347f1403d807200f47ff800100be40147cf80e11e79017e01c803d0fd600bc00086fd0df61bdc37c81570bf606f480085ad0afe176441a8369125a32b46518607189e19ac1b5805f25f6402c0a88fc886d700bc00084d50dee138c2d181790912209c8044369837a00e41c283ca82a34b8c066834f02a24b3442286bf0d861d2466c85fd197506f601e8039005e00040ab8599037a3ffc37e86fb125a15ec2de9007083e32920decfff0dfa1bec2ed90130af6196c803841f126d00f601c87eb005e000437e86fb02ae0da41b585990b5e0dac2cc83690b1206f401e8039005e00040ab83b909d2) (q (ReplayFast.packedGroup 6 0x20a6189812c904f142c244480d830209e23f5c30127d11f9eb8a83a9075e46023eec35506b61a843d2c50909111e563d28a39071e1e543ee824312ed1e563d28a3909722a7c07b88c9027a1e5448747dd8f4a28e452a87dd027a53a41c782b114aa29c4223890f003e009454480c708a602e488b47e585da57acaf747dd871e1e9451c856f06ae0d642bb835b1192052c07b8119153e12bc55782b102ce2afc28486f709d62a242998387158a1b5435a91908f4b159c00b814502821e941c788c9121e2a7c12e84b9095e295455787ad141a0cb43ee81852c561f863a085528fbb23241c7835706aa1f844bb95310fba023413090e520da0e8c87347e186064e9c2a947dd91920d5c1aa89772a620234878906f074643ca3d6c24b054e1aec14847a5828a3dcc1c7479585da0c74158948f0f96480ca578a888ee31bdc08b851124311dae77c920a8ecb487c09247538a7a1464531474988862a3a378c32927ad0e6e1cd921905a21c4c1aa900f022e0d6c7c9848908ee2a940dd88ba87370b84169800104f600047e2835520260d6c7ca848907351b7e18f90988d7f0d641ad906520ce13aa31fc145119117f6afa925d0ef517c628785b78142106a2dac821240e45422d7c4490a7d16a609e88f08b4f0d641aa94328b4b4ff4446458d94f64ff44c2403780023eec821904f006e3d222c5ca5b037622b22c4d22f10ad160645481bb1481155619792f08aa706ec55f44b5828a22321f7c1f907de259223ac56f0ace179a210c3012b090e6e23b826713b10e3628e83232d510e2e326891524d226c21b5ca5f149a23cc210841f21ed08762819472837706ec0b381bd837a0d5c1ac835b07c615442a2854b073e40a481684ea837b0d542a885450a96404c807921882cf06ec0b3844b03730e340b3836b043a0e6c0de4167871a08741c581670372020c8f6878510e2140425a43ed875e3f4a0dcc39b043a06ec1ab81bd03721e144388f3107de44041d190708373087409b81bc82cf06b41aa854110421df490383ed1e2247b44168f31006a020c2c685fb082e06e43f0875302ce002434789cf02d607f44b2438d843a0d541c690af08ea150441085478efa03748f644758dfe159c2bb8355071e00ec34786a7236d0e361ab8355071a038c856438d83760d541d390b903760e941d38355216206ec1d383550cb642cc20f844b15110e2e10e81bb07160e742b7856706ae0d5423a90af21760e841c64475873a15bc2b3835708ea0e7c1d585e7217911d61ce856f0ace0d5c1aa90ad074a179c858438b843a06ec1ce856f0ace0d5c1aa8475071620842a083ad074e0ec42f391ae871706ec1aa877d240e0e2c8f68f31010617ec20b806b126111d60dd806b12810e2e0dd839d0ade159c1ab835507160fb48d683a9071b179c8d9421d843a0e3454f835506b611d42a38a710a93141c2444547871a1404afd84b58faa0e3a23ac38d0dfe159c2bb86a708b309741c74405a46a40ba1c6c439043a10142a088210efa47b404192071e6217ec1aa882d0d0a4edc9b9896d0a021f541c6440583760e74229438dae5227620aac15302aa1d6a10ec43905fe0e6c2a0959f104106ee0dd821d071a0e6c54f43e988e61eba1c6c38d07c7153c2a885450a9640fc820921885cf02e479b421d897208720ddc38d043a14041f481bb05ce08741aa88210efa481c8f68f31010617ec2268416837706ec1f1882107db1df490391ed07de3cc21f1c38d043a14041f442e7871a15040dd821d10420b9c1f643c5811e46920ddc38d07c606ec8f6877d104215020ddc08303760e3410e86ff0ace0d642bb8355011e101453192d10d4a0f1453f4405871a0f8c0dd8083011e0d5410e82ff0a02146429f8821240e3cc49d28404837706ec1c683e3043a14048f6877d10420fa629f85170a3212cc54243e58d1a5d6a0ddc08307ca1994047821d089a0e340dd83e307d2087408f86ff0972144a1f4c35906aa106c1f48451acd221ba1f4c2ff06aa0d6c41693a50d0a122453343e586aa0e341f1821d079215048de8821240e20b4373918887c70e3410e81bb071e57fc25c8a9e878b1a348db41bb86aa06ec1c8c55123750e3610e839109760bfc1c683e3087206f4acf83c487c70e2c1c683c5097212ec54f43c589661bfc2b3857708de1a9441083550d1a47042a883c4871b14041f1838b104212cc1c643e38a020f9441083e307d10f9621c83550efa481c8f68f31010617ec20b939507d90e4610e836b08720f941c881bd0a020fa441092071e620d543be91ed010610162fd841707db12e453343e98a7a0e3428c84ad14fd0e4621c84b50722299a0deca9f14e2141c0de43e5843a0b9c41083e3897612cc1e2c50107360e361c6853c87730c7c1a2439babfe0e3a1c8c50303790e3e01d89e4871b146428b8a8487170bfc3be920707d647b21b7c4430892298a1b6c44311fd0dae1f483e72a7d0b9e3be92071e2211dc416421d85fe047c00b8025043a292417380a5011e10a43be8785104221c47a68f3114aa15441aa90ff07ce153c88443698df214ac90c42e7843a2924173850102261bcc52984b114aa14f4410877d240e3c448f6882d1e620f943d48475095e2942173c36914a612c417343698a3e293210ec21d06d2153c1734369837a140c173ca550a32293210ec50105ce) (ReplayFast.packedGroup 6 0x24b40678a75025623e41c7850b14ce215c43787f90ea504ae02d976b14c5033e4968549022e1be42d280cf0a164864297838b08761be408b92190a2a04ac02d438b80b612642a440cf80b6152408b86f9019e4864297838b09332a3c54289e52e890e2e37c8549022e033c90c851500b610ec095c53f103e24cc24c92030715033e39484cf1192007c012942b019e159c2bb86a500b6152409588b5151e29fc346911113ca44a44cdc0d50a7d22d645a85488e531ca402d8549022e266c1c7850b151e29fc42b886f0ff22836224854093cb0bcc410882b240e1f4c7b587d52ed21a144e9952713f9266e02d801f004a031c121823d12d226844b2c1e50fc30cf43f0490f815e10e4b3e47298a92045c37c890f24321ca424cc6f9022e4864297838f0876146402d853f103e480c4058933122a2ad4b3e9269093202bc4d88a11045a4fb40c7897d047e2512499c519087614fc410920706aa0d6c42b8f6b0d0a5dac2448904921f15242b385770a161a942d288b58a16133c28c843b0a7e208c3ac881f2406016c45a8aa5122a0c7409a9269015e26c419e864d256e1f8435882dd278a485c4f548b58a3210ec29f8821240e215cbb589048b4b04f42a4c933116a152439a89ad0b4a133ca15899b14c649a448788f88b4b1cd44d68017004a169492c8627015627922d2ca6305a20c442d2896493cb298c00f862712ca52242d2c51900b61be490c838f0a5e23e4535831d026a49a49c280af133627e411f864d0b4924ae96283448b4b50fc4984549916a016c2a482f1037613d41ac835514ea24ac410877d024e020c2d2841b0c5225dea31897c8b4b15240dd805b05e222d453a892b10561f4cbb48a1110421df437c856f0ace007c00b857709ae141c3528aa50b4a56ac1a2948f13d60c6c3ca824f13623bf413c953326f916962a481bb151e15240dd805b056227ac17888b514ea24ac41587d32ed22844410877d1266135c28385a5154a3eac4be492b89ea1f9c46ac5190a7922d602d854905e206ec27a8977116a2354bb487d10ff224ac3f3497780b6152417884f52e8a251ea2888208b4f0c440dc86272c9a59722d2c6f90ade0c24127914b04e626c40b592692a121e522a4c05b128e230c2d388211056481c3e98977116a233c17988570faa3dacbb488bb11361a1445093e90a920c242d288b0935b1644af3497789da13cc3b888cf0c4a579c39a831124b1251e02d89ad114225dc4678735128d25de17997690f9a481c4bb49ad8a5e0d5c1ad8fc29267016c3c49203240e207c49985a71186251c39a88cf12ef215c25788ba8b4f5d142a084ed0ee210e42d384f3119d251e297942b047a224a499d203103e1f2c02d84f503760bc4ba29769116a2352495c519124710ec29f48d586ae0d6c55a8a110a5e3f0a45ac05b068214dc487814a8fcf22d40dd8a8e800b071400247958f2a221a2dbd14b13250c1629c81a7a75a208202dc01f004a0c143f380c71246016c46a81a70476238202dc025003e031c0d3805b134208ec49b405b803e009406380b900b5069e19987e1059e561202dc145066615bc2b3801f002e56141678303030254c43f081a720f616dc0db805a8b6f16dc48f49238fce009400f80c7060a24ac11d89930c9a24ac9f6824112bd1f9e0a089328b6f08dc49143058fce007c0128305145224cc47880c728a616da4a0c62527fd24ce09e8581121f007c0128533067e3c34af845b7a4d241d44c989f50c9a50fa182c567002e56141818301030a0c142f281dc860b561418083070ace14dc1828017060606144878941004a007c49980c92a620d5c1aa81dd0cba16dcb92911f21020e8c89049418e7a459c199856706aa0d6c7ab872d099e4c940ee85e5091212f2499c73d0c9a063c78e490fab0a0c0c18080170ace06142b7801f121e193493e81d4925b13cc2788a74921f1cf41998f570e5a14bcb3048c98a32147447f48ad817657d23f3c36f10925d3c3a481bb0fcd219e08b850f2431216622188b48a930d541ad85489093110c51447e78886051445a4795837624523b8c4f509e222c22dbc963046e265a1c7c6f9275506e618886270e21048618893bc804f16dc0138313037255ac09041b98b6e1cd456281b90e8228e20dcc38f0b6e009c3b882ed063e57bc3f287cb155e2a249018531295e243a090d3ff0c4e2122013c5b7004e007c00b8025119206e451c82f1071e048453684290efa1f34af78ac50e6a1f9a090c38f119206e451c82f10b6e1e541ac8355244e579c041859102421cd43be8ac50f9a57ba426c50d0b4d212618988458a22005c01280a702592106ad593d308f51f9e46481b9147216dc2ba856f0ace005c2bb8025047a090c4d6950103ca16441888627014a08322dbc5b7071d18fe3f39185214916de2db88408be30d641aa86290be116de31f8a39157e1e541ac835502ce232442284ed09fa29c431485b6908b0ac434782f30faa4ec443882c1290921064bb863f048628e231fc1b90c7d20de2b385770d4e1aac2a9c50908b31d043139412837306e455f830708b2154c3a086270e22504c284965c8aa725dc2a989ad03c206e455f830708b2279417b81130e825d3cac2834b14e22b1418b832d205e1bd4b118a0c8fc3193411745538aa60c1c3f09244906b1d0440c4831a41e523a3f2c31f0fc9))) (q (ReplayFast.packedGroup 6 0x135437b86f90292009c1aa805f15262a3c4b4851b09e614e441092072e761a14226821d149a199c4f2405f86b20d5426a805d083600f4a988355038a10ac803844d00be0e8c78d405f817204fc479405d86ae071401e82e505b60d54331844d045e279452680bb132d00f626a86f70df2052401381c506ae0d641aa805f082617ec01e9039202e01747b6842b15262a3c4b4851b09e60bf47db405d80be0d5426a8359082a007c012805c807b13541aa835900be105400f8025083e00f402ec5492a6100f60e2803d00b9107e37b84d506aa0d6402f84130bf61be40a4802715262a3c4b4851b09e60bf41f7c7570e0d017e0e283570dee052401385750ace005c1aa80250c66029c1f7901d209e401481a8f49083e017a1f7c017004a029c00086f706aa152c22180091ffe0fbc7a245a780025b7a2a5ca8f14c6181c4b443e785ca296a1cdc3a5076242b21ccc05d007a40e42158f6c80bb07141ab902100ba405a10ec39b0d7d07160e28027028e071401383990a06113c10e862906aa0d64a988414873316a442285a710b216a40e280270aea159c00b8355004a152c2a280a5104e18cc78a9219011e0d541cc8f4907ce3cf242cc5a9038a009c00b8025108a152c2a280a5104e233c2ba856706aa18cc4468f150c0e02447a49218908b07142a78026904f007ca44921905a60b942f8c001040d16a60e280270a8a152c00f8017004a1bdc9e89219015652222d3c8b1037629d2246c931128a181c48f443394f6023c46943998a9e3d0c7a2854b0a8a48620e2c635038a10cc2d383990ee25c1c31a81c50866169c2f883990ee2288c454851b255e14fc15c89468733045c2f885a7091a14dc1ac85a9104e12bc1cc8481027a033c29b85348b5317c42d38433038a18d4b6485a88be3169c21981c50c6a21122d3c1c506dd160e224844b1491152609f80c6888b46ec8e583a3219910ce06781c514f61234219865b088a1234219865b06ae0d541e5444594be11142a44433819e071453d843308762a4a219c635019e071453d8a93079e160c278853f103e4974219848d2c19160e067858c891b033c24685830b1b14645494583819e071424685a7148a160c32f865910b2197421c86350be22084415877d240e1f4c2c6830911420c7418d8319123626dc50b811903ca296c8a548a1948a15bc00f88a1022e4ffc49982f30e0a0d143428eeb000205ac4a6911313e3073445ac1b522f5228646982f1024e0d1404182b5290e25322c6ca7b0b1a2614565902f27fe234a2f8c4390a7d12360e2865f0cb2216421c86352e36146c37a85a7038a197c32c8859087218d4b8392af0a7e288c47882c3064a207c41089f523fe497438d8a29079e10cc21687a9015e1234aef8a328b4f160c0e2865f0cb2216421c80cf0c6a169c2f8851b255e14fc15c832b064a208447689f90efa04fc21488a08be3169c2b78577116a246c36b85f0916b0c04198834a8be3169c50b835706b60e342f8810728262ae426784a88be305144d845a786024d622c1c1c50cbe196442c8439019e17c41a088b513e2169c56581bb0faa5ab42c148b58c6a071421c85f1108b05040a288b48be3071432f865910b210e406786350be2291428d92af0a7e0cac40f88f123fe205c38d8a330d6214c442245f18c6a033c0e284390cbe196442c970713e20bb415885a7136217c4a47813d1235169e53d8567002e00949ff85a70156234c0c289850126443c0fd90ee90b324b49ff8770904f0d541ad88268be359a43e84583948a234c09f891a89330c94957436d8a6e114a0e2c36d07be0d5c1ac8355038a126428785f12d86105432b91bb2396475c52a85ad0b0600fc0048f9f035a4e5c01990cc8be307142f8836d028a197c32c93ff019e18d442c8a41130a090c5224a4189e616a6957831f065616a242cc97d048629020e2c1c5109a197c4d641c5819e26c41b68635038a233c27992af063e0cac4548141110d212685c8a6d218507164d884f503764abc499832b02821e5201fc583007e07149cb436d86b20d5421c884d06da5b0c3a481bb10b10db642486290bf610e442680cf155e1d241b68877240e13cc38382fd088625a21b6c635281e0db2424c439109a17ec3148a9f10b204fc424874909e62a943834849953e216409f80cf10ca47fc4248aaf88862a4a424c6350a361c8418f8848954b0bcc17e895e953f18a421c884d0a6e059c0678acb12fa2a2628d946094e329c454491e90dc64682544c6e10dce46aa538d1a923e61b948f34a6d8742434a535c35906aa5d9a533c91f1262206c4a243698a0a0da2504ca090d6e1aec55c4a5b8002082252ac35706aa46ec8e583a123ad28e6a2194408f4b0d641aa835b09021e924f2c18d2ee126c656581bb11a524ce5209707159523e628d851d1235232600082e505a6082245dc30724c522d63b8851b255e14fc15c832b1042221ca2888f8908b0d5c1ad84a88ea7224c0dd89b08e5313d427788ba8a930d5c1aa854923660e842d2c3a9215d15261ab8355235a0fb48e1449986b20d5432e86552d850e3e29d812b8fee2092067c549019e1cd49ff8627062655ac42240cf8a92045c02d80cf0a1e0e3c09584f3122a2a3c1c5c31d257d04ae2a480cf022e143c1c786f910ce14bc2f8838b00b65dac02d824311b5033e02d8549022e) (q (ReplayFast.packedGroup 6 0x47fc1a4843311850d2609e81430d7e1d4c3b880270e52016c7b788210efa207c8ff8037023206ec1a495ab0f2a277c55a9461047a091437b8971134a24ec9f7954c869300dc02d81c50692518411e824512da268cb0989388f2b04f40a186bf0ea61dc4013872900b63dbc40f91ff006e10ca3b8c0270e522ae41aac8d3004e0d549288f4c8ea71afc09e8143004e1ca402d835706b614c425486b102ce207c41091ff0efa5c3c1aac8d3004e016c1788355024d1afe0a185a88b6f1f4c2bac2f12ed110ce35a93f286d312c40e2857480b7005c1b4813d11e2016c2198a448b034ae42a0405b8d7e016a219c32b0d7e009c00b92bf145101b629086f508ae13bc29c881f23fe202c38f871b092a0b0c0364369802e1afc01388a906d2291428d84f50866160429f88210efa518c4af881f23fe052c37b856f0aee16dc51987531fd212e44fa86d5145a0cdc9cf95ab138916de08c86bf004e13d400b8a4506ae0d6c257853109525bc451686b12b5643642db89c48ea71afc013801706d2291428d88a909ea10cc2c0853f103e47fc0a581190dee28cc7f489f50ea61e9425e4753802e1afc013814b066e22a41b48a450a3613d421985810a7e20843be946312be207c8ff81c5027228a49d9927713251afe00b84bb037a28722c0c017087211244268a2286d30da402dc05b004d0da61b484328aeb14ac2ba4433802e16020b3c1670a790d56041811f06b20d5406789b1244e10ca2d9c4f51ede4b141dc45a9819e009a215c1c506ae472c21591dc873307141cc4369838a3ebc1b4458d8a561caa2c5c2ed291d0ee617883b88aeb1cc439583392cc1159e278967c8a970cb49cf4549866622ea01ec32f2475005e00b85490292009c0678141028a1e544d887530eaa1e3c43e93b30fcd005e00b81c5003e009401e93188a93005c01281450c4e5d3c3a081b9106e0c0cb7b9377069512d625a88ff0eaa268225ac2e727662382246c51b0b5d11d69dd91e487432b2c8f28a1080bb1ce490a40178292009c0a2801709e613d43b8974f119d005e00b805c80bf56b4410405d8292009c0a2814111b6221ca2e88fe802f05040a2805d087205240138017019e0e8200bc05d08720524013851d0a7e20843be881f2406051400b875500be0cbc9018f37015e07142b7801f2c0a08b416e959b26d90e864c2891b11a61474a2c434995562a647f48a0283e34ae4a024017828a005a02fc9512892224a01bc51b0a2e2ae200bc017006e07c41988149004e017421c805e83e3007c2b78017006e0cb493e814900ba1d044d6884708a500de00f95312912005c02e84390292009c0a0803706960c1c02fc7950a3a017c4498237111900de012857503e2017421c80370292009c1a482e904921d043ca81150a3a017c449888d119e078417e84f3064e1bcc3ad972280bf13d40dd945712ed005e02e80170cce007c19781c5004a017a00bc32f038a007c012801700bf491416781412935005e2b3801700be06140ee405f8e82052401380cf065e01741808145028254c43ca89b12846009c06789b10f2a0cac33281c5003e0094063822f05ba017c226892d0966282484c405f8aee114c535951680bb052401380cf06aa01740a2953102ce105c2fd8359082a13b4ba7805f0741107e1ab83550bca0f2a1d0c05d2e9e25f40dd84b480bf14f4a308821119e481c02f421d86564afa0d6c4f32dc1059e28d858c80bf1c1c79882fd111901760a4802700be160c02e40ab90be3cda02ec0ab00ba0d5c8e28355236a017c86383a302cd017602e8149004e15d42b7856706ae007c2bb86330cc20c1c06783a1035a4d6436b821d24fa4cd21d0c05f08ea01720b3ca4912c6005c01280a7264102ae2fd8149004e0714067866d0e8224b41d0897d130a146c29c881f104247fc90392810faa25644aa832d049e059cacd80ab11190e860a480270bf607143368741125a033c1d08a7b14ea146c29c881f104247fc90392812e761f544fc8685139e093c0b3921711610e862fd81c50cda1d040a48027125a033c3038acb0a3614e4410877d0c0e40bc0a288ce815704fc46d405f80ba0e843a08145002e017c2b385e50302002400b80250156522c88443a180be0d5c1aa83cb0bca005c2b381810012052401380cf0742070c0e090a28743299c28d894c843b07142ba85670cda4914183863280bf05241b7802680bb07142ba85670cde19ac3a08632807f0ca431e80bb1de900f60a080c6806f00f402f8037007e00f437b8357003e0d54012844d018e04fc4f2858a806f00f42ba86f70ace18cc02e803700be000437b941903ba123202fc2d305b6199c1a54037806e199c82d403786aa40141ab901d038a410c1d0803680bb005c01280a6807f052401386f700ba24b42ba85670c66071401e843900020b9416d86f906aa017c20f8667045e15242a585190a72207c92e803f0b6610ac7ac8f65043a07ec2d4403f80021be40e28355200e3efc82283a10b5a07ec01f85a9930a58ec4a84549838a0b9416d822f209e3dd421582191341107e16982db0695017e1ab841e80bb0d5c02f8f6900ba107e80e835700023ec47b481c520420b9416d822f03f608644a8405f807a017c1ad81c506b2137426a8f770b660d547b283df1efa08760008f590cce3dc41d0803e80bf13741ab803d0872) (ReplayFast.packedGroup 6 0x4d2c14d81a2850b21948ff93b284c709cc99141f98fa606a615195a680a3014402580010dfa0b9437d82d30dee07e4a9586670cc208241338263035206f400082e505a6082463a8c4903420eb41d3828503f63eb41de8fb0850b40141de901c84cf005ca4695a28353098c0008f031df606a4a5e8f1e84c700041318f0303823bea131c0010386072c7d441f980020b4c170835904e906f600081bd1f523f041328f80837b4bbc13182671f0503367518b6f1bd657fc74d405398362b645f095ff182d014602580011f723fac0e082d305c23c4c0ee803100a609d482382630b1e31d43c980cd00a206f493f89e4837b00047dc818b189207ec0fc83e280a33c4c0008fb91fd607047ea80510b720a548259045083e197c1cc4053800207747898fb91fd607040298285206210ac93f8fd5083e06f4825405380023ee47898feb0382406425a8053074240043cc8f8a850b0b6c170828524fe107c14c4285800207747f59161083e3f548258287050912d61d089e4850b00040ee8fb91fd6070417282db030e197c822822b050910ae1d683a12001107e37d82db0df20b842e582970dad0f8e7a384a520850e8637d86f70b425e121ccc04720623c4c1d3901886df1404909435b99ca02e45d743559eda0e947b4429f9faa3f341d28fd0838b139c26e84d509c60854a4941a980023bec0fd8f168343169c81a4169800206840b48fba834307ec0fc8f488317000417282d3040e12941f3416983fa3cca0a7cba3195e31941b48ca48097012c7fb814f2b1241a4371835920cd053e7fb80010df60b4c37b86f905c24134373977d20ce1b5c2b0835480973ca4025904d031605640a7902d20a600047e28ff700621b9c83385a120260ebc2cd905b1f4e013c0ba404b829e40b402582db05c206a414d414f802e062c0ac8ff700023f1437e82e50df60b4c170814f209a170c2bd85950b2e164cb6c90671f4a416c104826303f633d20a7cff700023f1479481c700620ea42c28fa7029e1d9c94a81c502d1062e16d82e1052d012e16d82e100960a5c0258ff700023f1479481c70dfa1bec26e82db00c2065403281a103363df409d902d1dc2062c82683a918ca02dc5d1418b9fee00047e28f29038e0b4c17085950b2e5b648338fa504c631d2025cff700023f1479481c70dfa1bec26e84e3009601948168fa7031641a425482890926323471381991f4a0ea477085972099062e37d86f92b19012e0259069031652ec816418b9fc23fdc0008fc51e52071c2dd829f0f46062a14fcfe10b76012c8348ff700023f1479481c700621f7c14f90670b1e1e4c066818b83163e9a14fc6f70df248dc9ab958908de404cbce904c80973fdc0008fc51e52071c0188fe1009616e43cf92950b1e419c3d1829f1f4e053c1ad902d00c6035c7be436b817235ca1add3571f490d6600086fb05a61bdc17082732a550d561399324838b00047e282611f2906f616d82e10d620a6497041bb863a0bc427a971f024d059e00b820d041201dc94440cf802e0cd40f2824f229653b408e9741223600a4b4e95cc818f0b74167827280b7428485283a5214500de00b859f2951009e00b955c803f399c75f8df10fca3ada00bc167004e033c00f835500b606f418f8167004e005c27792bf14fd005e06380170d6206f435b835502ce009c01b88f90a7a207c90191ff037627f49c784b48377016c18f81ba803f12bc00f40178d62071400b81bd0d6e27dc1ac89bc838b0d5400b81bd038a0d6c1b48a4d06b2274a1b4d3b3240249a21adc017132e0d644c441c5803e12bc1aa801700b606f418f8167004e07145288a4d139613bc17693d7289a108c9d041c5803e12bc1aa805b037a059c01381c506b2274c4ec843f09de5db4b3e881f015e45f41198955047e24921acc167004e016c0de835785da112c9d04355803e005c02d81bd063e059c013803711e612bc48284ef2eda426440f86b106aa47fc47f843f276623849c788e706930bb49d0401f802e06f40b38027006e016c00f89090fca5d6447389150fba12f200fc01f018f06f40b3802700b600dc47c93f310fa1fe400b831f2132150427984390b0621343a440258896150200fc05b037a0c7c0b38027257e007a00bc349083e12cc00b401f837a1ad45424017806e059c29a8357004a007c01b80c702ce009c00b835906b60e640a588672d820dbc215912486af016c12289368693059c013803711f210e422683570a7e207c8ff84b300b6059c01381bd2e1e0d241b4976b15090da602d8167004e06f401b88f908650d5e0b3802709725b221aac1bd006e1adc4764349837a00dc35a8908837b2a4c02d803712360c740ddc167257e009a0b3c1bd02ce06ea0dec55106d106ee25d81bd14bd059e2b7857709621b5425d8037038a0d5c0de83e311e6294c35a9225149a0dac21191d0806f00dc0b384b7004d059e02d834903760bc427a85370b52059c40f882b23fe1f4c1aa8acb07425c3caf783370d624e7c4f5435580b60d2401b85370b520bc43ee84b9095e0d5452989df15722a1435fc43f27410d5637b8119006e142490c851500b60d2427a85370b52059c40f91ff027a10cc1aa4349806e14dc2d4813d0232016c4699759119e1bdc28492190a62230c3f287dd113500de02d813d02861afc3a98771004e00dc3948f6f103e)))) (q (q (ReplayFast.packedGroup 6 0x7d63d18529022a0cb418b81f50292086436b875504961bd43c4878f2c7a21f48f289728daf08dc4ab4219846e254a0fac7a3065e253c4c3832d065e263419985710af2055c36b81f4842f086410b911483eb1adc17a82a70f8e07d48ab48878d1e238a433c68f1399217e0ae815704e5216642c89e70d262a8242cc68f0d1a275242ac68f11951e8ea46885502821e8a42ac91d046e24840a0801c804727843478aba802b0c0c00a815b02ae008c79f96ec909b4af4275484582b2057489548418286051c44148398482257241bc911067626ba413c5e52bed1f9e2b881590af2057414b829d06721b523efc9c70d1e295a3eec9530d1e25e23edc51d0a52149c76747a582b2056cafb865504551e8e1208245047625744a7832f00391e8630987a10e62133c26d9259059e17e23d0c2cb05ae496426985f88f3f085495847998d9a15ba1f8c2a32c8d0b860b681d4848f19343994205831e4a82032d72520d6420406e90dc80af084c1a081f3040a5d04170832f29da079418082df2236075c1a5827704e605ac32d805700ca055c067931f048e3c04272958507e2324435d8cd289cb137c27284a887e34c7c08c83f10d6e2e7a123cf0100563c8482490251fe60ea42d688551072091a1f8c63509be1394a07887d09521e3c1f88f2d05ce32221f8c2e7197d0816170832f29da0794180922b29920fc410291fb02f2010c0c681d68f2b23546194205865e0c041a583f1040a09e40f294c90b3611c432b879502824c22238c22f037a08a21f8c2e122960cbc0f28301245653b41a59389243a081c2fd81770f3256cc05782db0aa256143a086290cca00ec1f8851d08e2526429e82b906560c8c41095051ca111c6276812d16f10fc61f88c45184e5b1c5ff43f189e61e7c27986f318022fdc5fa851b0342110c46a83cf057a0bfc410935115aa1fd490396f907e21c042388bf88f3f51ac5d68c33055a110c87a80dd21451e66180832f27120d2c32b8795a632018401e406580c6019411447938f261e540e681cb21191e563c99153039e42223c9c1c1277d0b8618082e1000209ca3b8c22f220e0b6a1f3c00105ca0f9c103865703ad006600c800f01491d9e08382a70d760c8c90647659e5604ca3a9c4ff011e484a2fec5fd08511d3628f8441070e10d23a4c2f110ee21f43be878f024e034c79b472b85ba5812394c1ed0c3119ce2ca925a8c670b9c2ddd27b11a916e625a872e8b53145c20945a78d9a1b1c023459fa3f20ee22c7c51d2a4916161898511289d160e31893f08af7146c277875722a111ee22b853b1f6611ea01bc1e5045248a401b8206876f124c1db457785e21d941dc456f8a5e1caa2a6c52b0a0a1cbc25a873089cf1a3c158975489bb13ec07b884089ab16fc33f8046896b171492c85ef009510ae0f28f25247506260c485ef0d2e18ca140c063072909362f785c7008d03ae0758281049a1dd4086441f882e40cc004441389de14f21f7c86510de480c3af813501fb3c4407e91ec87c71b6c99486d4802f005ca6243bd802e45ca1d0c0171efd0e6600b94f886b3005cb1341c9802e07221aac01726750b6e00b949e853f005ca794299802e4d1a131c0172a0d085600b87a083af005c77741c5802e3d9a02bc01700ad06f600b94a88313005c0c441ad802e4fda0c6c01725c9062e00b937082d3005ca37414f802e5202088c01728d9016600b930680a3005c97d404d802e4b2a025c0170e99011e00b857a8053005c014402f85c21be416d814f005e012c0c580510222174c00081d7008e4bcc0b4818c80970a5c026402f8096062c028814f037a06b402391f1005e0ec402c402f8002174c0eb82e105b60a640178f02837b10e4000814f00a2174c0c581d702220714372816903790716000814f00a2174c0eb84390316044479183af02d2402a0d6cfd107623bfa025c18b029e01442e9804b00020b9437d82db03ae08a40d68263038a3d7410c8fdb0cbe19cc251829e838b1bec10a81c50cbe19cc251835484c71ac4028814f0222012c00082d30dee1be41708c7118de0e64131827518be1a3c1ac439980a2053c08886f718de1be463886b10316012c0de86e706b30a542a88c6c852b13cc28d90990a7a0ae4b6841bd9fc60ebc78141ad85ca0b6c11480010ba6075c08886f70df20b8414c829507425dd42a881ad18da31c46378c6109e651aa0d6c215038a3d9432f83ab1ed90686279851b07dd062e02885d3029e00040ec811100960b9437d82d305b61bdc170827318ea06f4353859b0412313c0c5865f045608dc632418b80a2174c0a7800103b2044417082d304e631d40de804b0dee1bec353859b05ca082462783a109ce135420981a10aa21f6a0a7c0510ba600040ee9419031606b426e82db0df20b840d180610276053a14ac2950dce5dca14acff10dc23fd20c5c05124fe174c000941903ba011c97989e502d3062c025854d00020b4c37b86f905c20e843328275037a32046418c4918fe05a428d8407103631da0d6c04b00a249fc2e9800105ca0b4c16d82e12832077414a804713ca153432f86650742062c98d822f04ea02bc0de86f70df231240d68169027e101c0544295809601442e9800103ba506417282db0dee1be46568caf0aa24c6c65584f30a3614f440f960502822e8a0d6cc8119062e740d68c7e8347) (q (ReplayFast.packedGroup 6 0x1654992426385ae098a3d2c61d2939071697c81c48f07045ca1c4703854651ea2dcc30b237d16b637c957886fb5ac41be458585be561a2bfc2d52dfd15e62c9969e8ae3147caa245698622533a131c2e504c5153629792b70e52169a1d2c52f0b4e1cba1abc52f050b0c1c199842a81b313c406c83a5050a12bc65a4285874a0564312974f29ca153425682850626056c2b48c97194a31e41ab8cc48ad30564142831302b65d3c1c5821d19410a160ac84f515ee0e2c142454d82b25d3c06c84f515f6326ca74824318ad10ae39c85b900b90e9627781592e3213d457c974f1932090ca748c54850b5d3c57840d989ea13c406c8af5028a325418e92bf1961036627780d9050a333419584ef257e32f21a1c54125725d22142c15909de13d457c81e18626056e39a956a81b30564312974f29ca056c189858527fe3d8c9c887350d0a0564312974f0982078419586b52e924afc912887910fa02cc92587590ff2599c3748541074a48f42d680d90fd220f493585d90afe423a0f0cca1063a4afc662415b89ea2bc418e92bf15ed0566279970509ea2bfc0a28c9f29d2090c62d415783ca50ea0a6c92b0a7901be39b854c803b0a14911401583c2005400e81e102b6055c0a696ed041647ec188830f010615a40378343147901be2b48083047a01bc13d89ae829b00740f0814d02b20b2c18b85fb0c4e18a411e89af13320bcc27e870710e21f4c1a282b110be261a1f7c6f72c7105662fd86270c52056411e899882b300ac0ad815d02b20ba4187806f047a26bc047953e82b300bc11e8245104e24820a6c15903c100760f0801d029a056c0ab8859147a0564b76820b23f60c3c04189c10687229413dc50123da1e1443887d482b3216451e815b02ae17ec3148a1f09fa0564103808304f61e0c436427b82ba055c383870105f21a1413d89c082b3216451e84fd05d60c3c38395fb114905360f08015828a005200ec01d03c1008e19e82e8803b09141a1815902b615e40ae815711020fbc03785710e0618a421596ed23f618d4165814d003a1e94a9995f7104e196c32e952b10aa5d848d4802308961f7a3d2c943129224f449a850108865c1a381c157110201bc178815902b644741058207059608ac114801d0c6a1954057812f07de219cafb888f125e14942fe434382ae0c3c1a182f305da220442f89e68687056c0ab830f040e0284b7685fb048a22041f78343025e007419a870310be2152381c159291e0cc43e68a77158e481c381434387de17ec1a18837063e1e941a284bf0a4a1f3490384c9151520de09e89168f4b084c0ac815b063e0d143e587cd23fe481c390863504560cec41b88f50e0713f4264434387de17ec109834310ce225c4228877240e1c0c4a188370f49225e1f788670a36149444781471215223e19d87a51269219e4a4891706761e92422c15902b61c849f986350d6208ac422833b055623a2381c15d02ae1c0c264868509fa09d443343318662523a443c4ff24250fbe0ac815b07dd220618894ee90b3078418886272dd920e60a588298e6a189c9ff47e789f615de07b82b10aed1f7617b842883c352340f08929048a20e23c1c7f707ea2892356c659045915a60a689c087df0cf43c1414d93ce01bc0a6885513720c643ee414d8d5a01bc2b4846f0ae227844f3814d09ea20a41f787e6905315c44f0806f0ad211bc4f3814d110e0c743ee43ef82ba1b8c36f928b13d9053644082f1029a537c450886510e2480c3e9976913721ab4471831d0a3a04d48fa805501d20fba356c15902ba3bf22b4c57100de0bc442c856913c2279c4ea84f5114221bc43897590ff21f4c4f6974508265da44ed851d137220a447145698ae201bc2b4888f157515a642c85690af21ab41588897056213d41788aa1244622c4449886f12020c7c18c87f9154e27fcba288291529225e07b912c911f57fc54d4571896215c23eec50105e2055c1a288930072484c3e681fd10c61f7242ac2b1055626e22b8c8550ae201bc44b81431082223c0ab889d116e23ec4ce953d150122de11e94af11bd22764318788912f15c442096ba911f0c7418d814311bd2156558806f10aa12dc4f388591542222622b84dc90ab2154184885e90ab15c44bc8235108226ba2b8c8550af215c436a81590539220e3e983b890ab01bc178815d02ae220c5638a1310aa0c642ba88930f9a1a14347877d13da09ec18493731301220e18f888307721f2c8ff93cf140a4e74540488385560ad4a46892690ab0aac50948418a5650b2198c7cb240647fc3e441f585e65244382406f911e227418c82ab066212bc447889d055615c42bc88bf0db61aec03781f5110501be447889d055615c42bc86db117e1aec8d5885502ae0574139830900de0d0409794a110821d12037c88902ae455c32b81fb00dd21562b485790d4e225c42a91a6911f05640ae81ff047a223a458c4f310630bcc15888310fa922a69279744914313cc7b5489b8a3a104a449d595068922360838f348f933cdc3e4940e90530cdc0ac815d1f451e8e28697508f07193411546d789e614f2198c8b72d02232a10cc511105107d6083913a83c307843d182cb10bd07863d1833103ea0cbc46f88d711c6078417a832d11d20c5c1258333122e1bd40a481451216220c089878328c507d63d1832f066607d44c082371365) (ReplayFast.packedGroup 6 0xd44496495381aa13cc27e8a6e89ef03544a98a9d09ee29ba4a9c4ef09e2299246cc6f312c11f1606a8a9d0f8a278a3b4c76912f2145c46c897d11b204bc0a28979147e0c7447dca8d088623ea46cd4e9028a04f446c88ee927713bc08a851712c60b144a9893b103d254e4a9853a92c713bc4b1497d822a0d441a986f309e61ea441086d692f303540a294e9146e25c61218974929f480ca578a868f8b1bcc1a6835306a213e434a87c48ed3051406a8769146e07844a78ac28ed30c4c4b8813d11de1da40ad8a428ed30d3c407876892ef24a455449739f6a14f24b8c94f062604f44b8831d257e0784548497182b62462494c517069a0d4c2778413125225b616188210dc65ad24b4c487236110b61a7835124e610b24b1c517126525861a98351022a4d424abc2ed05de22644ab888a85870d4c1a8853d0586207c15f82bd0f5d257e27982f3058522a627988a90fa925761a6835306a24044806935092b31a148ae42c386a60d440a682c3058a4d424aac44311f90e3e1a6835109e211241c7495388862a324a8c7351e1a15a44ac8890929308f44d549438c9a584a49ec03b13c524d637a893386a60d449a84931922604fc51f492d81060e3e1c783f292530d4c1a7966724a616a23b4c76905862522401c35306a21bd429087ae81ab03540a4894301aa05244018a430976286c51384410c1221044c848039006035449648038226035449481491006250c1a7880e925312c406a8934900712c406a8a310ed31bd41a9834f06a2148435a87688f2f0d341a8808f09fe0fca38ac34d06a624a2304c32712a1156e1a9834f06a2200c05c8527058a1e5a1e2c3d7008d0a360a08918821f23444a788c081ab12ec1e280d5148e140c2a884b706a6293c4aa86250e2a1c3c9ff830d0d0a22ac26e89c881ab050c4988441097600bc06a83c511ee113c281834d0016001c2ab855b069e15448e5903f237641e493f91e3228245e414688eb1f9e246418f894912a6043c25583c10eea240c1fe8381125e18248ed493181aa050c47e40d5927a24cc49e895d01aa2a3439f85910486259a06ac92f0a0229f406a893092bb0f1449e8a6092af1a848ae40d582260bcc379834d06a60d3c1a8831d0a4603543e187af0f521fb43bd8789076a47b40688134927b110447a46e18dc2125246cc24311b123ee4898803151923d618e8803817224f21e2c80311f623d440188fb09760f1452e48fb92ae1bfc2958551285625741e284bb11f608d44ca495d828e14ac2a8942b1122255c9e88959846a222a4abc147096e255c45c892f1199255e25b84bb078a2552223c6b109290f1622383c492ab29644978a4e9007200c258814312a7253c48348fb897629649e889609007051c25b880309fe13dc45c48038a52045437a835306a21ebc47d87cb100621dc80a834d06a6253c2588953118211e437183b892a712dc258894f152d254605f893c929f0c7c4a4494d8d2613724a4c353069e148435a95a9279d251621e88fc9287050c47743c5869a0d44ab384ff078924f61a783510a4e4a0ca57493ba40652bc546493985e6523a49bc2f121d9035608a835306a213343c88785026a03540934935829228c2499c147116524c62558a828f2f1e5c3e1492f869a0d4c34684f925da215a408c353069e041c24b88110f224e123dbc6bb0646041c3db492d828e052445348f5828e2342407c8f5101e5d22495c2f3063a5d5a493c4f9124d24a634684f908f1249e1a6835306a21bcc34687c5a6aa1f12492c30125f924860b785e303b9247eaef92d4923b0b6c09d491badf20c2ca9490fa814f080405348b5916a468248bc1e5059a09541049229008600a248ac335031e575a488c911237a0e8c8e64911875e0ea48d8490b9daa3b7c5ca95ff1c1d216642c8ad29213093cac144c38172514c098403f91e2130c01f490591d2240692887dc91ff13f424648fb86a20d4c3d448f9866a509247ac4c1097e1ad424a485d80c6217203bc22700ee54da479c51b0a3a30e2478c329088618f495748ed8c52491a474c4f10919005619983070a1a0052215c03b1bcd005600a842a850b00541424357802a0d5a1d2c0150749153600a854c8f3f00543cf424d802a09322d3c0150b4d12d600a84b480df005403740cf802a033a0b3c01502cd0ef600a83bc91cf0054a5b4359802a0d620e4c01503910d5600a835485b7005416d4215802a08520e2c015038906b600a81ac831b00540c6418b802a062a0b4c01502d1053e00a814e82230054088404d802a0132025c0150095011e00a80468053005401448e3879e15c2470c4f30a3210fc18248df8bf654fa46dd4411472475c1d790cc836306c48ba9159036642aa46bd2c511a9234e27988d4917f47fc45f48cf89e649b48a848cba406163a461d3812e9122fe9f2901491770cec1f748b782de4bda452c42928c634ea44bcec108522e5a2f7c66f0bde19c2447c1770741223612a941490b713cc347885b0fa921b6189970890cf16542c9870e8fb30dfc3b9840307f211fc275403380661f6242fc20304020a4a42ccae522a22b7a42ac77f276d2116158814c8e070bb4381483d86462232219c51b086520de08c954c87db0eac1f647a180024dfa26ac7350f4105760ae84d4904f0c0c9224247867a091a016c30d00591fa6286974a8fbf))) (q (q (ReplayFast.packedGroup 6 0x28dc01d89e305da04f4486832b068a1f2c901835785ce2a1a15ec525150d002e1c1886c800702fc08780d5057a000c55e8aad00162b0a09fc0d505560ac4505958113c5002e06a851106ae28dc29788290e6a50ac4ba82351355000e1ff810f017e0af400184ed09e213bc005813f07e628ac09e8903063a4afc53e45d98e6a4ffc81b8613009a10b6324879887e712bc1ff438b8a5e118419f94a1027612a425691f0827f0d5cba78a7880172a34005834107e624c2005ca8d147e04f41c5891280070ffc08780bf057a000c564800b147e03ec1618519151903ee15582b1141e56044f4400b827e244c39682c511f5000e1ff80bf0a22000c1ab813f12321cb416292bf1521000e05f835306a2000c09e88ef022a14749a882c5000f4afc513400387fe02fc21685d900060b0c28e85190ab223f2001c2ab04ba02fc09e80032b0223aa001c10f0016001c001835306a2045428e831d289a5a9c9a8810d0eea1dbc06b80fb1de117662ec82ab056a28544a5824f027a24647fc944d016e26d22ecc769058510b61ff842d0586146454882c30a32147447e80bf0ab31cd4ad8442d85560ac44dd89ef0e6a459a1ffc10f017e0af455b8ab306260ffc518842d0bb20ac42ac89dc8bb30b0c28e87352b62241a2acc313069a0d4c1558a07049e04f40168277120e2a5c342851d12e510b6278842c8aaf0aac1588a07005a27721ffc0bf021e1ce4ad8890715060fce22180b90f460fca15ec2bd01aa2ab444f813d120d0e3e18c814c857b1f0c35f87c3113e1f0c2ab82bd028a23ba15ec4f3057a1f5443787f9027e234c51342bd8ab204fc37984f30a5e1be408b835306a2270c51584612df2289c041851911aa4d441c78821057a2884903952d07fd157628c8a268ab31c54403886b274a0af44938519027e289a2abc7c30aae1564155855d0da20ce49cf813d11c9157609e88ea8ab324bc4af85190ab21f443fc8541089629f42568a4a8ab30bcc2979769047a156436889fa8ab3091c4cf455789e615742ac85570d1e139c15887d503ea1b14435886f0fe21d643fc883b0dde1504122844b0bb11f0e06a8ac30a5e051451b82f3111612fc54387c3121a00ec4f1868f05621f3cbb4823d141626ac448c6d1048d1f3e06a834f06a21f2c3e7925d0eb21bac35894a10c6a193421b80bb13551f0e06a814511162a1c25f8a3705e60c7406a80b9007604d44f192030f85222e06a8145146e0bcc445890d063a00ec4f182b124421f52445c1450a5e0cfc06a8a370076278c27386b10e66221632689488f8b146454147698a322a42396c35306a2045428e93508d7f227c09e8918885b056c53440bf81aa231c21684f3119a13bc45c84f1115e02fc08788c10e5a229c4ab88b30c4a12b4a7288ab0d7e2262396c0d5118e10b42798769119910b6396842d114d1cb606a88c7017e146c18f87c5110a3dbc9eb881f0c6a4974121823d111622440f2833b045e22cc057844307e510b6396811508591cb606a88c7017e182628d8934817f043c46080d5118e0d4c1a7835111a214bc3968885022a147405f88a70666182446c88cd0e721cbc9a888f5894640aa46cc8d1021e230429780bf114e182406a88c70e5a221428e88d88c13035446384ed09e60a1446640bf81aa231c468872d110a043c460852f113e233439a942b112222cc06a88c7021e230405f8609289a10fc27788ab095a22e244fc51d12f91cb6459872d01aa110c463472d821e230406a88c70a82207c92e872d10070cfc94b47a38ffa1502396c0af11660fce1a7835105431464217410f87e6043c45382a1085b050444242a187e60a8406a88c70a2e045421688d110064d7a216c11507e6043c45382a101aa231c28b8353069e0d4429e9351103e1bcc40588cd2cce1ce435883f3021e229c19982a101aa231c28b872d0c6a22cc221842c821f0fcc06a88c70a2e043c408889f05421f14468833906a60d3c29e82c3103e202cb3386b10f451f1637a8960821f0fcc442810f07e60a8406a88c7067e145c1a9834f058614f440f880b2cce125c3588289113e1e8e9cf82b11131043e1f9848b021d0a861f980d5118e13cc46682a1114e1da6278974f115d0a8606a83f3118e0d3c1a987691016599c35883f301aa231c27988cd09de22e427888af0916043c35d815b0f461cd444f82cd05960b3c34e86970e5a0a84ab680508ed303541f988c709e62334276848b0f961da44428951021d1da61f980d5118e13bc45c84f1115e13cc46689570a2e204418e889f005a57b444c43f381aa0fcc0a2813d146e243401d831d13c60bb43b487c38f9657b23b4c0d5027a24340a28a37063a253a1f9c76907e604f447b814514421f0c47a8a608f87110c53043f38ed2145c1f9844909e20d341a8892d04310fce49d814507e6145c4a986f30f862884224835306a204f429d88ef103e04543d747c38a2e0d4c1a786d70586207c410880b240e599c37188a087e724ec4a980d514de035409e83f3007624344bc81150a46142c3e243f381aa1bcc1a6835306a204f448681150a461f0c3fb896307e525ee15889e292f303540418091025a0c3c4ba496381aa10f4543493b94e6035455e84f10a2e11241a6835112c614ec41087f507e602444bd830f025a142c09e8aa31276244a4b1c0d5157a13c428b8449069a) (ReplayFast.packedGroup 6 0x4d4206ac003006e005447782f108fa246402e84f502260d4c1a783510a2e3d349a882c3103e20ac162880b0fa6125cb3386b1051223ac19c939f2bda2392068c4af006e11f448c8735006e240c02e80d1000e104a068c037002a23bc23e891922ce23ac00180938b6e20aa00ac03700ba000c14682bd0282244c049852f002a23dc4a2854101a22082049c28d057a00dc0a089130e72000c02e84f502260d4c1a889070a2e4d4404980d4857b050402e800309ea0d4c1a886f302264d4428c803711f90a3601b847d051903463fa8796806f00dc001805d09ea1cb437982c5025e23ea01bc037095e017428e80d1057a1cd402e800309ea14f441587d31042201423e834d06a6290c554828508f227bc342830d27d215d450a42bd88fa1ce415e40d180ba147400184f50e5a14f416282bf104252643be812701a23c9a1fbc3110b220decb5885a10e210af61fb8a90806f017428e800309ea0d341a980370e5a14f415f8821105620143e984ad099a135415e8a31152e5da423c84d3140d1356001805d09ea1cb415f851d0a7a2084162882b0fa6201440f880b06a60d3c40896670d6213545158a012bda0ce49cf89d689ab000c02e84f5069a0d4c494828508f227cc4e184d38d0a2422266c05d08fa290c4bb8ab6895b017428e8037000613d439680d50a7a207c405847d06a60d3c39c8ab71022599c35884ac81ab017400184f501aa0d3c4ae972d205512b623e8aa9142a0a142a589ee806f017428e800309ea00dc2568a3105e20c742ab834524261f2c3e892030ff2266c09a44ad80ba000c27a872d058a0afcba288210efa049c0699498894b11f45218a152bda12b201bc05d0a3a11f400184f5094a20443968093142a00dc256c02d13dd129654183f78006017427a811307ed00de00182f7006d0fde221855a806f0cb4183805d0a3a11f400184f50e5a14f4a3082c50126207c410898329322adc3be80af016e0fdc09389b504ae020c01b9318812714241a687390126121c808447d8006017427a81130c1110de284804d0e1d0d5e937806305b10af654b828513b9017606a805d15860af406a8357146e01745618003086e24fc15a847d0f960ee223ec0d506ae28dc02e8ac3063e1bd4001811306a60d448ff87af279e13ec2568aac886f035421b89ab01aa0d5c11e8a36886f035421b8a0b06ae28dc02e8ac300060bc419a818f0076278c23e82b1121a4d84a9986352a3511f60c780d506ae28dc02e8ac300060bc47fc8331049e25ea21bc0d506ae28dc02e8ac300060aac35b859f27e50d5e06a800306ae140455e84ff2e9e29ba1abc0d506a20d4c02e8ac30dea000c0898437099a1e440a08357121910de06a805d057a2b0a02ec0d500ba2a74142893c87ef148c1a9834f1016207424a428580060d4c4a64093860e1ce4389405d81aa129455e8509086e28dc18387390e26206434b89e301aa129455e82850a66243439c83070e26504c2cd85fb00ba2ab4001834d06a25d3c22c861302d229bc4ba864909fe024c3cf83f714161fcc3dc8766886f03542528abd0a1203542528abd0e6a04844b843f18a3e0d4c1a7835124ba202c16c8495015e1ac4a568436849b0bc408385230ec9017606a84a5157a1cd402e420f88ce540a02ec05d0a5e0354397856f06660cf451b89ab049a1914107424d81aa129455e8235037225d2107c0d5041e2a74001805d0a5e1cbc1998a3722ce282c2b784a5157a1a141f889e30c920442107c0d500ba14bc39782cb0ade129455e834d069e142438992590d3a1a5c126896880bb03543688a0b0d8e1b342528abd00060d341a884af153a13ec02e93130c8a169c10789e3061a467c088838312ea1c4428682fb0bf629bc04983f726b61fea107c00309f60bdc1258693054e03dc3b0847c827f092c153963280bb000c06a84af153a13ec3688a0b0a5e129455e805d146e04fc18c84d509a6143453785752426407c3e6808312ea1df4ad589e3041e07a430d85f8841f0c4436685a7022218b40bc820e89ab035429784a5157a017451b813f095e2a743688a0b0d9a13542d38319000603542ba87cd0efa56ac4f183bd0c5618b427b44d581aa129426a8abc89ef25d480f8a6e896b191426a44a581aa129451b84b501aa000c01d89e30a020ac43478245047a090c0fa893f135625d4b098a0a896b03542528885146d129606a84a5155a000c28086f302260d4c1a88141121a148c3d7886500761f544f1447d80060d341a980f708f9129606a84a5095b12bc54e44a580060354aff893c8847043c355400b86263f2c0058218812f025c04e802887071c9425a410f8b2a164c43640bf8a3a13cc18e971c800f146447e4003817e000c1c1810f2eb2001a1ffc6850fd5043e0878003070602fc003c145027a23bc1958006821f0e0c00186f5017e043c09e83ff0846241c39684f114d253a4121896e88470c7c47d84f707e6129421188e505da25549d044238a360c7c28582ed291e4d843e587d124061fe479b8541084612b42258a4a89ef1bd448184f70e59129618f86f5094a1cb427b83f30562142a27bc4f729d2090c4b5450ba57e2742252c90307e60ac447243ff8a360d341a984ef082625b436f4383800602fc1c180d5127a03541588145146d0fce230850b095a1a84a7296f9094a12221c1c0d5028a)) (q (ReplayFast.packedGroup 6 0x79419d95332be61b6c2358770926b37bc65a87032a6638c22dbc4f32ace19d42db455789e62dfc2ab8933a49e23522ddce7f16ba39bc27988d510421df409b85bb1cc924be2ad892f126333a411e8d1e925f24bc11e8245165236d463585011b4a23544109207095a218a497cd8716ba08ec4978c9a91ff04dc92888fe925f39fc73784f311aa2084903886302d6488c6ed4675826e1df433a482f9dba05044178c3c925b0bdc093492991aa4944ab349278b1e480c40f851d09e216ba3abc7571db924663e887f911aa3b2248bc0192611244e5df80b91a812436b098ba68f231e4460549098d1e1a346ff4907835a5722481cd531722517476548fd8ff2235247dc5e32905230671d945d1a1d22f63f993748e5705045c68c3b069a571476d434d8e7a0d32304c4f3065e084c0a088ef0a7e207c410877d240e18241809585117a4dcc8018d530e562efa45ecae1162622f42ae8b908c1313cc46093730c1123de22184491d4e23b40418b7f23da16de3c288710b6d23d627988c109fe14fa477c5152e5e231e39e942a9167147445948c189e62b84b5685569087193419e81e51eaa4e222ddc4f30ede39bc6ed81a7834e235207dc44901f6347c40d84050a3a210a07dc44909e607942dd8c0b0a3a14fc40f8821240647fc3be9207026e1f545ae8ddb022e0c3c4608e83250203ea460d3291c3641d473745bb89e639bc28c85bb1245229e46a927b20e920ee1738e6e8b7720843be8137107513de27b8bd519d214740a29461165113de27984f7118e229c46044f789e605145bf85bb09ed23ae19484f311cb02dca4c48d989e630fc70587870b1d23463be9726919b1adc68748cbad9a2e42453c44309ee3504453858e918f147427b48c18a7e516c40f88cb177d22e6225945a8b7716ec2c748b38a3230b2256c16b095922be9038863244605ac5f448ab8efe106a3b4c7692985229e9b19462913f36e435b9780894b129461f48999d761adc718488baaa604da442c8850122023c58948859a6e02345ba47638a3a1d8c2c74843981620ee09e8b5c905f0b9c76447a3a4061e8c5df481d987e52bc76548118a4a4d82404c6fb2549201e57094af16fd200607680288ff70c7c18e8c3e8d1705e4023460d8c6e18e434586870c1a1fce42187ee8fe32e449d98b7e81fb08547824003800603f2344c0030d111d460018750801b000c006474780061d1a3f7c0030fdd1f3e001936e8abf000c2af474b80061d2a3e2c31d06362f523e1c23d1b351e8e6a982e71a811e6679b8db924d23b2a3cbc2e71c751e461b48e6e8edf0cec08c86290612079497c93892992232404f818d29da1dc23b4c0b70172369207dc0fb1c35167e46a859e8ec3079419d81190df214cc123864d2ac60ba491d867f05261b6a3abc5931d911cb66fb8cbf0e2b0c240e2816b0c2e4bda362d63b10024eca35fd2330ceb208446946138886112475343e3a9920f8a304c7d519f916de3ea8df68b3f14fc28d8eca8b2b110c7644593888600fa2b7c3351c35157600182fd065613cc29f92af103e208490191ff240e0b9c80a973b0e0e19d42d885870bfe20ba0ddc1bb01a60384b3e455b84865a322abc7d51679142e9d68be889ff48cc41044f797aa08dc5df44d584762e9a269c5271d8d13363ea8c7c895b1f546b244a58d6e2fea24bc1ad122d11f628884588027004c23643f186120fae0b5934c86af05ac43143538eae1f521a8d3a5249e104a1a7c18d045d0d3619e962a8587207c36b42bd85560532146c6b70e050a261588330837b0bcc94091f92ed103ee0f283352296553ca6488c9033a06b207ac30729990176a88805d1e6d0356187816b25ee0794a7a921d04f209cc16a825104a6166caa781bd03ad0176001868f00aa488ca6f886f01d203d43af810d23da4b5c3ba403786f24eda00ac7350241001e2e5835680070a2406a8007002a000c02e84f502260d4c1a8803726a214f437982c5057e207c51f8a8d029a0fc407d8ab2806f0a2406a8007002a000c02e84f50a3200dc5468a2705fe24bc53e82bd13f65da415583190f9a1f4496081f52426481c3fc85fb0d0a020c2a0843907d629849db92a306ee0f5c2d3838a85130b0c14480d500ba0d3428c828c869b035400387351e1a06e44cf823512cd0b0e00a805d0aba0354146c0070006017427a811306a60d3c1a893510e6a02b4782902b0b8a23d41ab4289800e035419f80150006017427a834f06a20a2429e881f051a289c1f88a31252e02bc2219274851b1a14001805d09ea0d4c1a682890a7a2084402847906a2044c9a882bf10561f4c16280d5000e0d3c2ba95ed051a1cd40568f052056459c2e283568513005402e8519144e017428c8517051229f42578a82857b035400386d1071629f2146ca010d4226ea144c00305e2017434284f5069a0d4c23c8809100a1e14410812700ba0a16070854081ab11f402e876908fa035400a8a43155224bc564828513de000c02e84f5069a0d4c20982c310420aac4028a1509a611e206ac47d05120354001801514860bc402e84f502260d4c1a893510a7a0b0c41582c505561f4c252428988fa1da402e40d588fa2b2402e87690de6000c02e84f5022624ca01bc03700b903460579274806f145c3e24007800600dc02e84f502260d4c1a880d5120e034448986f3000e) (ReplayFast.packedGroup 6 0x302c2fd851d0a7e20843fa92711cdd08ce18988290c4e3a0c43688e9103e480c8ff91e51c3604f46058f370eaa503c80a80af1b0e18d4358938f04660794a6044cd858e30ea256c09b005111ce75d8b912ace1df4410859e86432d7406a83211cdd0d3609e8c3e864313d446a881f10421df43fa851909ea044c04784290fba48c49388815079e0afc6ed85fb0f5e53942398e7685c3155c68f4275821a00363bb800c81f713d42788b7481ab03ec06a82751aa20b8411b8db7048233440a28b8f28c61dec901882f0e7a573c3268ec9187a3c7483a818f1c9509d606a814901f6035413a80571c1207941978ed9069a3b7428d814502822e3c61e84f505ee5814195971f024e207c266427584ea0b860a48ed884eb36dc18195850ead035607d8e81048608f41228d511b6e334406a88411dba09d40a18335031e553c61e427590823b7472586b7028e050c5c78c3d03f30c842ba40d581f63a041218d51047a36dc0f2824519a209d476e80d51c9617d43d5818f2c2e0b8416d8c3c81ab03ec74082751dba0c7c76c851b048a334411e8db70486354406a8b8f029613d417885950a7e2084415877d0fa610a41a28eb905461dbc70440d5827a055c61e8eb901aa23a4704882b05da07e213ac0fb1d023b641218d51047a36dc1228cd11286392c13a8b8f09ea24642ba427583ca1f84057813d02ae30f475c86130acd03ee07d82750292156c42085790ade051c2568143031e1cac17982431aa62efcabe8331056233f2395cd1f1d062d7460593732b8e1dea256c1470ab621040a1872b0486354c27b8b13095a2efa395cd1f1d06386c5ae8c0b227a4dca304ce830d6e386a2bcc2450482347a2b7cc570486326a2adc55b126109d607d814901f609d4395856f048a182442087fb03ca15e42808791174e334c3a484ad281e4f8c3988635191a32d419a8503089e18a4aa7822f1eaa066c92684188f23140442087fb0f221e643a484ad2c2e4f8c71d94af0f12480c90387cb12551e663fd881d0f122274903816b2446382a3c8cc3f115e1f342ba960117f64f1c5f4457997222bec57096170a5206f45a6456f8e5609d407d884103ca3a0c5ae8609181615bc3bd886523da488c79880832a3e376a2b7c52923fe5814940856e895b14043a4901484eb149c304872b06ae140413a84d50af208f45ea87690f321e2444e920709591cc628095670ea61e1437188711ed515e63c88d8684eb03ec39d852b0a4e09d419c8fcf0e621914490821484eb1824395835701f609d411e87c51aee0aacb4084b71b5909d625b8e1b0e7614ac2938e77027e376c184816b04ea07742bc933f04e509d6184816b04ea5c2c77582530e6219240d6472b828e03ea304c14301f5149e2938c9b047a31aa293c2450476361a26ace83047a36e21abcb5d047a2ca207dc0fb06ae13546a78145171a00ecab98e0689ab03ec1ab84d5028a0504477872b0c12149c06d824128c22e445708afb244a508c465472b8c9a1cf430484390886038433688df16fd149e5898bbf0f1a354a27bc8cd1aa5135626a8d4f046e36d226ac14109ed0d5e07d852706ae2e3426a872b1b69135618181412b0a30ec76d875500761e249168e0686af13cc29380fb06060d5c02b814111de23dc47a43578a4e03ec0a0835709aa21fc07d87f1860656121abc1410ed213cc181958511061e641ab878f0f1a21f43f88b28910730b45ea88f1187d21fe441823b10fd220e57d878d19a5135626a8bd486af36e45c8858f11b20d5c3c4487f965236e43c6c51d09e60cacb8f91ed01c2034cb79472d913e08ec64686b719a5149e0a280fa8517146446740fb851603ec0a5450b85e64844a4744cd81c214fa07dc28b099a084c07d85271cfe28bc68f8c0b1cde142cb9784430aba3a0a293c243177e353c6a084f32ed5142e73f8d1f181639bc1208c9b09e60cf4469881f1042480c90390750faa386c8718dda81f71334145815701f60bcc122850b199e30ec75b831d0076381c7638527017252bc3c692030eba1f2cafa86352c2652d4724450b81f6091418784cd02ae045c14584f30a161fecb9786130a7e207c901975910391afe229866a8b772264912450b89e6079437c833d0c9a1f84174923b015e16dc12385150c263d5429f967d040e20845d3816b0a1516de149867f28ed03ee26681571cfe03ec73244cd8ab624c414584cd047a36d45ea84f32ed63692266c28b1cfe361c605858f2406207c73f8c0b0a3a13cca74966d0a7d0a2e09e892f099a16dc12182451626353c62b8d4111a6208441592070fa6488c2ba8cfd051623022dbce7f1a3e2d742abd45d1cdd13362dd8245099a155c5c68ccf1db600ec18f96031c0e21fc39093f30c6a584c5c38e488aaf079419d81190aae16dc35f86290e5a57cc44188d31042481c919886311420b340b78685121254cc9ea86d90ee24aec0c64883aeb23b2a396cc7d19a632fc46988211056484444146bf89e6184c2cf882110561df43e981371d7637bc90883b88b6f097418486bf0e59155e2798b7f15f62e4428c844311a60c7c957881f0c6a47fcb0988cb0e3d133619d864d2476061c3b08309059a14cc12386b1099a381c66787032a663922266c33b0c9a48ec0c381e50ec20c241668533048e1ac4ab184f30aae16dc49a8629127613344998cbe9277)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ae40f2938f0f2a182e90e87c529ea1e5a1b1c13d2aa23dbcb5c81170dfe1bdc10c8083012a026c01488010a360c7c7b7881f23fe1c84b8788210fea07cc40e875711e22f3c2d888f1102a49c431b88dd06c6182c35987f29003452c3ca87c582d650d23cac81f23fe0914b6d4559827a15643ca84f129d239ac6148df3063a5d1c3e595611d591e5625785590f291e6611e8d6a817f219443792030ff202fa3cac13d0f2a14743cc8de11cfa104c40f88212406481c2c791511b1a3a243e287a19c4241d473a4799827a1e5428e831d2ed61e823cac79518222fbc1768c39104220ac90387d310ae5d1cbb48c45063630043e28bda8ab312bc2ac880129d213c42778ded2cde580411e87cb1b3247fc3e297128ab312bc400831f0a3604f42ac882f0c66055c3cc88e51ac120be0ab882f0eaf08f45e84559863e146c2ac86330a7a207c410882b240647fc90387d30b1e4054495875710ce1f14b008d6090cf5d1c6fd4757863e5d1c8f28dc68ab3219c46a881f105647fc3e9882f0eae1f142ac41a985da06a22acc31f2e8e1562433c31f0a3614f45f2883b90561f4cba3482f888623c41a48bc6903b2f4c403c59318552006257830f100213cc27796eb1cf6028431892291cda164c6c24801900218cc195851b0a7a526484c8821016e481c6eb8d830d6e1f5470b87c51ce512b604a84ac900312bc09e8bdf181213bc2bd946b181e2fc43e287fb9796164c60347c5861e045c0f283351012189c440886d0b461aaa3e1c62724511e8e8a88e728b3f13bc2cf47a19bfa1e66176884487df09541f74797812a00a23c8c4f309e23b022c5c3a110010a8e6bd8d690546162a3bbce691cc645446ea476982d622023abd759184e2fb422483488e93189c4364731acde51ac70f472d9b32164c752472b83ca081a387ce6111e23602336c44308923982309c4ef09e230822ddc4b308a5167e2788eb48b2b08f45ed45799906317c2c98c788adf0794297833d0c9a091c36386cd120d159e349855ba3ca1adc15393668ab347945ee41f1887607c49d94557854e590a293cdd51ab61b146eb4505861e4faa26ac6851ec50d3623980d501560c1c9ac924508e603542c8834d09aa0b8428280ab01f60c1c1a583170e5a4262282cdb90476334a26ac0d50a9202aa1a6c4a501aa02ac22c850908e6189c1708591060e4d64b1582d706660cbc104816b09aa1414224834c8a0b38c46f7813f1d5d0d361a6854089ab2e445708b2911963fb2266c2f721d912960a080aa88e703543a080aa869b207c41091ff0efa1f742398e0a85c305140554233842a1022055c0d5046602ac170850527a2189439f89410e1e55ac18682cb089e12dc2ad85790ce219b4420856f10ce45240c68357069a090c6a98bbf122613dc9124357831e58621a6cb5d06ae376a055c0d504664f441a684a505c202ac12187fb1a6e2c4c5df89371a8102ae6058e6f0172399468f8b5d181602ac74144a581aa08cc9e888410ab50d5e70d813f1ced0d360a3823285c3050c119c2331cfe035401d8e0705c23b1c1ab8c3b063a52bc90187cb069a580476d434d8e6a16441a64357847a36d4190834c85c308cc73f80d51d6e3b1c1708b8d2ace1dec901823d1b6a0d5c76d8f0d09990d5e1708b8d2ace1df43e6803b2c02381a170c13d18760b841a6c2431a9d0b8628883130076381c31388290e2e3b6cb00823d0f9636d48ff88812452405402193910d6e585c72442898f4208b2119c28902960a241708233069a1c642ad8243048a35045898c57088613d42cf9707103e18d48ff970f0d6223e427b434d85120b8406a89031e1a156a144c2e1051208cc06a834d063e04f41218d41257e2efa1a6c31302b6090c6a942e181aa0a2411994e905c20c840a542e1a9d20d3417084f5069a53a4312823d06ae149c6d288d5104220ac3be87d32dde580404194871ac90d36188815b09a90c868ae88810b460c4431292290086079408c876f06764e441f78f5f0cf606343d2804685c32ca42c98b7e851308cc190828905c203ec442834d11d22084121877d2dde2c4a170c13d05c213c41a6c2431a6d0b8630987190b3e207c12187a2851308cc190831f0e3203541888627051203ec309859f2e0e207c410863524061df4170888103ca48a40218083261e5bbc117833b100d0b8611e83572ace366a144c0d50c4e0c4438c886d069a04f49148613048a0b8427882891d4e308c65a86470172584c2dd42e183ca1c642cf9707103e18d490191ff1eaa5c3c8f283350f2e0b82239d1e51b950b8648684a485130c4431392291102010c27882e118465bd402693911bde064c1768288869b1c64309813d0ed20d34b3e8882869b13c43e1432184660354190834d0ab6240c786814a869b0c84309813d048634dc5df89130acd0c8606a83110c4e0c8407d8613069a22040f2922900864c3c3f08472869b035419080fb047a0d5c6cd89291b490c864148ebb09e23b2cbb5834c85c313bc2788eae846703541198b5d0642399417085571d06189427a83111cde164c46a8d87103e208491492030efa020c173812718160bdc3b78dda8aaf1cd42c882e086430c84119c0d5062608cc0ad8e83027a302c19592bf1cdd08ce06a8e650466347c2ab8e8311d2207c901813d1076302a2abc091089213c439a855927fe) (q (ReplayFast.packedGroup 6 0xc443138531023214dc111834922ba1434a34857d0ca6099419b95df2c5e5784961879d07030fdc1c082dd00b2018414b43f7ad8a13841ec84a901925a2c441426580ee026c085853704460d248ae850d0b22150441587d30622189c29881192e7e0994333838105ae079c94b80c900c2076c84a97470af10e06104820d0b460fec9da4265a2ba5774a34810b0622189c29882652bc24b0c3ce84a909c25b12132c54110561f4c94b82d711960834041838109ea13bc132960116750e062a0882b0fa620843be96ef04ca580449a426585622d0a111c3110e6a0a8c0ad916707ee114c35f919a82170c4419d832111021f0c3cc929680ef04bc04d81f3091614dcb3186a90a82208441192070eb2088c44f891900ee1d1448891e1228e146c22983df0c5244d486b91ef01d2013c08587750702183c382975b05f22cca03bc5310916200c151807709d220cc0f2824729ce24842d3956d08a60dec13244e989d2155c8a391a923a645fc849915f2269155e333865f11b2076ca508c730aae3212274d13f219244bc8e3919722ee01ac8af4265a192471c1d191b68447150441587d31042481c3be809b2cc614c429b826508a618a411187c506764a5c2ca88c109d224247b588570d1e23da484ce111dae56ac5cb48c18a6211a449e47c58a6e026cb31854110421df4903882b0fa6099422982230e8a18a449983372bbe57843e297070dbe18d4358866905360a7484582cd00c24c5a3e2c23d0f8909962a0882b0fa62084903877d01361aa4b31853704461d148f0919b22624334132890901ba5bba111c80300ee230442b893105da56acbb48b5080ef227429886d104464a2c14e82cd00ed24f649e809f0f4124f6aac820a926f395c5aa95ab1ba50a8e25182a2920f3954483803f1afd22ee0f288ba92132d0cbac8b4091ef3814bac8e028f33010c98743498f32150441083490efa24da3ccd6cf11ee1e6448485410a7a1124262894d16f524ee3ee974301ee398a49bc9352ace08f46af4935847a2c6a484c82b0fa620843be88f70f3256ac4848b2e92675cfc46088572e8e24c65a085751b9d23064608b890aea3912460c8c11ed524be224876292570bc45cb49299cc639ec47f8b5a923b3a3c5b687dd1bd1246672b8b551ba657fc72e49119cfa37844888b62922708ec64c4911abfe3a22486c4491825242618d9746920f397c481c23d1b2d23de73e823d1b651cb639680990051008e37c81e5004523d604a821891e30c74ba348e5a14606dc8b848d98cce4252466c51d2cf50a8ea5091f105b1026e04d88290545096612c94148e03186c2be886c8c5f17cc03f42a3895e026c187813d054615bca74862f2cde237440f88212406481c380823d11dd1c062c7976b1b52215c6d1462facde237440f88212406481c31787010b1e362ca0b8d5a8e032f7c3ea8c0e8c5f0c3cac08899181e3024b39868d0e0205ac2fd862e9133163c6c190751ad90a8e09e830f013623942b788cd0a5e53a4b3788dd0546088c36891672516236432b829d05ba09540ca88988547208441592070fa608f44778939054523be5e9885717b1239646686a9113e53a429b866d0b76465a46fc16b23f5233609e809b061e15bc46695512cde0c3c46c816b2a3a031c139933f0b36082246ec5410a7a2354224851d183d2366122823d2d065dac63348cd827a0c3c04d85372aa215bc065866d0b76232e88b80d7214501de16e8077041923063ea82f30d1a5da46e448af8a320d42434c869254122ae106820b02f205dc0238059252e119ca1b489fa656377c3468dd8913b0cfc30b86230b4e0e9432b94a08bd70c7c40f85eb10552266256820c8c5f09cca9a82788c3b18bc30e80468e5b1cb40144885a79622aa441c6d30d963b8243fd5172cd6119c2544867848a08ec6c64849849e1b4c00b482f9cea02ec6c6481d8cca0832400d1e51ad916968d983ed0b4a46b23fdc44b08863a623f9c44b08923a423e2cdb310ae36fa3d1c44308923ab23d0c33b12391e5e46a8e748f2b462485583a323251d5e48888488e5b016404047218896110c2248e8a8d7f43348dd91cb0746509a2cad27f23e248ea274c4e909510fce29880c107e60b6a2acc7a31cd913a635886de87e711a486a409b8ab2554404d84e909e613c42cf83f31d8113a625785590136165409e955109d2147473584490a7e207c901858f1b1a20849038e7d0d7e3a249d282b9295e39d235fc1170dee452c3d04595827a156404d84e90b2a5dac305c23d1b5516562ac96b90c1604f404d84e92ed614161228cc489d330442ca8c112d72182c1b1c2451759026e2ac9551013612bcb7585592aa2026c27884ef0e5a1564aa8809b2d72182c1229718813712bc2ac809b06c618cc195851b0a7a526484c881f016e1ac48ff8d83271e12368f28e1686c704f4aa88c05091a207c8ff813d061e045c8f28bf1049e4fa4abf84e922961fea04dc09b06c618cc28d85590a7a207c90191ff0b1e47946b9824f0a0a0914633409b86c6146c2ac809b0a7a18cc40f8821105647fc90387d3202a1ac4495938f23ca38fa04dc3630a361564aa8935f04320254b5c809b00521d2430591ff281e18d490185370c4e1f240cf84b326821afa1b1c3630ab1182e0f2860a86c704f47b783630e425d6411e8bd88e43207c8ff970f0d62) (ReplayFast.packedGroup 6 0x32bc47f8cac842f0ca410b92ae86930d2484180dd21c10d2606b80d320ed0a8e0da9096851306d484e4223901218720d8c4e30d020ba20d1c0b91b55042e2f1963481370be417b8b6080ef12bc04d85370296026c11182890b22598c314810b00ee1dbc0d881a30546110c73a946b1c2d0a8eb3182a30a364eec1a441a38612093c19b95df2b425a740d1816b262d06c603b82890ede18a4111810b0612223c401833f074a05e498b8063067e223c1d2876f22ce20cc25981790c521c3c13c81b12216324c2d087568513026c29b814b021619b404d96cf044601dc184811906fa079497c88f7067653240c68289247617ec31381ad0546067428d89290a7e208490387310d1a4b9a1bec10b0cda026cb67807706fa150440f882123fe1df43fa891112324364498834886fb088c03b809b0a6e1afc78242a39cfa2d8c2288e88844701dc04d85370546088c97c96f50e8a14bc12383f303ca0c242b7837d0fc1088e1518077013614dc111876f0295088e15184c503ca042c03b8309013614dcb67931b0e8a22043e1862702d60064999952f229656cc18b833b288e19b429f881f1042480c8ff877d0fea24642468223295e2b5c15f8c048d1714c43d044c58546079403b8309013614bc97c82470ade1f841f9837d913a54ba151c4af096614dc151874500ee0df48ae869f0d32189c98d809b0296042c2828541103e47fc03b81190d161c3c42484c48d171414345437d8a6e0a8c3a2862709660df2433c2bf1cd50df6085866d00ee026c29b837d08a6241c0a5810b00ee1a2c38784a30b4a442c97a468b8a82207c8ff93030e1e13161a4886719410a8e25984c500ee560439a810b013614142a0881f240622641518c0f15ae114460442a3911e18a439a852f06120a8c43f82dd04a61a2ca7b83f28a0b110c2258e54898b14dc98d853700ee026c0a585050989246673e8b631cd60afc73a49119b06361458f82bf1b010dd61ba804883e324440f88c06922302e405d8bca91ef14bca15428983ca0c249c482092a5e19a400c8177051122ae34d81ac90930cdc424468b86125284324868b0411223e0f4956c8e1f0c249d144c580ee026c29b96b90296200ca5095e1261e192426246bf82961be4282c89d109e052c1848803067e1b1c36695e12a5e4c4416e8179002d131644e833f0a620c24a50864511550df61bd85a106f90fce39286be821712bc04d85370216052a142c31f063230020e2cc2b10ae30c2085c10b09ea01dc184809b0a6e04640e288d510421df4b778083050a079419d94c90ede4be491487c30e56185c2388513000205dc1f94207911e081a142c10b05e213d40e288d510561f4c11e88210efa5bbc0419567103e47fc03b8309050a13143149487048a083416b81e72ed24a5c064969d18c113161788da111ee24c4b874285847a2274ac09487048a5da463041c58232042c27a80770612026c14281e506761dbc97c94c9031a08bca9786270c2e22740e2870f0a0a20847b7428582160bc427a8077050a244448c8627098a08f46d59769213235cc498c6b12605131637b81190f961f343e891ff0efa20143fc956712624574342869f0d321314499833710924e7a262c4f52dde020c2098541098a10e423c835d082d24ce76291e51c7124c6756976d1d49246611e8dab2eb236a2488c31f063636aa47bd7691ae1230676b91e51c890a1608582f100ee5604142823d2ed235ca142c4f50f9a1f443be87f9050a5bba387c77d240e559c75288571d55042e04d853702961c3c08580770612026c314876f118223dc27788d5103e47fc122823d15d62cbc0b5970f23ca47ec3588b1d05ae4e7a47bcb8b0b262c9a460c15b2cc6235441092071182226e11e8b2c8e1f026c29b814b0216026cb6788d51042481c40f91ff00ee0c2408c870f03ca0cec97c94c9031a08ac117952f0bf6189c44e81ad09922e5c0ce97028e1f042c04d96cf11aa2084903881f23fe01dc18488c10e1e226c3138245047a2bac597816b23ca4c4458e95e12bbd1c3e401889d0e1e57849879487048a2bfa460c23d1ed61a34593410b813614dc085814a8f3b2b542c78b1c8e1f14c419f87350e5e02b48cf86450b4d042e04d8b7d0f3a208490388571706042c387489b847a2c9c42b8b2c90032b9c2c78b2e8f3b026c3ce880116f9224628683bc9003226c56e479d900201dc04d879c9003026c2a087c588922dc23cec76f0e1f08f459246bf8f4a169a2d9c5b32b5510be28c83cf087610ba307d5ab0a3a16ce3be8821082515e6ada826a87d313bcad5877d104214f434984c509b90afe27a81130a3210a404783cf24620afc1f488148a9b07242a6445188a24e5203bc4b300ed15a628487350ad1155e31a95f48a4f13cc22887d489d314bc448403f97ca2fbc01f8bc6837713d40dd428b95be2b9456e828b15a50e0627984f516c1099627a84ef16b501de04d853700ee052a111cc090c6639b20f8c0b71b0501de257809b00ee110c390844b16ce37947498e552bfe0ac474b85b30622056c3fd40778a62046404d853700ee189c188810b04ca150440f882123fe1df411183f706920cdcaef962f2bc207c48ae850d28d215f43ce865325860e020f8c51b2d9e1c3c293893b16b62c7c0f88b5887ef39f46f095ab16c50d26246803f1001099604d80770216))) (q (ReplayFast.packedGroup 6 0x4443894497a05e349223ac4f509e22c8a1f3c51917a10f6e70f93fd1a090e9628c851d180d0e2e40d93fd0c0e131c82a437d8d6e3c221b5cb2d27fa2c0a145c2371a390a26186869f0e21096e28d84748403362c6c18cdf0402360210bc2371a35080628c881a83df0f6c0f741c7830a010c10c41c38e4e01220dbd6ab01364cba0d8d6fd024d05d60f28174834b1b441c541a380561cc4ba0419b9042028690380a083332364151418385fe0d42052c0a522ea06dc85540a583960a22050d3c911a101de3659618807f073c0e1916a803700fc03b801b104d00fe26280cb014a18a4262803f0036164403b8303069202849ac8199033612bc357803d0872598cac28182833706949ed85c30cd1066601e843906065614100403f896601dc181801b26b202942c88141028a0d2c16b83330c5216ac46f8083051612bc2a0881f007e2082052c01b00ee051425980a48307068c28d82170a7e207c8ff91e506d60e92052c5370e42114c01e960b2bc24c3a031c32d101100f6b0780e301b6420a010d2590e221424a34401b80ee02940f2832f028200844768f55004201dc05288ed06060794314820901061d0439e801b028a015c0a082270cbe196c984806303b61dfcace909502b25cdc40e853f0b4a20843ce8cac8037015c19781e506064c642aa85c9038e23b4314809f0132082401e81830aca006c0bac19b092e009c174401bab66458400d825b26261394174403d83ca48e40c8818d2c121cb2010c077014a0cbc0f283030f1a00840a2880906da00f40d68680807b0294010807706da0794181814500ae4c642aa87ab03361cf43a0865f0cb6195c104877f09661c84947859906f9008603b8303014a1e3402b81e5065e06c40a0814500421a043a086570cc2199401e8061122e595c954924d07ce138c7af84b316f217ec0f285370e42406c94785a502ea13ac28a853f10421df4903891d24664b9c3478b3482eb12bc289402182ea01dc0a280a50f1a015c0a0832f03ca4c643a0865f0cb6195c401924711920064ad989210042589433f81991196150c37286e723bd0db60ce836c8d03079418186808c371c3430d90d490070cbc0f2830305d2195c464478d8056021c398c5fb2665125e12b819d092d1afe3498c368d073334a358c8a89af133c9a7405985ba03b402c40a5896601dcacb80a484030c0c341403fa4061df4903803e82eb1cf403b40a5805e029403b83030a6e0d1c401843908a618a439e87410cce05040a2868311b21e4c78081750106080425785412cc6207c410920323fe1df4903803f124a08ec1d284d70c6641d46be44d79b5651ac6b943a597a22f249ce8bda807f598c01f87310d7e20fc17391ed1b5105d6773820d05ba12bc1e38175074a21fa0bac5411042481c3be881f23fe480cb31916d007e0a6c0ba883f0d62405426b89088d070564b9b86830f1a14fc3b1882117562344566480380ee029439e87410282051440185990886112c3fd8d911d2e23ac60a45998b32232a401c1592e6e1e34401881d8886112c652480382b214fc4109207095e1d8c5d58acd272a2e923c6cc6718e218cc5cd4599854607342a185c30bce16640e080088d075cdc0ac853f1042481c341941718de1d8c5d5468398be1d8c5ce4543a18a035c89140a580ee565c052436d8da60a7201fc58f007e505c618859318890a2e221844b0ff63a5c60a8b671bca4dec7124199888611243d18eab16e21e3460f417597b2505c5e340a5895e05d41b680a500ee0d1c31486670cbe2484af981db0f4a200c0cb854282eb0db4052844d06da029421c807706061cf43a086290cce197c49095f303b64c043d287730d5205140a096630a82207c41091ff240e05d40419557103a0b74a0a872d03323b8434186b105161d8c80a8dbf09ae20fa145c5411042481c3be881f23fe00fc14594172b56230241fcb2d0faa2c6a398c85923da24b45f645438d96011a1b6c4b306da029226bd2231ad5029603b8347060602942598065005e027c39889210c521dcc40186cb0da6011c0f487a50a8608243cc84d710bd200e14e829b04aa0654396473180ee02940328083096605040a2873d0e8218a4b31870f02ea112c22187fb28d638920bac7310a81029603b8347060614dc0a2814109665b3c0328083014a1cf43a081751006174c330870f11ba207c4108823240647fc3be87590d7e20fc35890d9202a1ba45e9868d17b120fe14e829b03a64ea2401c0770e820194041910d2d9e0504980872111ba1694410879d0efa24720bac4b3005e128424f84a302ea0a6cafe816d05ba1984104479da40e1df48f693c2814b020c259802f00ee0514b6781410e7a1d0405286610e1e2374398c81f1042480c3be86bf0e6251ac496879c814b051400c81db004215b493e4021828a0d1c18195fd03ba4c0498680a504020084b2a4801911a12b23ccc65b03b51cc6a358b3123da373a35fc80123da049c17b8e1082cf01640b341758a260294986883e806300c40ba4681a48e1e6410441a38d0202dc0d14681986602ec5ed461dac5e4a5a151c8e503960a8a0e3c6fb0c3a23220d9c009038e428c0d99170838f071cbb141bf916a27c485581bf22e915be03081da86fb16941be44e383ca0c0c9e6924686e70dcc1e544c5828201da1d2c4cf09b6106a1becaf31946) (q (ReplayFast.packedGroup 6 0x1aec68a41e783ce02020bcc23d02f2262411e81791332336c1a683b306221b846b582f11e9a20843be842902b6357a370c23d02f2090c66d834d086621f43fc89870a810ece11e81791ad213cc17997591ad6266466d834d0a2e5d141a8881f104220946b1925d10161df490387ed099222842fd8685027a0b6458d80af08525bbc6af808309724edc6ae835d089635841c385710766132c3704999847a05e44c48933a8ba35821f5c6a11ec505e611e817907d60d3409e891d0c4e5bd449984f51e9a207c41091ff0efa10ccb7782450106521c6384933964a2cbc593806d888601b21f5c3eb027a0f8e186873502b60f8a1f5c13d048633bc6728b03063e110c27a8f090d621adc9818cdc82f308f409e8999069a24cc28b830907d60bcc36b88211056481c3e988a1048a5da4342817927d22c720bcd20711421a1426485fb0efa13cc0bc96ef18c2020cbae43eb86122cb41788f4d10561f4c122976918de0fac6bd4999827a0d04b72899709e65aac1218ce50886234c2288821104a339c3be92070fda10a4b7784c91142338c04185fb0d0a4edc25c835d19c2037425783b5070e03524cbcb2d19da51746d44933926604f44ca493386123d3440f8821105647fc3e98433048a15d46df8c711afa05ac4994995965a5d64597471189e613d45a046598d6a42621f1cf05015a0cfc054830d023212d4144864907c60444a5887110cb201923e2c4430f89264e3a295389323090c581498d972e518c6ac4989827a2c6a3fec8d50ffa1d32446c2f31119261e2218d60917b17a445e498591aa39024c1c73d0c9a3c723b3c6cf0d92053c1e244658ece1194b18498184c608aa393c7df264a19462cd866882ff05fc393866882fb05f432843c5882e4a8c1bb83c48757428c85283ab213d25f696f91a892f718b434e886c92f30b5c16e82968f630bb435b96150f624fca357c6af10ed25de02382672c9125d628486970b552576284895c8423065c10846dd841608342d182d70db925ce27285cd04591cce3998e8692df09549ea44378e6a12d478280ad0b8a10da216c735096a1e7c21648938656480c8ff8f37015e50fca7088928e670da47384651a06605fc20d4383849e560c186833d0d3e0e0a327c6b1271d18ae1bc87d887b3105c20c837907b200a2078c0f104e90e0e34c838303924a84394819d0221134e29184d2870714341c1872904291536158896e841f0cf429789730e6619443278891022218ac107854c92e70c4c28886c70d9a0e0c2a6872912e318ac4484935899e04ea449c3351125071e18985112806071a357c7b30eb6077c35746b38d6a4d9c93344e5896a1024a1584cf00951316819863e81d71bd408a91ff0f82405435980ea885b12d439a8437009a187c4b8816885131cd421684e484db12d439a84c5265a1b3c144412985ee04a4349826c8d5f0c4449a42bb856259da148c29105761aba126c2ab049925c610a9348929b115c4a6496f856a31fa4b6c68f05f2230a0bbc177005125ae1af90fe8b130c7c2c493ce92d3147ca18406f861a01ba4b3c2b328010ade15b93848d2b1d3405544dd8d2a13724b1c16b018e48722e3c5c70725258618194cc92bf5874b0041f98d6e07e24aec3110e2e5394a604957aa6a53024aac3110c5a22da2e3c2810b8d0fbe0f2833507dd171e2e3927f0459254e074800292a31a3c15886e4929f045c1878022929720f473148698632138a42dc6bb10b5132627984c8898b1cd425a84c50f3f15843cf44c38886130a144c6c9042a05a4144479f8c921e7a0bcc24f02f20c24434494988863a924a2c1eb005124fe68b902f16a924f618388c7099e24ea1f0c86507c221aa15bc78f10fa0ada49dc4b50e6a08cc30f9258926b0824ae187169267093c4344931899e091a494c2b9085124969388e1692474e14682491d8e6a06e425a8f05015a171408844598372116425a8111099e19247ab4869a40e4e6a0bcc16b06120ce41278119299605e410a94a110d20b6241bc1eb113117c618481e50be220da48dc2dd059e09da48cc6f7019d245eb098c8092232cc458d961315d916de2db822a920f33a48178b2880db1ad403648f79fd2499c5e4443b88762c92475cfe915a923969338b1e91bb145c28c8eca91b31ad486c48d1848634222aac5552ed10176911886524060172460c4431d5522d669e945d1d59017e02f8540913b114c33745a18cae0ef22cec59d0b425d7a391c64b0e4507660c781d891330cd497e4893831e4acc3d54175800205d2446c2ef1ab121fe28d8ae690bf1cd447b4497892e2d8a424c52f118d20feb0293ae80e701cc8f248278876096a38dc51b27761c6a40dc51910070bf41a847c38e7a459a1c5c4f10715155e05d85568f3b146428d8c328eff31249fe8c808ee3114c8844765978a40bc57347318a321cc2126c32304991cc6278892288f7145c23d4357866a0d5a396c2dd1235026e176809a850b0c74142470d86221f0a1a6c01b06991b9e0f287aa840b0cd410246e585e2224a23dc4ef08f51abe18e87648c0f0cec3b841898b360622067c309019d14ee27a853a8b935bd459b45ab8622189c38b459986360c7c18e8bda8aab47e48f2454389e6150a272c735096a13922a1c2f30299139618684c502221344388861f02d2169ca8144e389ea0bc40a644c5861a) (ReplayFast.packedGroup 6 0x35b419196a7014e52620bccf3103fa337a078c1250a3a1bfc279853d1042481c40f920302f2065c3428705057203c20cbc30b095e4fa4b4b80d482f31bfc0bc8d8529d20d344c48d80824b2f2c092819707ce1b5a0cbc45915a213cc1798821032e1df49038309024e13240fe8bae88b313cc18581972e8a12bc5ea419785e6208441592070fa62284bb4868527d22f22092d75917b60bcc37f8bd311de0d4443885170fa62f54bb495811791029e02a89530249022600b819708ea022418095851b7e0cac28e8145165a13d4a308659069a33b2044c145106a1d04ba780a71322147429e88210efa207c8ff92030602022422c9359069a4e14ba48d7c88b3147431d9749120d029e41a89910a3a14f4410877d103e480c3a0974f04da0a2422c87eb014e241a3f5c51d28c233a49c28cdc89ab4afc59240899322147429e88210efa207c901848b003618ec195946b21323cdca8886b100aa152c58e8d751316022466e447597b211d45ea814515a213d4ba2881f23fe15245ed865911ee0c5c3f586990a965e8cad04475828a2b44144801b17b62a245d74273aed6368a0cbc017032e247426a89ab04e622fc23a83eb132122fe27784f1098202ac3db89ad2d36554445f49ad87d600b46b84273935609cc18e96a7061a02ac32c81071afa09149a6970d02d631c2139c9ab063a5a9c13689a5135a09ca483c9071b3509ce13980aa935b09b441480ab020e26c24d5cd871356207cba285a909e236141f58d809357480c8ff93852e9235b41368d8c923b2f2c5ec8bd50a2e24744d6853d0cb220ac5ed87d304da2f244d5857515a126ae41489aa935b13c42778bcf07d62f4a48ec3190b3209b45e44197802e26b40cb84d5923a362a0cbc017135e065c00d84d4932313d42778b2689ab06ec4c84197863a0a24257830d2d72144410c801b2e1a13544d8824f27d2446c8df8699032e13bc45fc24319cd065e28e853d27ae207c31a88bf032a065c014816903de0ef24d8c24319b91356a35807309aa5a6a4d7c289095e36146c684ef065603c60f8949881130becb9c8089024a00d407849ad9796006c4d5c243175d247618e891c84e706ec053cb27107a2c7203cc24f061a045c10c932904e6446c03c80a692534afc6b0491da57e36a245ec4f309de36c231dccef28c22cba29dc2f306a105e65e5851d02f10f8e186956a82f336146c5966506a101f62218d82802f01f40bc80170282356a100c8d51ac1005e0a082011b1a146c00b8d81089213c41f1801b015614e440f882123fe1df409e93cf12522c7a1f1c2011b1a146c00b8d810892337ca2d9278840304f458f80171b021124100834d0a2e14ec410877d026e24746c542019b0211241f18200802f050409e8b1f002e362c17f84f50c76337c1a685172e8a0d4441088251b0a1df490387ed23da20b479880830d0a17ec25c975d1b0614146bf8c630ceb01ac1c396928c7751746c14017827a2c7c27a81190dee155c6c6851b28c251ac66f8d6d22ba0cdc12793031dfa1a7c34c85cd002d155e186815a87cb51746d1407d828201f44d58675027a0d340bc8b331bae13d4ba2881f24ba145c0f983e51bbe1cd42c880ad0aae37521f2c443017613d4ba28821240e1df440f925d137e145c1f281372eb63cc46ec85870d0e12e46e9874d0c7622f233ac07d02f2050433a49ab80fa05e40a0823719e522aea2e8dfc90cf2d04a308d009067112c2218de48ceb375c2c98de088a3001c93294a080fb050403e428b99864e5465e4151904216a203ec17902a2219c055828b061204f403e883308a20cfc29988ab123a26ac4d680bb047613d428b853d1042481c3be881f1016497464f8c850cea47b479886bb192a020c2fd837119260e1cae88570935b08ec64b49ab84762bc2455c16b2a821c3c13c93991155268e1c3874d0ae218d426589a288a30c2403e8833027a247443380ab04ca26ac11d85170a7a208441192070eb226b44d784430d761144a8e95410d0a50824d7ce1f272a3862228cc9908a2327a4d6ce73272a39b24d5cb5b16b22d84221975316ae18a411d870f15e1268e22394a085170504145407d8232093c98193291dfa0b6403e9591032a0322145c17902a204f414589a3134b1cd440c49a382f2054443380ab134604f414582d92bc24c9cb7e84f50a2e08dc68d8d230a7a110c33a8821104a5d6c68c877d240e1fb434281271e6212e406e85fb1a2e4edc1c3835d07691f661bb87d8934704f4b72428b87c60a2a433c13d0282006c14484af0517206cb7e828b134614641a888669347346c9ee8e7290372d845ac8b0910362d6a4d0c1732d6d267e2898584933b2df4a308d3e90cf08dc691421f843e19aa304c6b50c1105460bc814102a1085e28b94610765054610b899d02a20d3427a974510421fd43be881f0612046473a882f133e388419b824f26065684a6590030b9a3a24b7a86271122219c73e499f9016497435d823b19424e4c72f83870ae2132cb33499dae22085e0a88329042e0d344cdc4f50cb1085e2c9821682a3050409e8b6302a22d5c3628b5882a304f45b1851b1332006c5ae926710fa1fe40a883eb16b62d64221940482a32d8c5ae86b502a22d824ccc23716110f6e1ed8e1493131124ba949878892516a370c6b50e350fae18683ea80e70aac03943b389ee)))) (q (q (ReplayFast.packedGroup 6 0x16a422b8fb4870b135c1e584170276173ca6b8874850f145c1c284131e9a2be20ccc625061a3d8c34c8933031a1ca444886850a6e05041f583e3039612f422a844d0331072e25987fb02820a1c25985c12d721a2c05484af2dba01240bd84270546072c85181cf2329072e0e681cb21890a8e2f385c30545170640e85410b772084415877d0fa60f561ea8585989a312c2ba8ae8884f14dc2dd4287861a3d8c19d85310a1a18944998699031a1ca402382870cd616fc2e185c1045612a416e84e1237e10620ccc66b0b8606621c2c8210efa0f542134287861a3d8c34c868507c6050421c8667050e563484a8454850f0f8c333844d08720c347b186991266063439480470d0a189428696b90d160cec94b80af095e14c437b81410232150440f882124ba1df4143916109520e14041804508aa11e62a088250eda039412082452d42345a22ac4270a8220843be83d4884f313462e807318950f56a31824315e10e1622a8541104220143be955706ba0e1412082451a3a099423c4385870a2bbc578807316010e1627a944908f23152143d0950ba20e141e083cd0542314ca318af6842f1b648f1917923360a1c10b4013861a1bdc2c284eb0026437a10bc2170d6a2d4a10bc6b5042d01d608a853d103e480c410832b27ae426479b951102aa17a42d886bd09221fbc9a8842700ea0f524d0c64d0a0e14bc95b86c70d9a053ca1485a70d460ddc93049958a3222cc2748bf693172b541028acc931318cc685498795ce51245e249718a322eea4a9d57d15d125160c98046824713d4a2f81229167145c45949338ac2158c4b846e3839a072c86786e321a11266b028499173d118e283837912661224231814e91bb146c46e493fa9f60b6a499c3792b764eda40cc19103b5124e26893e0877f47a48e68493228500fe01f8ac0877708b411485bd04c50d5619d813b1032136c1df83bb08290146391830b120e08a4117864700a21a8c1aa4929928a56ca141c82105061faa48ec6650cbe0ef40f6822e920f0b744d0826291e70c0432d9345045a0b740f685c32db2011a34fc30d0c4a3d8c286869f0d320634394866b0bba0ef2477c64d0c96195c4488744917f478c45ad1410926472a40cc19100cd0ece35a83b2850720843be881f23fe13d4a2491ed1a263fa46ac427785ba094c0e4822a82230cec08c8283022209da2efc1930bbe076a403c19d26f11fee22584430ff634a45448b668fd7481cb9e973b160e51ac58c479da12a1e4c8b0905707951d96113950d29a50a2e1458af68443030c060833b0232077411081da8733064c9044221844205c41cc473986024912040c1eb01010f9639c881883fb13c432c41799812304427788d881f70d340fe817901e2005c06a8301028a5d3c07d95852e5e0f94a92892f0f1234dcad68b7487cb2efc5708987184507f60bc83e503f91bc6a358d128c7751ac58345439ab2150c58c43e5802e03c449383e48a97517c81743e58a96006c21081450c760f9428d898711fe2f0a2a5c1450512006c3788a0d103e20848ff877d0eca40bc28d83290e3e1ac435b854b17651bc62788ae721b251ac358854b15a918ee11b8ace85932deca358b4883fb03c40fe8179084218ec00d81450a3a0b2445a83690daf5184699463b895e0514ba784d48a87060c6a644d5acc659d20fec17901e2005c00d8543084205140fe84d488eb5484a30868d11e507f600d879d08ea0bf41a884af03f91356ba784d48a8708dc5dc44d580360f9e1f38bc288eb2eec2c98bc487cf2b94a2e8c3082f305e405543e5988a2f142028ae685932dc41b48b7a82f30b24257817901e20f9c1f244599cc6060c5ab43e7add659d21f2c01700365a420bcc17901550d6e2258762859308f4078417981e208f40bc80f106b60f9425782c887cb0fac1b584ef2ce90dae73683691cf90d6e0bc80f1095e0a24164d6d52ce908067398e6d1006346a0bcc01701e205e405541f789e613d4572417983ee05e4607801b176a12bc17e8c09074a0d420bcc1f702f107f64038c3883ef006cb3f419b89ea13bc56f41798c4a53941448c09182213bc3788289182218f46034125927e394a078c089002e2f1c0788cdb069a04946ad8145163613d4100881f23fe5d243f88d6a824b022400b8bc7063a24a2078c08901e224cc58d40f18112090c0a28d5a814f0c240cd86d6814318cc6c14089802e022405380f1024a05141a684f32e8a208418080a1069a13ccba2881f24064e144109207163a4fa4342870505721352092c0170112029c0788301024a05140bc8b030a3a13cc29e881f1042480c801824f095e1faa0bcc0f102f2065e28e946082f303c428e84f30a7a051418084f3103e208490192072e761a149f48b1d20ea2c92092c51d024a339c1a882ff028a2c0a092c51d05fa0d440a283e5164d03c618084f301e20f9c0a2946115a103c65d7834d2e8a20840a280a115a1029e00b8089024a03c404482f30a3a0c74161920323ea04d41a884f3022a1bfc37980170a7a150c41087f905560ad43be920702aa029c45084c90d0a17ec0bc8995163a2bac13c824f06724fa4387817305360b3c1b582152ada2c8a0bcc30b242e4fa41248c61059254740fb835a81e3263c00b8089024a1474279853d10421df490380f1163e0bfc093882d272a1a140bc830927d2) (q (ReplayFast.packedGroup 6 0x20747db8080818f175c374408199862bfca2e8c5a809304f404082d90a661be40a081190222074406386d1049e54cc0ff8199044e0bac056813b04f205ec3518487090224fc10a83d7015201220bdc6850a6e02ac28b9663097a129c339853d0cd62084226877d240e05ec38288a515fd04ee088814101020b64063824f03fe089c05681d10da202ac28b819905d654cc36781d32216198410a85e7285212e45bc853d10421df40bd86d10156145c5bc853d1042481c3fa877d0276207a0e9c081018e0664138824f2a66415c08881410a6e0b640ff822705d6030c0e886d108a21b3c11084b9127e118c5bc8453042e19ac41085fb0efa481c383827d03a60a1e0928b6d2ace3a3a13ec81d0b4a32b2110c0c7049e54cc82b808105b204440a0853703a21b44055851703320bac06184512cc612f429e83cb103e2084226877d0fea481c09d817b8a2e091440d88a50852116209dd65f0516090c62a8c51057e2ba2063c08102220744299833b018e04ec0bd827d0cee1b6c9cc839882f7074416c80c301820b6c1d0893f08d659ac36d82cf2ac504ee257813b04fa496c3399382818f02040bd80c729cd05ee04081d10a660cec0bd828727324a4c1104287828205ec055851701020b643b281410222074435894e7212a246c0ac86850a7a03b6410882310561df43ac87d301d9088648d94e682f7020416c876503a20cec09d86c70d9a05ec0e48980842f1c842a041d38c7e169415a866c83a314cc1234199849e16b2088cf0d010103b62c286eb28c62bbc1558af0810304f408881410a6e1d14040824f03fe0674981953301da09e40cc86d50aca0604add81d125ea0f2429b87452c2107460408111028214dc3a280ed049e54cc13c81ff033a4c0c82b81990daa15940c095bb00224fa416981d108c612e422994b30ce107463f185370daa15cc2b28119097a0f2c226851307ba239c09c85370e8a0d220e7d0ab039e46820ccc279049e07fc0ce953326060cec29b9297096604ec365822702f6179ca3a804681db093c0ff819d2a664c0c33b9379123e12cc25782272682194492d4081810205040cc827d0276044419d80ec810304440a085370e8a066404080a903a202ac36c81d30bba179422983930e4222fa0e9c111028214dc3a28199010202a40ee800104e208841a441d1895e12cc09d96dd2d7906660cc8111028214dc3a2808104f2074c22981d1042e05ec09d41d396f212cc25c80ab11ba0b2429e842709ad074629b84530b821fec8cd90cd054607448eb41998d0a04440a085370e8a020419d81d3042e4a5c2579689033211c210bc0ab0db20e1410b41d38a6e10e4229854108aa12cc21380aa82e3341c0468b46814b39147f48ed68103029408881410676020413e813b01db1b640b894fb090a09e449f817303a603b440c802883a7074c1dd41718db214dc3a28a710bca12f209dd6b90d1503b60f5834e810303b428394fb02220294143814101561a1424382ad0a8204ec14180832d7a24fc3d0808109b600a420d841503221ab209dc8210efa207c8ff84f3070210cc4c640ed8222029414388dd028202ac3428537092e020c25e81710276030406182db074203b426884e10cf25acca7f413b867604ec04084d9099e0d542c5417182e20dd224bd663050614f2143c33b0a624a5cb5c84af0d1648dcb44817109664b0c25484670d4a442c0ee40a5892e029421c82870222050413c90570b7653ec28392d9091256ec26c87a08b77237436c80ab0a6e1d14b3184bd0a7a16ec53883c3270e003c2e84497892e02922efc2431a51125e25987fa814b0a1c08881410a6e1d1405284af0156237426b84af0db212e428394fb2ade122426c87a1001e177a052c2870222050429b8745014a02ac36c8537097a085c1e48a70814b0444143814106764a5c06185370e8a15042dd80a526da170c2e68a70850f125c14382ad89721fea143c4970d0a04440a085370e8a598cb4485e90156237429e828710461d6415645e986764a5c0ccd4d30966066440e4497892e1a6c3518141022253ec257818d11ba135c25c85e9001e060406386068bd31b6405585370e8a177e1ca85d1814a4db42e183bf039a073c85544d782b216ec29f44978222050429b8745246e125c0558537042e113425e4217842e478c8b088b4892f0444b4481410a6e1d1419d929708e3534c34284b308aa06669a081be82230c340cc824f03fe067408841cb9cd63fa470a41998332072c36c849706765394350827d090a3ff430f893f05ba11c224bc5370332072c36c84970152135c18686f7097a01942f2822089af0c3437b833b08a617942ef8221069224d448e4497861a0f8c7b189330c4a1a7c34c818d089a199c39485c728fa22420e5c30d0dee0cec29892972d721e84061827d2aca594c34c82dd044256340c982270966099c3cd8169095213842fc41998282072c0558199092e0e1628b844908861b5c3e242c98156145cb67853d103e20842dd91ff0efa11241c282c91fd2518c68444978332072c0a080ab0a8216ec213c8210efa207c8ff8517070a3fa412296a2870b091424b8e6a855b145c12296a3055a58c20ccc141039602ac28b830d067614dc7b1893307d618943428699031a1ca4448819908720a1c213841706ba12f42ed8384884f110c4ce441789de) (ReplayFast.packedGroup 6 0x2c6442f826d162605c4583403f81ea147418684f50a7a207c90180710c9a1cd442f826d09ca10242df85cd007e0ab2038c51d09ea14f441587d310421df440f920304ba03d418682bd06aa0c74178944d23ea47dcb7792eb01260154074803500e203ac16983758cb234521aacd251a3e0b261958658857b147427a853d10561f4c410877d103e480c12e80f50916009cb98831d05e251348fa91f72dde4bac049805501d200d403880ea82a7065c58884ef06564264327863a81d704343ba874b02a603ac4bf4197838a01240cb819b0592012407a8ad705de0af457386df0aaa08fc358898a857b03d456b885f04da22cc56a831905790b2602481970336071402482430591009e18686f727d21a64127957f269a4fe419a836d004d0b2607a82c9288e5182164c0f5061a056c60283a50a95065e0cb8243038a03d45ad82650592217c1368b5d107a2d12169c24f066a4fa49c78807052d0b3e326873512e65d32164cb6306564264a3586b1271e2d1215ac3511a390ab64918d1e8547093ca4c80af271e1f84167966a8443147410042179a4a18cc68d41cf84862d620e2c00f038a073c10b81ff0a3a5184b31853d103e47fc410832f21c65cf43f582210d1a4f8c5c54217acc6073c28e853d1042481c00782a30a8655f4a3582170de10a8e0e281ff8e7a1ce20e7c1c5009207b40e78ae515be0bf41a8842110fd073e02481ed038a073ca30851b084231120f6cbbd159e2f0c17f897106a10716b3181c50a3a14f4410920703da090c0ff822683db598c28e853d1042481c0f696ab03762c5c1a88b1083db07b411341c580920a8c28c83a517762b74a31878510e20712151d6630a7a20843be920705460ab4a308ae50a762b5a156cacf272a2f0a151cc3715be4dcc5de4299861a0124a6692aa85130a245e2428b83ee0f9cb9d952110de23f456e428389e613d458b427d904209c646a8bba84df0474a2e83231695067e28e84f30a7a2084903973b033d094695f8b82845b14f4a30882115aa1df4a359585130d089e5b094611a4508863468b4a842f34349ca8b0683ff07b4a30973b0d1a2d6a0f6cd1d272a2c220f5c1ed03d605141d241ed828a303a0f5c049028a074e60488031769073ea3084750a2a231a06cc24501b106fe122824315d1067e68288a71a3506666268af128ba325a0c0ca0d1ede30a20bdce191c4213bc3048f1882e30c8c08387b709825a9a09dce170c66388208ec44301722332076c201257e41d415c8e19274a387a03dcca10c66325a01fc22d121e19ba009c11d106d003e07680490a6e05ec0df8013248a05143a0800f095e12e40cc972f01aa1b642e38485007e0b7448d90df0d0a595c479807b02761fec2a0413b8ff620943f681712e0204ea0b8d6a10c7e073486883b7210d04ee141881f240620843f58171011a4e145db407b82b2020440e853d2eb61fac410403f8a6e01240bd92450e820cbc01f807b2216196cac585e680f714dc024817b248a05141978793212a073ca71813b045d00fe0ac853d103e480c8ff81811fd258145cf400f8a6e01240bd8013248a1d0419781bf01da00fc259800f2216196c2f3807b2d12246a007c537009205ec1978145248a1d040cf909503a60b7448d90df2d12003c9b641d3809201ec0e7c64b0cbe089c9b680a300c9067eb3180492e6e020440e853d103e20849018181033e0b7448d90030d0a1faa0cfc04900f618d424c4181975a324483a8cc480f7538c11785612d12595c406403f802614dc024817b248a1d040a29663037e03b4b9784bd0a6a14f4410803f00f6196c2ed857f21be003cb2b936d045901ee0bd92450e820cbc3ce909528323c04226865f00f60b740f581ed123655fc1ee95a480f70ba4a71822f133e067c926403fa40e598c04086830d1a4e543f540138a6e01240a58181043216e4128825305ba0b5451a8511109e05ec0df80ed002612cc005807b07c64ffc30f81691f3e0634946822b0b8600fc3ab9719190e51ac657407b9eaa192c32385a080271444236801307c655c4adc40138a6e14d47aa801328f223bc03d41818a6e01240a5817b037e03b40c090fb0e5a12bc25c819905aa094c0e7910b0bce0634ac541cf8db214dc3a281d304e200fc0e7826f0dc5074e2e38756830314dc024817b037e03b40ff910b0302003c0e984b30bce15b4b44864b0b86545c48d82d50455074e29b874501aa1b6425e81d3078617420c0d0df03025a1a0ffc537009205ec0a580ed037e07fc25982210e8a213c10b8271212a00fc0e7827d0516192c9b6800f28361b8a145c66f0cd2114cad7940a84fb59ac129958c84e35cdc6438cad192606f465742219f9655ba10bc02f0eae236c250849f08a6143cad7884d025907fe29b874501aa1b640e99095039e45840e683be83a70354b9781590a7a2084903965f04863154625883d173106fe19a824f271e4fe40ff819d27d24d34abf86770002009e013829882f70c2c94d40ed81da05ea0ccc4872add03b619e8049061a0a241368735134a155c45992452856102427284cf0d62531c2e685bf0e2606fc34297190a7a03b410c82770b7105ee024853702f610840a5417b8c9a0cf4185817b033216e4abf90fb025a496c498419985ba15fc7aa96f92d1105ee326833d27d209e448d87e129c604eeb2b938a8223))) (q (q (ReplayFast.packedGroup 6 0x9c076825d005a000c07d848b011208f402840ed906a009e12e800301f6145c00b810101da009cb3f8048804f0974001801701f6145c013810101da051456f8acf10062b92080c10101da097400180172d21040612e800301f6005c07680270112051456f85a9103e47fc933854915cd03b612e8003011208dc07640ff816e3f5a076c09709de09740018089064e0e8204bc25d000659d4044404983a6303a013c11f04ba000c07d85170092009ca30825d0006005c0f6404989ea047c12e800301f6005c044804904da009c7a688210efa23644c34049861a13d408f825d000603ec00b80271e9a207c41091ff0efa1fd447b898702b6518c5de8bb9057e2eea013c25d0006022427a9674801f145ca3040038006090c0134003804e0d0408080ab0a2e03fc04b800f000601245e18acf09e60bcc0769671071e2eca07fc0270682012495640278006009c024800f020205cc099809701aa145c0c08ad7181e5be407684f305fa2fc429e946b1042490c903833d0c9a1c1407f8f548303145c0018049028a0c040ff81f715ca2b9c35a822d07fe0a520b9c1010302035428b94610202060406a84f5023e003c001804917862ed417f974506020cbc410877d240e400c09b87050e0e093c1298bb90d0a17ec5d9827928d605cc4c38277285225120c0c11f053105ee0168bb517660f94a358bc482672b3c0a28bb481ff1a1448d40e996a205c45c740559d0205c470f40519a0a05c468f4003812e009c007800301da040417080512e8a13cc2a081710972112c715405180aa0c74001810105c2009c00780ed0616025c28e881f1042480c9039385026a02bc39180e90fc21b64242805105aa485c34288a10486344a02ac00302020b8400780ed028a025c02a80ff098213cc3db8e1e81ff5d141704055800604041708027001e03b4b7c8145012e012440f920323fe4e1470f9749033e3884342833d0c9a246c7aa4003809214dc07f80490a6e052c04b810101aa003c0ff800309e613d45cb957d2ab62d42001c09702020354ba28003001e025c28e881f1042480c3be9207020203549c2957d2d46003c04b802703fe0154099800f012e009c18081ff00aa2634b9d868527d2518c5a9413389e62632080c4af004d0156197830123fe480cb0287c9032603a2001c0970506147429e800f012e207c90191ff00060354abe9385055a07fcba48d14800720843be881f23fe025c141800f04ba009cabe817b000626840ff80ea800711bc1cc88210efa207c8ff92030a3a0c8c8f28133026a25fc58c80550202000a0bdcd231a2607fcb7140ed861603b4000934c81d7348c58481371a3103a6483869b1235025e01382992df21a8400795c11ffa246c16a825307d65ba41a7403f97fe31147f48c3c804f0124013809701d200fc185800f040a03ac5d98bff17f20bbc1a89759132a3002075c049007e009c0748097001e0c2c102831904862f0c5de96712d01025e0748341004e00fc02485370a220864007809701d605ec30940eb807e1bdc00780ed012e0b8428b8049004e086428880e906820c2c29b853d103e20ac8ff87d302f603ac0c082850cb230020c0cfe9038a2f12076c30b049e17d400993f92b2600a204bc03f001e03a401380492afa065c42f809701da090c5d94097ad720864185956b0d3e025c333881881db03b40e287d10ff206020e2c2ef2ed1065e01f800f2afa03a4013804909de184c5de8bf9041e0bbc2aa8c3881db51ac14440e981d2009c01f804903d503a6013803f0616012429b8511043205140078c0909de03a4abe8bf128d630440bd80ea81d313bcabe8bf128d6217c60840719c420c8c08396a6804f00fc01382e100e20c2c007814501da090c074417b8616056c312956b1ec61a7c34c865f07f614d439496c1077a11b4954872281d35bacb6a815b02e203a2076c071048600fc0078145004e0b8428e830b009214f440f88212406481c9c280e9032e056c075c219059e55c498440e9aafa05ea013c0710486003c013957d007e0b4c0a2851d0a7a207c4109203240e03b2013c03f028a009c42f80e909de39f419592bf1cd903a642f81450276217c19181450a3a14f440f91ff257e01e62468e7480e300fc03c82e100e2054c28e800f0a7a207c4109203240e4e14075831d01d20a8c15e40eb80f2003c01f82e1038a0e0a03cc07102a600fc185800f00f203a42978247289a59ac05782dd0fc103a60a9851d01d614f4abe88210de2481c17985eb057901e601f814500e2347469180e90d1a56040cf4071807e0c2c007807105c201e418e83b7063a5134b5380af020e0b3caea837480f301e41c1407190be01c418e8385076f13bc1d0d2bf1a7d0e1642f8027070a0e664c48d14870b217c038851d0a7a207c8ff91e52ed6351a1c1c1451a4a556cabe8d0485a70514b6a42bd9a26215c6864205849e59ac10241c58a3a00fc03c81530a7a2084903881f2406065e007957d032d01e60a282e102e234141c18078832f147401f814501d9054e27984ef1a9503ae6a68d59111a0d42074cd252daa0cacb98864f213101c601f800f028a3474abe84ef2e6100fe02481c5032e00fc5678071178a03d442f826d176a024e4598bb32ce221a2038c197007e01240e280f5176a0c7c0cd946b0cb22ecc0138bbe807f065c0e2803f02a6) (ReplayFast.packedGroup 6 0x3ac0c983db012e089a0c9cb790352064cab388d081d7000c0db886703323754075840516650666bb48198837f2de400181b70bf6198438385a5050d044600682d9000a14cc37c800f0232142425a8735086e02b4782861f0b8a18bc47340058282003c09e84af094a003c00181bf000a112c22184b9106622a474b40058222000c0df8315001a0cfc29986f9001e046416c84b90a8258bcaf0882b264e1f4c00281ff03da1b3c364814f0fb2000c9db87df2c52077462340058a0e0cfc37c81191e0a528432f86490cae196c11283c507b2107c17482570ade440c00285848223000c0df8315001a003c19f86f902320b640e8864d02220de416d81cf27a904460068003001e129428b81bf03a212e4299833f0c9a0c540db86f9023207140f585070df2000c3de94c7264a122427088e72a924e642e685fb03b642540ac8110838b0034001800f037e074416c80c30a8220ac3e988210efa12e4299833f08a2231432683150df204640f58667015e000ca639325038a020ca6b847903ba0f520ffc33f0df2046416c962f2bc207b4993876683db1ef4b28957483d716b40e7c2dd0b6d0716332862b276d06fe006800f0c4a10da006c141001e0034084c4af0155003609e800c81df1df44109744818f240429f400d801e000c063800d0896110c67c81410972345c3f28d30801b050400640358a2e0c146ac400d821213d428b853f10561f4c410877d103e202c92e91ff018e003c0978003037e5d0c49680ef006a02140e28fe90d6a1f944ad85170972346c68b849b070e599c26582a1016a00320e2c48b1a4a15d4122823d2e8e345462e8cef062e54cc0c7942f12f219fc36a864b045506fe681843319e5067e06e83b48213031c58c8003160a1f940f540c78282145c06394610886073a063c00f0006067c0df851728b604bc0e2827f0486228c35a85410972207c4118b5523fe49744058759102e239431a8b59070e126c31b8639092a132c22f8571015e02d4a1f810915e21de434480c6838b1f942c08180837f145ca2d824316c5067e28b945b033d00360068108833f090c59941938a2e0c145a8400f827a003a0c5c449129101b66ef877727fa33ca007c193001e062c0c9800f00da51740a08e6c80db064c0e2800f801e064c036823d19cd01b6036945d046a368a036c235164d003e0c9800f00da062e0a08d1c80db064c007814103fe2d6a007c19300da000c007818b09ea090c67d8d3f11aa20ac3e981a9048a34340f68c548317064c0c5400f832601b400184a5033e003c67d88a91e1a352a0cfcb3b11523c345c441938326067c1f481be833f064c0cf83e9002d067e0c9806d07d20bc40018f0d048633e44578d0083270504b7281410006064c599806d09de2d640cf88d483db1b44a17419382825b94036819304862c3c78685190886233c58b41eb82822c220e9c5b5162d067e410920722a23c345b040ed8d2603b20c9c003032501b6036819f0282074c0f581ed040907ae0f58e7c83a705040cf806d03a6081427a8003048633ec69f844311aa5d9441586b1048a1f4c62a81a9285e3432102cd1d03ff517473641ed8486339c2c98d3e83d7353411a8db283a73534a2e8ec4833f01b40cf81c582822d6a0cfc06d0317090c588406d80da067c0c5851b0b6606fe001814119e651746eb418b8006062c3be882109de05043cb419f80da067c00b95ab0efa1f34b0080172b561df441084ef11aa182a0cfc06d09de067c0df857709de000c1218cf908865d943588245285e31220dfc4ef0006062c3be882111aa090c6a3419f89de067c2bb82f10006090c2aa8cf0833f13bc001818b0efa1f34410819f035226120cfc0031156340a0ccc24319e1062ead58fab1a0501b60c5806d0282266458f418b80da0d04b72406d89de000c0a0806d0156067c0e281bf16b223544108823240e1d648a88b6103321ac436986cb0d2605a437586e90566174c57888fb28ca062a0cccb09285e09040cc41bf838a13bc1218b19161e110cbb281bf0d6250ba0e2c00309de05040cf812f038a2d149218b59064a110c1be41c589de090c5838b0f11ae06a20cbc443170901b60a0812f032e490c0368b58832f000c0a0819f0486065a0cfc1931665065e3f28b188327090c582418196c63fa45a2417b9fd247e40d4417388762c8a099c443170504062218b3881db0a9cb184097854e216a049ce5f04b6384a044cc1117e2209c603402d95be51746154027a8c22b92001c25d0006005c04b8093005a09740018017004e025c0fb80fb01125d14410877d046a03b4607937315ad03b612e800301f6022400b8027012e07dcba2881f23fe499c410877d0842261a016c25d0006005c013809703ee00b4b3f8bb4805b025c12e8003002e03ecba28089103e47fc93384211789009e04b825d0006005c049802d09e213d4013809704ba000c00b83eb15b500b612e80970006005c0168093828a5a42016c093004e09740168097000603ec28b8017011214f440f91ff11ee03b411a89a51821024e12e8027005a025c00180fb0916005c567809302f503b612e8003002e025c013802d01f6145c29e881f23fe23dc410877d07ca261a04bc10101da09740018089012e13cc11b823d1a45040612e814501da000c044809709ea13cc193825081db09740018089046e)) (q (ReplayFast.packedGroup 6 0x40dc2fd946924e213946c1407180e23634a8a81ee82f306cc29e88230eb202ac5ef8c0901da2fc40bc893b2d1d05e660480ed17e21a4c0bc8c1117961ad4a8a86eb05662e8210ec53709790416092800900fe00146028003041e0874b7596751b02217c082421d8a3a398c209881f23fe5bacb3a8d8106261444055894b2e92385449d8e6a841f5a546028dd51cd214741a94201a38240cc8b741ff8d260a9c23241e18d2659020d9c5170a3a302a038c0711d0505f628e87630ab9041673586331cc101fe0d981050a3a13c40be807f0b5d05f62788105048605f20d9c105063a090c004800319ee5d1c3e59203295e34ca0bec0032ed633e2082c243001200140018bb9176205f45e1941710de1fe4082417d848600140048bb9089213c4092851100062ec415882ed029a15041078bc4829b146c0a641318a2e2112064c23d1b3d01de95f8eaa804b110c60f4009800a000c0648009176a33cc28e80251a460be403b80ab095e0ad203bc009019200946918003115233ca012c02503c20492004c02501920494002800903c201dc25781b280ef04940128009019207fc05585a903c25b5446a8e6c801300940648125000a000c40f88212406481c0f0800900ee12bc28e952500065b5444f82012e7641d46c584e91c3d01de5ef8c0f22a212bc60440098156207c901821d000603240128821240e04940f085172a4a202c92e871900ee002425c8131115239cc72e80b9070e15c426596670d6209046c5942f193d04c600189bf1bae377c9978dd3017213cc3838705070e1d342b886030bfe1a1c26596670d721f3c425864080130324012812503c202ac001881f240620849038517043a54942878077022a14dcb6a889f04025cec04b80b9088652bc6ef8a3b1b1639ec098847b058a105c4b4810301f20f341e987470fae12f41ef839d089a54541cb817d001101de9c28e1f115201da10ec125004a0784064800500062f7c4548c0e80ef375c83a8dc0804b03240128d25000a2ed410e8d1a804b00140648003004a01dc0ff8003000a03240128077036706ccb6a88d5044106ce60788d3180d01dea2383df103e208490191ff00ee06cca928f3705ce4054a0780b10b62081411284af23fe480ca889015022a1bd405584910f5213cc7394225a40e15646eb42058bda190c3d38850836720849038bdf282e303a03bc821240e3784a0b8e88804b0014064944700ee06cc0128413043a39b40ffc4b90a0a1502012c4131cfa12e40128e5e836701dc00280c9288e207c90191ff2a4a06cc79b82e7281e02bc31a848d1b0650fc1208c968367001409280c900ee511c40f92032a4a36340ff84af019239d40648e7d09de000c092800500ee511c40f92032a4a36340ff8de105ea20843d983131ec61a1408e9075058238840d98967194107fe4a080ab02e238841209465194107be1208ca080ef00140649447182201dc2098c09097200946014077824a001406483131ec603ac055881f23fe47945f88003046e2f2c19a9679031e06cc1b6807712f21fa4026818d0c3106ce19a818f00ee108c0ed40eb903e47fc8f28bf110461d640018bdf0d0a1ad493386eb0dd22f2c15985d329062e82064c125048606cc07581ff03de12e410281e1019107be18e8003103e20ac90187d303dd07fe07581250486143c00281ff041f000c5d888211056481c3e99417047a06a410740c9804a0322075c243036603ac25c8205044a1f940844225804a34c2102c003004a33d20ffcbbb088615020d9c243024a00141028225036607fc112c50f0006207c41592030fa6089418e81ef858e07ba112c82b0fa62084903800317622ef40d49151047a083e5d98bc3175e0c4c49d4205848603ac00281ff036714740d987cb24060b1c2098d3e836714744788003036507fe5de84ef04e103ae1218005103e20ac3e980eb24060c741638243000607beba38cf881d720ac3e980ea83db16d42d4414d863e05320f5c2cb2bc9073e6ed81711b8107166f0946b1b81070e1f48e7a837f5b846f041b786560c9c6c641b3882633ea0ccc7d517fd03ae00180eb1761064e1618b40830b2d448a88b4a818f147422480c6824b0014955411180062ec4a2e8be4820b1cc45dd40ebac022f12064c8b11a5d02f607882b109c5020604080f0812f02f4082944a81031f94594407f863a20ea007c6b1030e1c0a006cad72b563022002c141027a0464007800d0df214cc00282d909720204af0807f0e42025a03fc48308fe0dfc275856300fd025e002800f0972003419f853708a60444040801716f212bc25285170a7220843be82d9012e1ac4001831501d6046437c962f03da1b2400380c881d72de409284e7050d0326af085a5088a198432d8c470bc6099c0c281ef0462032204bcb790a2e14e4410877d0a6e114c29986f902323c14a50865b23e218bc04b92a70b49025e5bc8517060a0a1a040c13d001e12e40028721000a04445bc8003062a003416c80c1001e12e429988c50a6e074425784a50a2e114c37c81190a72208490380972066120c23f84eb07ba1ef42fb9465052606cc04088a90efe31da04bc00502222de4006800f095e129428b85391042481c3be80a905b214dc0e88007097223143268453000606fc335809712de51940e182da812f2de428b853910561f4c41092070efa) (ReplayFast.packedGroup 6 0x1d8c3ea808901e2260c59c818f20ea2cc2034c05509e6009c28e80f91042481c3ea800300120514038405580120514002806916da5d3c5b284f100a901a60138009028a01a4036844b0a82207c90191ff0b1e2cb403c8b971092260c0c780e880f34794a118b5080db00240168537060e1d04ba785090e26504c34b81690bba076c0c4889c80d300240a2806900120514001806d00e30904576406d889600b42848009060e1d043898685028a009c2a080f5103e208c90187590b1e0124575406984822bfa020c63503ad009e01684b9001205140028069004e5d3c1f3868f0515009e0028009028a009c082873d0a6e02a4b52844b0ee1009e0048145000a0414001800500120514036802700f207dc038844b008101e6004802d028a001418387412e9e14241a580a92d4a112c38994132212121c3318078804f000c0028009028a01b408481f701e6146c01380718faa01c44374109801205140028003060e1d04ba7914501525a9422590ef02c22b34b9b945a80832b940208c44820b2b64a2e8c1480d300240a2800500d101c60048145000a07dc3af87f900e203e6225853e80db2b4c5f7806d17c103ce5f78c45175a1a3c3ea85d7056644ca038c4bf0a36261a036c44b0083146ca2d402d805a010403681531a96000c67d81a71a7d01b6016800500822ef428e800319f60024ba78d3509e2112429f88210efa05143ee8b10808300b4004804100e2051428e800300da104c1f481d280e300240a28009008213bc01680f301ea01c2079c00901ea03aeb3a80f081431124a2b40718a3a13bc29e88210efa56acb3a8b0280db1474680818316090106016804080930accb424041801205140028003176213bc56795ab0efa09f2016c009028a01040048005000600b4024806d28ba3b0cab98df480db598c59d8b89034e2df2024c51d2e9e5b3c024818b28b61d8c5be8b27127a09ba024d74f0a3a01240c5945a80935d3cb678741060e2e2c5b9832b08923c2435b93591695010602084b30012051404580d5000601040048005009207b428b806c8093035428b94610d5213bc5a08027009216a4b3a8693103e2084596877d2a2a01c457f873d056646a2045c009028a0024ba780a90e82001407a80cb069101a6001811115a5010600481450081017e358943c80a7220c14e4041800a000c020805f281a014c28e946106a22db202fc003008213bc00485370896017c034851d06b614e440f88210efa01b44678b2d00e2212425e407180e2571c484406d8006200c4334069800a000c5728ad311c22b72020c4ef00120014020974f00aa518402f851d12190156ba7830715b25334050404180120c1c27780050a6e1d04ba780a90116112c02f80f306b601042299109097a02444248b228083112c277851d0a722084402881f2406209408a805f0012000c07582f5043a122c03686f506563cdca888155016202cc02a825b021a1dd43a5816301f20d84034804080db2dec349809100d903ceb52896b15b503ae5a1946b26b22cc2045d74f0e8216741bd404181160102050cb212df61d8a049d2430af62b92044cb41166a22545698b43089605f203fd24311d62b8203dcad3125e2cda03cc1db22ca1d5a038cb971712159c5a84051ac0a4d7a024cb8f171207fc5a8400980e212bc038804900fe000c6798005176a14740048d19089213c429f8821240e505c6918355085a0142038c07f000a01245da851d00123464278800319e634740388449125e233c66f8d2310be085a038c07f009234740028bb50a3a04540048d1909e2000c67981251a3e115c0ff8d0500e2348c2888313125e0d5449d8cde80e31a4c27886f3282e0f844674049809212bc03884f100f224bc224854110421fd440f91ff01220e2c024846f00fe049400180ab02e25d240448e7308921504412876d10421fd440f925d012213c405c809707ea205403d80e50c0a0904019408981220224216873527fe17ec4924089838e38846c681ef031e075203dc0b911c501e60248109000a01fc024807100062f7c04884490716303c2a088230eb2049403c842d0e6a2fc481b82a70d76546203cc00500fe01c40018125012211241c58c0f038e150440f91ff18225ccc0759267206e21b45e5866103b259e2038c125009201fc004800500063014107807101561764735832b257e3982038c1711c2a10b4735866d0685012603f80092dd6000c082804900e2227c04884490716150473d88212af60d7c2598e5c80e304140018005024a01fc00496eb0092071c24583a500e2024429e88210fea207c8ff9203011224bc110824100f202846c6407980f2545403d4079827641d403c4089acf21794b4881d910be0222038c53d10421fd440f9203012201c4604892f048208846c28c991cfa51ac4498e1880e3112404888050fea01c4497822101e61a4c02a957b06ca0d7c50c80931cbe09fca888f37016202cc13a40f3925e07146f080f1037e090419593d7015e31cc31a943e80e32f7c601869300db0d7cabd40558d26116c07992988093041403f80092dd6001400180ab036614f44108805240e4ff4038804900da39ec497805503c2362c72e95150482327a038c07f00125bac00281b30a7a20843fa881f23fe02ac082812500061444189821d02f25d24048892f00e20886189873527fe))))) (q (q (q (ReplayFast.packedGroup 6 0x7949f693d9015e05dc0c1871103162fb456982f301125d141a88be3104220ac5f3850710c61f4c7aa9657249a5da4442894317b9062e28b9455240606ec0c9418382ee0564002864d27da02bc03d834d0a2e00240ab830f00ee48a4a0f85fb2cde14f4a26882102d22fb20bbc159000a19349f680af03ca4f6403d834d0a2e006c00481d7042e2f7c6ef81cf2e8a250ca4c88210572481c1a887070e0a37642fd868512de05cc599808910c648cc6ea820310a905ce18784ad2451056600480f1000a01ec11e80050012075c10b8bdf064e04746eb407b869a145c00488290e6a12d400a862703720c442c8802106b203cc26784ed01e214f403d881f1042480c3be815903065bba0acc00903ae163c5ef40138612004c127934d27f205da0a8c2172cea303a09bc517119d0096224802482671df40a840c9897235fa004c0090192142409940d1968a1f7470a40c983fe0664064815901a2002478680050e6a0bb400a859109da062c09b83e902e506660ff80c902b2034400485411042208c415877d0eb21f4cba3831b0e6a3c3478286b104864f145938ce72ace16440db40c9801203240eb80050622056c33640c983fe0564068800903ae145c2a0881f104249743be800506221cd40ad8f0d015a032431a8b57163e22b45ac4159827a0346002800910520342099c01500090496a74800481a3075c95540c987d21f74731409b8036001204bc2f723fa049a004c1d7000a006c05588a9001101de0f2833d0c9a3d52004c00500ee002404b813d013613d409985411056091432687d302b2584c0d48b50813701dc04b81d700360744358813d01560024158853305da5d14098882110460c643be87590dda174c04d824503ce07bcafe85f50f41026e03b809700120ac40eb801b01565d140e886b110461d643758685278a0bb40988319048a04f40f2801b0ec218a43f082cd006e39144a181e0806f4f5416d809f006d025e03b813d0012026c0eb801b0156002403b82ed2e8a04c409b882106322cb43be8d7b024e0fa43ee8245010636c46cf8c6f01a612e4314888f041636546d4816f0ffa0854a5640778012075c00d80ab012e032427880d102ae5a6418e807681a30bb40fb8125015e2592064c1d7003602ac17697450262208418e8319240e066412289431755025e04b84f1013653a4064409b89ea226a04bc2ed026204dc18e8bd88013075c00d80ab042e5d1440f880b043a362c004813d03a239cc5b086b10886070c25c8e5d070e599c26580d105b100260eb801b0156085cba28821103e4974607809729d239a473981150a2e02e408e8009079e10bc162848f0f51025e0eb801b181e087405582172e8a20843be809b16c2049c0e1808509723974739974510421df4ba181d7103e202c92e8a3b0a2e1c6405c8097070e1d342b8875109960f4442984950d72190210ec1d7042e006c0559675181e04f40eb9675181e5d1440f880b24ba145c5b081c30972397473980bb1345085eb4a94e90701029e27980a6841f079418192472e82088a0ffc34d000907be5a887dd1c69079e57f87dd1971078657f83e91995075e3f88004825713c4938812b11a9074e04188ec838b2c7c4448d84837f2d8c4448e7c836f25346cc41b38bc211341b941a7889223020c4d4150051060e04186dc82fb1ad435d8e2082f3115c26e4169a40e13220b1c7e515ad02060408b1e82c303c46d995ff1b7d054e410882b02761df43e995ab0352391209dc2f7104257e44154137863604c2092c51d063a0aea079c3110c4e1cd401080f2814f145c18240518a3613d4028406d97de029c28b806c814f31140538bee82371664ba3411189e22de42e496ce821b1a1434987170a122d6a084c7190c11041617b826881f70b744ab40f98eca5042079c73509c903ae18e81b681d3147426940c78ad61e7a045c11b07dd01d608c88ba80e303c46b3402783e6009a036c25d01f501a604c81e6806b1bdc30d402d8622587a004c517098500160138009000a05140168069011601b403880350a3a01d4044c44928ae04da03ac027001200140a2802d00da00d428e8069011601c40018b0508920c1201ac003176200d4567407180062c5c5e180c71a0101b60138009028a022c0168069000634ec67b87d510de1fe446a8d3280d313d42788b0c806b2eec17b89470e6100b6034803501aa12bc0164035805a12e40348035004e000c67a88a91a5d00d6016803500d212bc06a403580e23d3441092070efa207c405925d240613d401683df001205140028027000601a403a9385006a022417f91ed0e0e1c1404185fb0d0a4edc1bb873d0faa000c075806d19e1022628b8d452a7a02e41c3873d132e15c420480798996111a03acbb111522f0a02ed37b00b900d67a68821240e207c8ff851d09ea01e437982ff0e0e1c142c38075006a10fc6a34079ae92356201ac003006a340a038c027001205140018b0500d22c5ca0b886f0ff2234c5874069ae9e0022013c02d0972009a02acb7b124e2cba013c00300aa01a4a2e94630f0a21c4013807124463792013c055004e1474004945b2e9e1c82038d45d1d2d01b6a14823280d3009c28e88b900ab00240a2800300aa01a459a941710de1fe44698b6680d3015427986ff004e14740048145000a000c03480f9103e208490192070896) (q (ReplayFast.packedGroup 6 0x7fa042d76b00121e8cb3e8245015e1b9c662408180925dac0ff8171002e045c002830f0e1a025444085110b56168c03e80091c8101ee18e807a80fb079419a8809031a01560f28335101248ec0ce8175035a0822024c049022a07fc004811d088602e446a82c52d7e207c02a83cf028a39aa02ad25d0a2e1ebc24782a0809300240a28e748067189c2d581e52c26530200bc1ff006605040598033002e1f9400280b3010201540198049002e2c7c6c184f511aa207c410882324ba202c3be8759125a5d0c064808500fa22a46c5407d9b060e1c58f84f5025601f44c7851722ba1a1435a86e10dd2125431c86370baa132c22e855f0ae202d43a840b380aa00cc02480170012363400280eb009200245978033002e13d46d588d510421df43ee8da1125a020c31487b305da145c8ae80bd0d0a0ac41608578810301540198049002e264407b8005010204cc0598123023e0c7c6d18db102762352099c0f7009200cc00b915d0d0a1f940e2408181ee0124019801701022c9c4828d98810300cc00b848b0092047c040412b963e24146c0412380fa362c09b8d8481ef01240198017001236cc08f8b2e809303dc02a8049047a00141a685930652266c5ac411b800a1f941a640f19cc624145ad40498066005c0698048809b002437f809b01aa145c2798eb501122e2a024c05501e208f40198123028200141a685170066005c0048b631d1213d4188863122ba1a1408d881f1042208c73a882f24ba202c3be8759125a020c1b88e5f0ffa0e1c02485710c6a328426587a5092a013410686b1042205f2091c033002e03dc002834d00123a244ac81be81e308f4078411f826656aa078c05501e103de0a0803281e300141a685170066005c0a0800916c65b4c73584f5014224b2036c51700122d8c73e96d301ee048a02ac13d00670154019806d17b203c4069c00511520d32036c005006601540048bdb01e20d343f28bcb08fa154cba78ad1120a06da02ac005069a034c27988d901a60154019800915ce00cc0048005069a1bfc454806c81cb145c1a840d3800a0d3402a803301a6039446c84f503ee154cb7a816315a50396194819b0cb1034e1a68055006600245738c4501ca30a4ba780d281cb13d428b8009089208f429f8c11103e20842a9877d0fea30e415f8c3280ab03941948033000a0d3402a8005023e04940a2812b047a303a095c34d06525bd409581fd17c504ae46c84f10fca301208fc00529d20014194834d0c261962072c11f0066002411e924280ab13cc32c403380aa00cc002834d01ca03c4095815109e625b20a8c32b13362cb2095c0f1001203ae4548dbe81cb00141a680550066163c3c7887d2e92163c901881f064e0394279974481cb00245cb84f5023a3b4202ac0e503fe00140a294e90b1e1e3c43e9749124e002411e8e6a806700cc02a812b03fe03ac098c553000903ae00480eb091604c44cd80808263002459781bb1b1904ae002805500660d342a980ff0b1e480c40f823d023700247a68b6280ab0154072c0f1001200140928145069a03ac07287e5001203ac0728d8108920d0a072c0f1001236846c684f100f70bb4098405580aa163c3c7887d000a499c1a640558b1e480c3e58927006600240028125028a5bd46f988f11cd500ce019805500f6046c002832b01ca0d3208dc00902c22cba03dc03309aa0156019811b00f622f43198027000a05141a6805504e6360a08dc58f2406207c0048005028a0d342d4823d06d501ee004807b01e236fc6d9810383da07fa03dc58f2406207c0048005028a0d342d4823d1cf90156078832b0dea147408a80b108ae07b49a894992d4e42649eb8d8b0bda040c36086bd00f500ce29b80332e9e01540a540e59322196206bc00909ea13bc5c54055824a00ce01996cf000a0d3406b82c901e2002402a860f1b65035eb6796748067026c1708009000a11f4075803301fe5a6c32c40338a3a00242cf853d10561f4cb3a803281a708f460840b186561bd428e811509de115c319909929324f5c9a886c101620812059c0f1165a07b4593407b816202cc474882109e218cc19586f5022a0bb40a6815501a6035c99b884b0e961f3c0f1836702ca1d6c12f874e806703c4004811b028a3632004c00900f6000c184801b00661d8400b403380f6000c0eb83090df214dc019833d0c9a210c97c81e5247618a430b8f5503460a7c2e68247099e4b1a019c00901e208f403d800303ae14dc7ad815109e60024078807b0006075c1a685172e8a207c410882524ba1fd43b69675180a1124044975315ae3024b7c808303e2301c217823b01ca238c0958815071218040194151801203c403d800303ae14dc41c815080f70564004807b002e19347868005027a006c9f687610e220b341758177030618a4002834d0a2e005c09e87112e8a0d44410882b240e1f4c45097690d0a00dc6e482452c2631ea0c1c005069a145c09e974510561f4cbb481831b8a02245984183800a0d3428b8017027a584c1228c7701122bb20bbc0050036002403d80170ec20bac786813d0e2205646fd88d510561f4c12297691902250c6e741598012075c03d80171e1a377c279864d000a04f41a6801b27da1d8459985171bae0b34175808906a2110c6ea8dd92eb618a4342803680f70024002834d0a2e01ec0ac833d0c9a) (ReplayFast.packedGroup 6 0x140f2802500a201b4197804d09e614f440f91ff2c0a3fa40a08ad4809b0504026406d80a207fc01288a916c205ec5a8405183fe145c012800916a62e5c279853d103e20ac90187d3270a06a49214049802e0d3418184ff1e9900360068017066a010400281ff03ca0c0c0a0804909ea0bdc7a688210efa48cc4968083248e01b402889050c52309a036c017248e00940048629112d01260a081ff009222a4026c02515ca0cac128400d809a07fc3f281ff115201b4026800d008207fc7a688250fda207c8ff8005002e205c25c86351cba584c2258e730cea327a036c04d008207fc3f2802511522d82026c00d0082001400d80170a6e00243a281ff11523a2415884b91d46171c768838723250126004802501a62e5a020c00d026201240208017000a07fc0268005062207fc01286270fca04342ad8b4480670c4428480328083005c00281ff0082013627a804c808300140068553000a0c440068509002e0104019d15d0fd21a5c0c68032808307fc02487e5000a07fc0128b5711d2207c8ff80408093012400b800509ea07fc026cf4d10421df449680830e1901260068025001207fc026881f1056012490191ff0fa62d4c0d4938503020504573404d804a00240cb8540809301240028025002e00241228b0112aa584c4ba818c8093001401280090aa62d8a006c025002e00240069663009a012428d853d103e208441591ff0efa1f4c03682f703fe24b4ad58fe90106029400281a1242217ec1dc92471c3101b6012800d2cc6012428d853d1042481c40f91ff009a47940c2404d804a0034b3180490a3614f4410877d009a56ac17b8017000a01fc036831f029a4f5c09d82af0c6a584c665407f802e00140f280252cc6146c29e8821066a0c0c0289233028230da036c025001a598c024851b0a7a20843be804d2b56481c9118e7a809b012400680252cc6005c00281ff009a0bb418f814d27ae0abc31a96130109013601296630a3614f440f8017009a2d6cae3814115bd01360128017001215ec5b095c70282024a024c00d001201240ff811f11523b5a024c02500122e2c0818b96801b0134040800d03fe1f9400b806d09ea047c7a6881f104247fc3be8fe9125a38640418049000901b603f806d103d01fe01285a92e9e2d6a036c017000a07942458025001247fc0c0832f2c0a050403f400d83fe02043f2848b0102146c0268025002e0014036831103ca18c4132853d10421df404b80810a36009400b804d091601b4132853d10421df400283df04262d6c19080b10019022e01292aa810307fc01280d70a2e14f4410877d0102013400b8005062207943188097000a009406b85170a7a20ac3e9801700120c844788ae6810302040ff802501ae002428b80a70a7a207c410882324061df43ac938507ee002407681411871020602681ff004a035c00b80090916145c29e88210efa0fdc036c307001200140f2915d0c6251a4a6088b726f20d5c355404d804a005c04d96cf00da035428b853d103e20848ff877d240e01347f4800501020bb418f814d27ae0abc31a808b2c26054c0c2408b810a047c09d8cca810b009457c81ed15fd020600b806d004a5b3c04d80d50a2e14f4410877d009a00140f2881f23fe3fa49038009010a0cbc0408303030a5814919803f828200fa042c09b01aa013401280f1023e07b45b04081813603543be804d240e009400b80050606571c0a088592466241408f8eb2809b0094004890903da0132036c06d03fe1f9403680252d9e146c29e881f23fe20843be81ff1fd2020401296cf00da146c29e81ff103e47fc0028041802e0cd40f2808b0e1a22040218041102d02060688017000a079401296cf0a3614f440f832f2c0a47fc7f4809b0012050403f890517e901b601296cf002e00140ff85170a7a20ac3e9808100da06a4053870d1102010c122930f0dce0212053c02500122d4c08f8e46810b00940048b01023e3332040c00512c2005a03dc9171b9d01263189246804b005c002804900f6055c012831f03fe04f404096990cb10206002813d0102021427886132dea2f8a042c025063e19640ff4081823600960928017000a04f40ff8025010a04f40f2830f022e05145ef934d00022262012c081004902160a28009180a5ccc95c88e8804b04f40ff8145181e00940534081800a005c2c18017000a04f40428511061e045c4b088810b561c3460285a3012a112403e8080810b13c4924408183fe145c09e80090a7e207c8ff81452e6501ee024813d001201ec0928c2880f701240ff8517002e001409e81e5001213c4224853f1042481c0a28c1100f6311426485fb0a4e2fbc46f836280f700240248017000a04f40ff84f10a2e112429f8145182220ac3e9830f022e144444085ab0e1a168c04a824500fa2eb4600876903522fba024c017000a055c0ff8005009213c427784f300f6556c0408e2f1c6a051470a96f50fca3712040c081009201ec00280172c2e0362040c017000a0514024830f022e085cb75941f12f6025403e407b809213c4002830f03fe005c00487910b3e507c4bd809500f605c471b407b800a0c3c08b807c8093012416481fe8093005c00281e503fe00240248081010a01ec0598107071a11243f982451be64e4c65d40b3801239446e882f3017e1c1c2fd824511be324203dc04900f6))) (q (ReplayFast.packedGroup 6 0x19ec96d81890a2a0644001805118862fac3d88bfc80a3000c0288df91c1e4f9c6e6405180060bb4478833100ad00d62888121000a160c00482e1022e14bc02f870100a221b431685a7256e072423388f5006901462888117061e008c090870b00a1017e00482e10a5e0cf437b813d03ca0c3c230941f0f063d52029c003000a160c09e81e5061e399c6068e71079e10f405c88290e923a1c313832b1dea530431a96132b323872028c67b0d56255407d403b846206542d18052800b53a40018005027a0024170803b2a16000c257823d00e236ec6d782b12d0100ee0018d891bba3a147338c0d1ce213f41938787295d0016a7480048067000c6c487331819001609e8005105200cc01d823d000601c46de895f1af100ce0018d89181a1efc70e400580120b8409e8005105200ec0198801043100ee0018bd7184a310c3628c2e80671f6c01d92030f9600ca01dc003058e54946d340338006091447880711c1e31fc05b805f24490016001813d1b1230343998719000900260018009003f051c01d4009828e0022008c67f0c961b52004c009002204f40a280031b9a2fac08385230d763774b0d82908023000c00481451bba000c004947f0006002409e8beb002237e470780b91fad00260a280510066002400f813d02ae01ca00fc0330d1e000c028806d2c36007c09e8243000634445e086bb2c9d007e001806d2c36014401982f90012122c09e94dd00ee007caa5834480ef0c3c17c894f049201dc395922902be17ec135887325d101b6004806d02ae04f4028803300e7090c0018bc1056224e43e59203058e350a036c0330d1e0144019800900da090c00182f91a7213f4382886523fe4fd46ab804d048a3162036c00300a200cc17c813d0022596c158928709fa1f9475f4055ac26063c085818c80a3000c01982f90d1e0144743813d181a230c27c8e790972396c40783871ce1014602a813d00a10156001800900223484a75804d8c9a0cf40c788f92d5e08ac36788fb04c50046004864d022e0c3c0f2813d129e250c02a807704aa4f640b9801127961caa019c13d00661f940018c0d00061ad43084033827a000c019804d2a263a1a02bc7cb2406557a026c003009a015c001961b001201440368243178101b6001873508121ac4b2782431a210136001804d2ba500ce0018009022e0c3c0f280331dbe310c3a4862711021c343d694c102de025403e8e4e80af39343d68c4080a3000c70e87ad181900ce001803318823a1418e82ed056255dc766404d8626144449d8008806703cc004c14700060024019803b00e10126001803f847a3772019c009028a08f4001803b1bb9009e001803a801304f40044017854e086a004c1470006005c004823d17ad00260018009002e542c00182f9056208f41a28da7240a1f2a00bc147028a005a012c0031d61005e0018d89002e563a00dc00329e1005e00180091b123034a748e672a7a13f43c34009828e000c00b80091b76000c3f28dbd1052536200bc23d001305140018009028e303407f8d88801b000c7674009828a000c00281471d09001600181471b12563c00193d110523a1a001c017004a0014001830903ca07fc28b800d02320ceca6492f90ede063491d822f00c254bc06085fb0c4e2de4004801b004e020ca9f96ef034e515a013c1e50612081c2f8401b801200cc0128005001a005c001876f03ca0cec08c830929924be40c6822f2a5e189c5bc85fb0036009c0ff85170f8a5d9429f86c3104205a45a8400980660094002800d002e000c3b781e50676046418494c925f20634117952f0c4e2de400d802703fe145c02b80090cda14fc40f91ff1fd2072c0c088ff1c3d00ce0128005001a005c001876f03ca0cec08c830929924be40c6822f2a5e189c5bc85fb03fe145c00487a30a7e20849038033099224ac01f4033800a07fc28b8025001a005c001876f03ca0cec08c830929924be40c6822f2a5e189c5bc80090f4614fc40f91ff0036009c02b8b6303960224744402786124ee498197a52b4100360028003002e015c0454005802e00140ff803309ea009c4b0804d0282012400682c917d901360138017000a2584019800d001201247084027804e07fc019804d00a223fc17f84f52eb200344df8dd70d6a110c0d082950c1a1c6a028c04d006613d40ff8005001a005c0288ddf1bf6110cb8397650c6a1b0c122807a80a300cc27a81ff01de005c002870d0106013401984f503fe049c15c8658809b00cc27a8017000a07fc00680091bc20bc46fe844311aa2084412877d240e1fb4b779567010637cc38686291c2220b4342804d1c0a0dc49db8deb06ba0e1c0cf404d81ca07fa019c017000a07fc006802500122d0c019896102821c441648ad2806700340128b3300661c441228101004a00240068b4303fe001400b82132e0e5d9431a86c3122100ce0128009001a2d0c599831f03fe001400b865909da13bc08885ab167600cc3428073166101061228cac807f00940048ec10142225a006c041001a005c004800503fe006c0f2804d1e9a207c8ff805100da0cbc0249605007d01b60ff88a903fe01347a6881f23fe01447f4882b0fa6580470f4051809a07fc7a6881f23fe480c002801b001201440248e51270a00fa028c04d03fe3d3441587d31152002474481a91ca101360ff8517002e) (q (ReplayFast.packedGroup 6 0x9c0b0800b0236007403f81e9032625340d082f7043a1b2436782150e4a06cc3ff842d0c8a1df40bb80fd08524dcc8f681730266020c0a79636842b039c00d821d004e0584005811b003a01fc05682f703de1a3c416952110de04cc3af842923da05cc041888f012608520d9c01b01ce009c005811b003a0b640f48193043602bc0b082f70c6a1c9432280ed000e03f43a685fd00be06cc0b9421d81ce006c01381610016046c00e8f05043a528431a802702c2002c08d82d903d2064c4a681a1015e12e40b8874d01d908763ff921103dd086e073801b004e002c08d821b03d202aa10dc51f01d90866ab9813283d305842579167034257fc0f7401b81ce006c013800b0006052c019818f847a0ac4038401b8036009c03f401b8036039e01381f08037006c00e8033866a063ca99897904ae501c47d818c803b085c0a5401b842e009c08d80d3003600cc19b80bd0652058417b821901da02ec292863d0bfa05cc00e915d276621dc3be80e72b561a740d040e78c522324073856b12ed039e2c8915d0c520cdc08c80470f4a07a42f980e70cbe121caa4401d817a00740bb421984ae0a6c3658193010225344ba81a0842f009c03b42098a0225b202cc469282a0164166820884270e4c430978c84230da4078400380061532103c00312150816001842a8407000c152420180064b7a0ffc0032c9507f6001963e83ef000caf441f18006586a0f7c003102507b6001925e83cf000c67541e380062f5a0f0c0031b75076600189a683af000c75e41cf80062e4a0e5c0031d5107260018d78838f000c5a741c5800637320e1c0031c6506fe0018e288377000c70e41b7800639320d3c0031869068e0018e428343000c73c419f800636ba0cdc0031da506660018ed4832f000c6a74193800639fa0c8c0031db1062e0018c188313000c5714185800630920c1c00317f906060018bea82f7000c606417780063a120b9c0031ccd05c60018e5a82d3000c67f4165800637c20b1c0031c0105860018ddc82b3000c70641558006383a0a9c0031a2105460018d54829b000c5e0413b8006350a09bc0031a7104ce0018d208263000c6a4412d800631fa095c00318d9049e0018c58824b000c5d441238006323a090c0031939047e0018cd4823b000c58a411b80062d7a08ac003172904460018b6a821f000c5bb410d80062cfa085c00319ad040e0018cc88203000c57e40ff800632da07dc003195503de0018ecc81e3000c5c040ef800638f2076c0031ce103ae0018cc081cb000c6ce40db80062caa06cc0031b69035e0018da681a7000c6c440d1800630ba064c0031bf103160018c40817f000c74f40bd80063a1a05ac003188502ce0018ebe8163000c76f40a7800636f2052c0031aad02860018ea0813b000c74a409b80063a3204bc0031b2502560018d2c8127188cb1b408b863e0dba044c6cd2685021637d86fd008d007e001801f000902060018e872b7e3a1203ec7cb25d501ee03d8be70d1a2fb203dc68f0d7d01de0a3800a80db00c4029c00329a1013e001804e80a3000c1218cff1a220a346ab404b80064b2201fc0032c8900c6001953a8017000c002800905c212bc25980310016012c35492df00a20d748b485970a1e1dcc04e812d059a46a4100961b00fe4d4c7fc803e80a3000c25792df0d5212cc028961b00be01fc8e090d7075a0e8c8f091d30cba128c47c807280a3000c029404fa5be1aa48d4404b8006002c018800905c212cc257813d000a14441898219206e4ffc4a0857d28d21954331804b2682013c47c961b2336038c855404f818a00f2005c0030062002417084b3095e001400586a925be013c1ae903300a246a4b0d81d900fd014600192df0d5200148d491350402098401fc03f00e1013e8d4805f2382479c1d790d6801700c400482e1096612bc0028219038e002c81b894128d255c40ee8077251e01f2018c00300120b8425984af006201fc027866700da1aa496f90a701c6465a027c003006201fc00482e1096612bc002804f0d521d1496f919d214e14bc62382470946463c1d4807a809f00c400482e1096612bc09e800500160144027407f800615346ee82b319390146001873500ee01f4251927f212a0a7464e8ba92c36014203ec0030c7e1534a9d40778006396c696823f195501b6330810f10da51a42f3404f800a311c018c00300120b8425984af000a01dca32961b00fa07540ee927f0322199c330806d0d524b7c89c90a722aa463c8d19197009e0e9c018406d8006586c09e8219261201b203ec003038e40cc354874525be429c8c3852f048e128c8c783a300f7396c1218d2c80ef0014039c00329b501b646580db01c641f202fc0031cb60ac46f34005828a001202bc05719961a3c63d40578d1a1a4c64040358006335c35b8c8e8047000ca5c4005828e000c00482e1006a008c3a280052c36014e02f84af0d5100160018005006a008c3a281e5061e00241708117066a202402a80530a9a015c02fc4af12f9015e35386232981014e0018005006a079419a8157004604f46ee8e851cce303474384fd107d008e002813d061e00241708117004614bc274864d048e59649f64035800600142c1800905c20794187811700a600d43a4862711021c34a60815f0086168c04a807d2c3612bc3428511027a045c38086ab07ba) (ReplayFast.packedGroup 6 0x5ea7e87d501750006013814501d6055408a800101661f743c288710e82488c0584001828a050400b8031014e051408a8141016a009c0aa80eb068e032c006806924d21e243be95ab033225bc2838001005205b404f962c80030654118829d052e076c033800102de19fc16f85bf02ba1b543d285f3035500c618181e500621eac030806300a900c60a280308247043409181c6826b1cf40754129a9fa1f52091c7ad031103ae0a2830326b203460a087f1002d02ee0c0888b02c900fe00b803f038e050401381c5037607dc4a88014807f009c018800300a2005401f868f02aa058488280c8807f00c400a86ff0e8a000c01f84af00bb1b6401291aa807f1bfc0138207042a06f425f81f48063050400bc027002e06240e38115021a063c0fe895f04960a9c80a9225023621e405b87bb01b60a3c19793df030e0bd4aa78086802f07fc0138031030202d40c18015064a0bdc911895110ca05ec35b83250dea0a9c12591ff0f72005c3e0871d051e078c0ef941c8063009c0fe8031038a03bc01f94ae806300c4acc802702aa07f43ed8135007f1e249039223002900c600a80b9004e00c405c886523fe4f8c0064031a4460322016c30726b10066104805c802b064400a803f004e00c418880190e8200b416b834a8087072411080708033064400a803f004e00c400286270622080c011870d1102079404180192c0e010c4ae94c1261e24a42d5831709da0874909826280a301440b082f10219014617682f7023500c60368027006204dc0b48145010e054c0a0814d0646133409d40318482009c09380ff006205140808123025a05040928323099a03aa01fc1912e9e085c0c8801500425d3c0a54021ae9e01b4ba78321004500560c880210176009cba7813d002a3c34190803f01a2000c0288025095e08740fb83450f9a1df40948fab031f071c35b81148253063c0d14051ae9e04f400a8f0d064200fc06882432e9e04f400a8f0d064200fc028818701a20cec00181bb01da046c05e816104961494089808d064a1c7c3e3812910f6077c0d0875d045208ac25c84af015e18d434a8170807f00fc08d82f702c104ce93f87e3089a087c94b4051800601440dd80ed017a05841258525064a4c52068c0030266054c09d91050149005609e974f0006189428680d1002a08b401381a9037603b408d80bd01a60584125811305ee1bd435793b28353009c0018049047a0bb40e480d7220a029a068d74f00e502ee0c880212e9e0072048c2650176078a010c0270042023e0a2807680430644047802702961d0418380f50a920d2c16b80910aa6189c10681b9003200842be927d0ca6211caa14091815202440d440bb817603420d4c0cb033606a413290da83971cd41888627002a06e426785090db906a60a6823703c5065e06c8237032d066e0cd823702a60a9c0b4419b83920a9c038408f811e0642056c243010d023e0a0819b04ba01dc05681bb02e603b412f811b011e09843bd878123fe1fdc34885fb086e4e7405e40ad800602b40fb81d105da06a40e59105016506a617681a9220a1d4c08a41d183ee071c3a981c283531d4c07840ad8e6a02b43248f0d096a06a411e81c8835308f403980db062204fc1ac819e833705040018027038a05940b0807706321d4c0864191833606440138158832305dc0db819103520312007c33f03ca0744326800e835305dc176824b0632000c121823d02a2078419d81e5035207cc3e5822b0f72061c14786b10d6e07440584191836e1eb44af8191016214bc1218151047a078419e82470c9a0794007c00f0455066e0db8141018a051401381cf02b204fc3d6819b095e0642136c161048605a2134c0ed0176034a112c1bb0486054a048c225012204da132c0b70172035a029c141004e000c0e8823f0d62014c08d81610d1e5022029c1d1047e009c029804d048a04b2029c6b100a6250c131850109cd098e122810080a701340294261804e1f740b0425f804e087210ac0270429096e17f8027085256dc0b04257876613da12acba5199a331c63d8af90412332a129d28d251d094637f8056847f009c0bb815905da000c0f98243048a0544b09811e83e718d432680b1102203da018c1f3048600c2048c091011a043a119c1f3044a02345b2422fa306462c1d190a2845b08b40698329017908b618f831b014d089e2338531005211ac2544049809201c2112c08f0122021a111c07101b656ac0cf4221827e067a10ec161023606ec09f81a083d307a40e3421b8e8a013a10ac16102360684aff817683d3559c0e141b3874e551a08ec11d0b4a0fb41cd411d8b4a04741d6839f2179047685883a7235d045e5aa8e571cb225346e941098d6a0c7c94240a3821205f47414087810e2b3c0a1811c810f045c58280871612028c4784117823a12c458980871612045c58c86b52ab6489458380b7160609144a94117810e2c2408e88412dcd028e3e59203058e2c3a043c1490239018691f82e305a2045c26f8119065e018492288c70e8608ac32d8799212a021c08581252a9e028a0c9c23b0482029c4b080a4831f1adc0cc414f860655a207ec1572e9e23b4062808301fa009c0c040fd84f6062203fd74f0037078c0c087f1016a0514062868f031220b443291ff27660342001c0270036039c03f8003009a063a03fc01b01ce)))) (q (q (ReplayFast.packedGroup 6 0x5c02f8e5f0672122c037852b0062006c25b8117049e1544397808d2cd60c2468b4017802601040b88017096e395c41e806880df004c0208171096e004c0208e57002601040b8805f1cbe1cdc03c8dd3083a01ba03cc0130082017c72f8031003604fc4a6801722ce396202fc05f0082004c25b817080bf0104009817100be01a60a18c0280bf0104009805f00c73964258817080bf0104009812f00c61e2402f8e5480c701040098e5700c6005c018801b09f61df4a2489371a2e1ad48e792251cba02dc48c8d7e80c7115c29480310036010400984fb0dea044c3619385020e0adc3c4878b0f52492c24e84251ca901060a480310036010404682fb00c61e243be91ed085202fcba7809a80c7052403180fb0282062c03480a1013a41d49348017009a025a034c149028202640c5406382920904020406182fe43aa02fc01305ce300a020c001012900c60a3807f00270104018801300be113c39d80b500ab032c01e403180be01840098055002600c411e801300be050c5e640418026010448140138486010402f8013108234c2009c05f1082017c00980bb27a20104034805f09560332009c041016a307402f8069005e5ae4009801700c64f447514063863a0104034805f05565a042558e9a8083018c0208079244a02e42ef4079816a0104056406380be018405a86b100f2018c020921b063e017c1a08501048634a45db80b905ce43b487b87892406349c31a877d240e1f2c281844f03623cc4416850b010617ec342824519ea106424995030cd6313c1eb826680f3018c02082431a5d0106020806300f237a40598c1b0176006c11e8d9503f201f2059c06300f204640208de9047a09146ca8cad06761c5203cc079002e0bcc18f805f06820aac0de9681220a148405584ab1d2501e603c80b3005e091411e80cf18c902ce03c8041048a31d203cc3f10082017c11e8d5d0286585c5f0404180be051c00d831f12a2018c02080b518350106031823d1b2a257c00b96170081018e03182f101a1018e02f93d1016a018c03c80ad84862eda03cc0b3047a090c00b8ce12afa0914627406380be4f4405680b5028e0c7c00d806300f2035c6f2407980360c7c1589601110e01e43e540d797c243b46f140ad80be4f4439f83e309620d0412180ac81a3006c05dc14700bd02d60a1805e8167017c0fc806080bf0d0401380770486006c01382050682025405980bf016a028418f805f2c021d4c3e5809b240647fc04e94af2766062c1908096816b025405980bf016a08f404b40b5804e03ca059c6ff01660c6418f831b063a005c050809700a6062a059c20512a2006a056cd1719ea1f94695409985ce027203fc14502e101f600b8335005e53b40094079a406026c03c8143182501e61638e8a80d302840a18e9d00f2397c60e8069003601f4126801680fb01e472f823d1b2e01e472f8e9d183a01a400d8245195e01f4158957d1bd501f672f831d047a365c03f920300f901feaed946680f305240504069828e0282033c12d02022224081406384665292030c147003500c6178831d0061015611e8d8e806343b411e8d90803704440a48b5500362db49e880ac8037006c5aa81490221006e018801b16dd00c602a803115b1015611e8b21048a2bcc02a8243002e585c58540558a5206f2018c1430221006e088801b02862b6200dc84116422d9c9348789240e12dc5b4814916aa08d442b8b0b27a22db200bc0171c2605240df4017803601845f98031002e38b200dc1bf1c46006c02a4061828606fa02ac14317e500c60df823d108235ba00dc1bf028e2d1c178831d21da389200bce2506d235bc0df831f295e1e2490187cb0486341c9e881571c562d1c49c923324220c246e1400b8032034c158868f05f20974005801701b6079c28092230dca21ac43782c10f6a1d7c13596ef0fba057c04189a901c9005e00580168033006400d81c9026a079c0a280d701b614040a080db03c65554a24401b8282078c00c83330e7a1f0c06b826501b203a409a814526b2079c06d82cd26e625343bd819f24ba202c25c809705360e1c03c8570803300c400c81450035006601881e3014e076400c80da806300c40a080db01a608b44a8403184ba0514005401b83c6029c06996010f96480c1328f36802f009c038957301b500060a280d101d61cf4000801b002e064c0584017828a006c08a802702aa005c911886f0ebe1f748f681d30165006e00b81e501d605140a0832d004e0c0c00d954f033a1d04018878d00c606b434093190c6a43dca0780b910ee03c491980f6806306740f2832d0606053c107809902e9006e07e874100a9005e0758141004e005c3a0801a802f000400b823b014d005e0758741004e051400b83690eaa1e2403480f0802f01840384001828204d4000810b004e04b40a2810101d6049400b83690eaa1e243a08066802f04b4095832f03ca5714b02811f0ef658843ee80fe8003009c0a280eb028200c4000801700e2078c030c0db03b21d040304017800205140a080170422062200bc017000200c40a0802701d601fc1b487550f121d04034c0c900cf481c91180f6802f000401880eb028a0504013874100aa005c03880db03b2018600c81e080ab06040c480c5030a56dc3ee40178eaa1e243be9207002e043409481ce802f005c0ac87dd03ad) (q (ReplayFast.packedGroup 6 0x12c425b801b0a9e154413c83c70046038c01e839100d20a048e54023a1ae09e41e390cd210a42e403784771979007e005801d096202ac00d82450026007c2a890aa803f06d425884b70a9e09e41e3801f0046425200fc4b704f20f1c2a8854f22164bd42f39735006a16f484d858d02f9002e00e8147096212dc00d8007003e002c009854f2192429c07081cd038241cc86795cb2121002e055800b00fe31cc015823d1902317c2c488411905002e00f80ab005200949e880330016210412a403391122b3457f84f9106100a664c888915e1007e00f8029005600cc3498c9880674f44012c243004a021c62a87e718b900ae639824327a23122014c01f048a0904014869327a233ca014c241048a4f4468e401b80360076003801c803712dc25881470a9e15442a2801b28d25a249e885510a9e0104054961080374d0433786710bde17ec2cd804725a600ac042867900fa006a012c841188d008e430801a803f015c122889e80232454a1780111ff1002e03c823d048a31a2003c143000e050409e802700e6000c02880490046034c00581e1003e029c035960101561f343be84af0445007e18881cb05b2056caf0801e8047001c0a08027009204f40118073047a046c01280ab129a06840148569097205040bb868f027a046c001826901da00bc037922328122194358925d294218d402d4029815625340d08003045a02f404085090b561a1435940258236009c028800304d203b4012803f017a0cdcaef85250c7a1874af085fd02e618a40148177062212bc8ae81670afa00ea014c6ff095e086a012c11b000600940d29167251606840f7824927f5009601384af0439006600c8070800f050c003400f8d761ad40108e50801b028c1218256800f009c0478141009600cc00a8007044a09b4006824306322544043400d8432046a003c14100660054013808f007e14cc4628247001e046c12d81ed001a001c04983f2801f0794013808f0282005401f87e10dfe000c028800f021a071401285012b4e07d43a980390f9a1a14100805d0bf648cc1668036801f009c0a0808f002a00fc0f287e101824f6400180510d1e003c0e386e524460b04435886f0f6a1d7c13581e902be00a4006404b8282009c047806d00a6012c001805f0106048202fc027011e05040368053007e079400182450236058402f8627110201d44ae815f049204140d0405f804e058408d8003047e0854911868f10d61d6425c805f0ddd012e02580bc80a70794079805329cd020e013812d0202079438c831f007e25443a9823f2c4203fa03fcdd9048a31ea03ec1af2d6101760e18027063205944a8805d021d0016002807d181100160d3814715be069c121823d177a2f4c0028841187101f60a481a6800b069c9e88c37000a30dc03e8bf900fe21c44168f310d0a17ec044808b0106521c9c48ba504722f4a044c2a90ed62e9203fc7d30f0a0ee48f682a90106258c5d2400597ce001456f831f12a101f61f88245174901e64898d8480ef05840aa806b8a420422009c06b002501be220801280d30e8c0094063873e004a02fc5d7002501761a0807680830104013405b886a131c2184059826257fc043404f878e006a00fd31d003e4c3a01ac5cf0b86006a017c3870025006600c81e0804b0c6418d81c500a601c2010c68d0d1e3812006c141004e0034009844d000e00942998247298e000c00a86ff264a008425c8201232d008600a86ff0972080487c80df214d001e04180210bf618940a0802f01aa001c2968533002a04f4013953f0061001e01781410042103c20084110c42189430a800d0026113408c8007010a239c1238034800f12ec2ed804f0e8a001c00d404f8006231402e40358976009602d8034800f14cc00382468043009401781430282009c0f8802100c6539c0f2806c806b000c031402f801a12cc0094025801a004c22685e50ce251c425d80690029005e85a80e3236d003600681430282039a006c143001a04e401780c3073a0cec08c8035009e005c2cb80250df2231412393990cc2179ca1482670cfa1034b6580e301ba43d2012c02f00b21b64012919901c642a202cc00d018600bc09c8035073a009c00a86ff009e005c2cb80c10232017c2e1808500b211841bc840d035e089c1e240598282086a014c6290416027c02c802880bf165c013833b00be0754819929f247609640c6405f8676179c325923b028201b2027c0c3067604648f8879b0b8e094c33582e507fa102c1e04035873a017c3cd927f0b8e4b0c1d5909503b602242e580e3006a4662017c39d009e00bc33286670cbe113c00a800d067604e401380692b9e50a40378247073a0cec08c923b0b2a03e42e6863f12420fe420188e680df01b40ed81dd02661312034c6ff2e2d013e22780150dfe0034061839d023200bc85580dd004e43f4027813907f6101c94e83950f29016e37f8014802f016c0d98017231500360a1800c80c700944c9400da9aa0504055839d0b8e04f400a82d90dfe009436c874523aa009c1c3800d01de03c406483252b7d017e1179445213e0e9c8c04041861a1cfcab54031821a046c3f2811480370f2c08e8012802f0ec41d3918c8027010400980630082004c0378e5d0062006c72a801723da1dec90180410026017c72f81710286300c93488411afd005e009804102e2) (ReplayFast.packedGroup 4 0x1bfc183874126b20052008c001002e03540048027000e00440b4814d010e08243d6868f014a054c39e95850666031c166813b07260a6c01780b90026079c065953d20fe151c3c44013809a19340938727002642fa008c001002e03540048027000e08dc00c801102464dcc3bd8785240621c49118181270a0712008c2410002005c06a8009004e001c0088125025a0404104868f011a042c384873d2b0a102432681fb03d61c9c030401781aa009c003815902a203143d68237048206dc0f0811f00230134008400f82d204c40a88179010d00360a4800a80130024170400b803a153c2a8800b000e0152005c00b003a006c2a7801f096212dc00388410db2003c0068213002e5b5c022965700c9005e00b80e3216e018c8604017a372472403490ca801f0074420800b003617742f185510a9e007c0a384b1096e001c9e880170c5206b41bd800f02d60c24a91400f81561aa401e80af10ba003a00bc01d27a22104005801b0bba15442a7801f096202ac0a384b7000e1c3c354803d1e7602bcb2b96d7001f005c44f807b050a148ca33800f0f121e3c3be887d27e60084484401f80160074003801f0a9e154402a4017802e008c0718069238d008e85f80632191007e25888410021006e25884b70a9e076c0ee8861009d002e00f800b003a))) (q (q (ReplayFast.packedGroup 3 0x9c00084b9001e0036098800d010d004600584b301ea0352007c241001e002c2598009000e12ec01384b90022545400f811f04a2019a008c2410246005404686ff007e080432680670e121794aec400f801612cc00484bb004e12e400087410e7a11cc00782010482019ca8a803e801b25340b4400b802212bc0068027001600040038013028a1f0c00f8201003a005c11b82410032548400d401d82a208dc120801d03c1007e3a0802c803b03d406280b12846047a00dc1010312508c08a401780b205a2009c011095e0034013800b0002001c00a86ff04021aa40a2803f1092066c04880cb22310046005800d0022) (ReplayFast.packedGroup 2 0x604136816300ee091441e812d12860712002c00b097612e42598009000202ac003800f001a09144a68103000a54543d681a2801f009c024800d047a036c4a6819e801b046c4a681a08003002c2598009097212ec000800f032e009c008823700190046013801901b6007c021400f8022002c25980090976)) (q (ReplayFast.packedGroup 1 0x12ec25984b9001200040558027001e000c08d81230062090c122808712860402001c00b097612e42598009000202ac003800f004e0144001800502c2) (ReplayFast.packedGroup 0 0x70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42172 : (runProg 6 (evenMask 217) (s42172,get4 s42172 0) p42172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s42172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,Z6548,(R u1 Z3 1)⟩,⟨Z1127,Z4487,Z1127,Z1127⟩,⟨Z1960,Z5257,Z1960,Z1960⟩,⟨Z2751,Z5633,Z2751,Z2751⟩⟩,⟨⟨Z244,Z3923,(R Z6740 u68 68),Z244⟩,⟨Z1363,(R Z4626 u103 103),Z1363,Z1363⟩,⟨(R u108 Z2165 108),Z5350,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2939 113),Z5741,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z524,Z4226,Z7001,Z524⟩,⟨(R u93 Z1527 93),Z5087,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z5441,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),(R (R Z5986 u68 68) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z932,Z4366,(R Z7688 u92 92),Z932⟩,⟨Z1762,(R Z5167 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z5533,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R Z6180 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z6588,(R u65 Z28 65)⟩,⟨Z1186,Z4519,Z1186,Z1186⟩,⟨Z1984,Z5278,Z1984,Z1984⟩,⟨(R u120 Z2772 120),Z5662,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z293,Z4144,(R (R Z6830 u68 68) u92 92),Z293⟩,⟨(R Z1412 u75 75),Z4666,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 Z2220 108),Z5372,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2991,Z5782,Z2991,Z2991⟩⟩,⟨⟨(R Z692 u16 16),Z4258,Z7137,(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z5105,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z5459,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),(R Z6022 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z982,(R Z4392 u103 103),(R (R Z7722 u64 64) u92 92),Z982⟩,⟨Z1821,Z5197,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z5558,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3503,(R Z6280 u75 75),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z61,Z3811,(R Z6628 u64 64),Z61⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4548,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2037 8),Z5305,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z2809 u56 56),(R Z5686 u103 103),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z340,Z4167,(R Z6854 u68 68),Z340⟩,⟨(R u29 Z1473 29),Z4706,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R Z5392 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3016,Z5816,Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4296,(R (R Z7376 u64 64) u75 75),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1606,Z5125,Z1606,Z1606⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5482 u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u120 Z3305 120),Z6068,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u24 Z1000 24),Z4426,(R Z7767 u64 64),(R u24 Z1000 24)⟩,⟨Z1850,Z5217,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z5587,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,Z6392,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z6700 u64 64),(R u65 Z126 65)⟩,⟨Z1321,(R Z4591 u103 103),Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5328,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2877 120),(R Z5717 u103 103),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4200,(R Z6900 u64 64),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1495 93),Z5067,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z5421,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3054 60),Z5883,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z894,Z4331,Z7541,Z894⟩,⟨Z1727,Z5146,Z1727,Z1727⟩,⟨(R u113 Z2506 113),(R Z5513 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R Z6128 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u29 Z1044 29),Z4450,(R Z7816 u64 64),(R u29 Z1044 29)⟩,⟨Z1925,Z5237,Z1925,Z1925⟩,⟨(R u120 Z2666 120),Z5607,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3641,(R Z6448 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,Z6560,(R u1 Z15 1)⟩,⟨(R Z1143 u88 88),Z4492,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1966,Z5261,Z1966,Z1966⟩,⟨(R Z2755 u56 56),Z5641,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z255,Z4130,(R (R Z6795 u68 68) u92 92),Z255⟩,⟨Z1370,(R Z4632 u103 103),Z1370,Z1370⟩,⟨(R Z2187 u74 74),(R Z5355 u103 103),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u60 Z2950 60),Z5752,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4232,(R Z7015 u64 64),(R Z533 u12 12)⟩,⟨(R u93 Z1531 93),Z5091,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z5445,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,(R Z5994 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z959,Z4372,(R (R Z7696 u64 64) u92 92),Z959⟩,⟨Z1783,Z5176,Z1783,Z1783⟩,⟨(R u49 Z2528 49),Z5537,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,(R Z6204 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z6598 u64 64),(R u65 Z34 65)⟩,⟨(R Z1195 u88 88),(R Z4524 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1994,Z5284,Z1994,Z1994⟩,⟨(R u120 Z2776 120),Z5667,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4148,(R (R Z6837 u68 68) u92 92),(R Z297 u72 72)⟩,⟨Z1418,Z4671,Z1418,Z1418⟩,⟨(R Z2241 u75 75),Z5376,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z2995 u124 124),(R Z5791 u103 103),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z696,Z4270,(R Z7171 u64 64),Z696⟩,⟨(R u29 Z1568 29),Z5109,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),(R Z5465 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3245,(R (R Z6028 u64 64) u68 68),Z3245,Z3245⟩⟩,⟨⟨Z986,Z4402,(R (R Z7731 u64 64) u92 92),Z986⟩,⟨Z1828,Z5203,Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R Z5564 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3525,(R Z6360 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3818,Z6666,(R (R Z87 u68 68) u74 74)⟩,⟨Z1254,Z4556,Z1254,Z1254⟩,⟨(R u8 Z2045 8),Z5314,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2818 120),Z5693,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4172,(R Z6860 u68 68),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),Z4731,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2305 45),Z5398,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3038,(R Z5826 u103 103),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4310,(R Z7490 u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1648 80),Z5129,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u108 Z2472 108),Z5489,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3318,Z6084,Z3318,Z3318⟩⟩,⟨⟨Z1004,Z4431,Z7774,Z1004⟩,⟨(R u108 Z1861 108),Z5223,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2614 113),Z5591,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,Z6412,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3875,(R Z6712 u64 64),(R u8 Z154 8)⟩,⟨Z1328,Z4599,Z1328,Z1328⟩,⟨(R u109 Z2122 109),Z5333,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z5723,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4206,Z6951,(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),Z5073,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z5425,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z5956 u68 68),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z907,(R Z4340 u103 103),(R Z7545 u64 64),Z907⟩,⟨Z1733,Z5150,Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z5519,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,Z6136,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1077 93),Z4463,(R Z7842 u64 64),(R u93 Z1077 93)⟩,⟨Z1937,Z5241,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z5615,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3649,(R Z6510 u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R Z6567 u64 64),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),Z4508,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1970,Z5267,Z1970,Z1970⟩,⟨(R Z2760 u56 56),Z5652,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u8 Z263 8),Z4135,(R Z6803 u68 68),(R u8 Z263 8)⟩,⟨Z1383,(R Z4647 u103 103),Z1383,Z1383⟩,⟨Z2205,Z5362,Z2205,Z2205⟩,⟨(R u60 Z2961 60),Z5760,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z618,Z4246,(R Z7035 u64 64),Z618⟩,⟨(R u93 Z1535 93),Z5095,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z5449,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3206,(R Z6006 u68 68),Z3206,Z3206⟩⟩,⟨⟨Z968,Z4379,(R Z7703 u92 92),Z968⟩,⟨Z1789,Z5182,Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z5543 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,(R Z6228 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,Z6608,(R u1 Z38 1)⟩,⟨(R Z1199 u88 88),Z4531,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2000,(R Z5290 u103 103),Z2000,Z2000⟩,⟨Z2780,Z5674,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z302 8),Z4156,(R Z6842 u68 68),(R u8 Z302 8)⟩,⟨(R u60 Z1426 60),Z4686,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5382 u103 103),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2999,Z5797,Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4280,(R (R Z7271 u64 64) u74 74),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),Z5115,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z5472,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3261,(R Z6038 u75 75),Z3261,Z3261⟩⟩,⟨⟨Z991,Z4416,(R Z7740 u64 64),Z991⟩,⟨Z1837,Z5209,Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z5570,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3563,Z6368,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,Z6680,(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),Z4564,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2073 120),Z5318,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2831,Z5707,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z354 8),Z4187,(R Z6872 u68 68),(R u8 Z354 8)⟩,⟨(R u93 Z1487 93),Z5059,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z5406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,(R Z5837 u103 103),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4316,(R Z7514 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5136,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5497,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3327,Z6096,Z3327,Z3327⟩⟩,⟨⟨Z1009,(R Z4439 u103 103),Z7792,Z1009⟩,⟨(R u45 Z1885 45),(R Z5227 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2626,Z5597,Z2626,Z2626⟩,⟨Z3618,Z6420,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3879,(R Z6723 u68 68),(R u1 Z195 1)⟩,⟨Z1351,Z4604,Z1351,Z1351⟩,⟨Z2144,Z5339,Z2144,Z2144⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z5727 u103 103),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z466,Z4212,(R Z6982 u92 92),Z466⟩,⟨(R u29 Z1503 29),Z5077,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z5431,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R (R Z5963 u68 68) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z923,Z4348,(R Z7580 u92 92),Z923⟩,⟨Z1749,(R Z5157 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z5523,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,Z6148,Z3417,Z3417⟩⟩,⟨⟨Z1091,Z4468,(R Z7848 u64 64),Z1091⟩,⟨Z1945,Z5247,Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z5620,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3668,(R Z6524 u92 92),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,Z6580,(R u65 Z24 65)⟩,⟨(R u24 Z1158 24),Z4513,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1974,Z5272,Z1974,Z1974⟩,⟨Z2768,Z5656,Z2768,Z2768⟩⟩,⟨⟨Z283,Z4139,(R Z6812 u68 68),Z283⟩,⟨(R Z1408 u92 92),Z4652,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2212 u44 44),Z5366,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2979,(R Z5767 u103 103),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4251,(R Z7125 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z5101,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),Z5455,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3211,(R Z6014 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z972,Z4386,(R Z7710 u92 92),Z972⟩,⟨Z1815,Z5193,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z5552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,(R Z6256 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,Z6616,(R u1 Z42 1)⟩,⟨(R u24 Z1206 24),Z4536,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2030,Z5297,Z2030,Z2030⟩,⟨Z2804,(R Z5680 u103 103),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z309 8),Z4163,(R (R Z6847 u64 64) u68 68),(R u8 Z309 8)⟩,⟨(R u29 Z1468 29),Z4692,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5388,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u60 Z3007 60),Z5805,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u80 Z759 80),Z4288,(R (R Z7350 u75 75) u92 92),(R u80 Z759 80)⟩,⟨(R u93 Z1592 93),(R Z5119 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5476,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3294,(R Z6060 u92 92),Z3294,Z3294⟩⟩,⟨⟨(R u24 Z996 24),Z4422,Z7746,(R u24 Z996 24)⟩,⟨Z1845,Z5213,Z1845,Z1845⟩,⟨(R u49 Z2590 49),Z5576,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3572,Z6380,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3855,Z6684,(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),Z4583,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2089 45),Z5322,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2869 120),Z5711,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u8 Z360 8),Z4195,Z6888,(R u8 Z360 8)⟩,⟨(R u93 Z1491 93),Z5063,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z5417,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3048 u124 124),Z5855,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4324,(R (R Z7521 u64 64) u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5140 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),Z5508,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3333,Z6116,Z3333,Z3333⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4444,Z7810,(R (R Z1039 u68 68) u92 92)⟩,⟨(R u109 Z1906 109),Z5233,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2651 u56 56),Z5601,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3633,Z6432,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3883,(R Z6734 u68 68),(R u65 Z226 65)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4619,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R Z2157 u44 44),(R Z5344 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2927 113),Z5733,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z479,Z4220,(R Z6989 u92 92),Z479⟩,⟨(R u29 Z1507 29),Z5081,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R Z5435 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5974 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,Z4362,(R Z7611 u64 64),Z927⟩,⟨Z1756,Z5163,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z5527,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3430,Z6156,Z3430,Z3430⟩⟩,⟨⟨(R u24 Z1107 24),Z4480,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1951,Z5251,Z1951,Z1951⟩,⟨Z2731,(R Z5627 u103 103),Z2731,Z2731⟩,⟨Z3677,Z6534,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,Z6550,(R u1 Z7 1)⟩,⟨Z1138,Z4488,Z1138,Z1138⟩,⟨Z1961,Z5258,Z1961,Z1961⟩,⟨Z2752,Z5636,Z2752,Z2752⟩⟩,⟨⟨Z247,Z4122,(R (R Z6747 u64 64) u68 68),Z247⟩,⟨Z1364,(R Z4627 u103 103),Z1364,Z1364⟩,⟨(R u108 Z2173 108),Z5351,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2942,Z5742,Z2942,Z2942⟩⟩,⟨⟨Z525,Z4227,Z7011,Z525⟩,⟨(R u93 Z1528 93),Z5088,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z5442,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),(R (R Z5988 u68 68) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z933,Z4367,(R Z7689 u92 92),Z933⟩,⟨Z1763,(R Z5170 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2525 49),(R Z5534 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,(R (R Z6192 u74 74) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,Z6592,(R u65 Z29 65)⟩,⟨Z1187,Z4520,Z1187,Z1187⟩,⟨Z1987,Z5279,Z1987,Z1987⟩,⟨(R u120 Z2773 120),Z5663,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z294 u72 72),Z4145,(R (R Z6831 u68 68) u92 92),(R Z294 u72 72)⟩,⟨Z1414,Z4667,Z1414,Z1414⟩,⟨(R u108 Z2223 108),Z5373,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2992,Z5788,Z2992,Z2992⟩⟩,⟨⟨(R Z693 u16 16),Z4260,Z7146,(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),Z5106,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z5462,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,(R Z6024 u68 68),Z3237,Z3237⟩⟩,⟨⟨Z983,Z4396,(R Z7724 u92 92),Z983⟩,⟨Z1822,Z5198,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z5559 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,(R Z6286 u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,Z6656,(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4551,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2039 8),Z5306,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2810 u56 56),Z5688,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z343,Z4168,(R (R Z6855 u64 64) u68 68),Z343⟩,⟨(R u29 Z1475 29),Z4707,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),(R Z5395 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,(R Z5821 u103 103),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4306,(R (R Z7387 u64 64) u75 75),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u24 Z1611 24),Z5126,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5483 u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u120 Z3310 120),Z6070,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u24 Z1001 24),Z4427,Z7770,(R u24 Z1001 24)⟩,⟨(R u108 Z1852 108),Z5220,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2605 113),Z5588,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R Z6398 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,Z6704,(R u65 Z127 65)⟩,⟨Z1322,(R Z4592 u103 103),Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z5329,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2878 120),Z5718,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4202,(R Z6948 u92 92),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1496 93),Z5068,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z5422,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3056 60),Z5902,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z900,Z4332,Z7542,Z900⟩,⟨Z1729,Z5147,Z1729,Z1729⟩,⟨(R u113 Z2507 113),Z5514,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,Z6130,Z3341,Z3341⟩⟩,⟨⟨Z1065,Z4451,(R Z7817 u64 64),Z1065⟩,⟨Z1930,Z5238,Z1930,Z1930⟩,⟨(R u120 Z2667 120),Z5608,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3642,(R Z6496 u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,Z6564,(R u1 Z16 1)⟩,⟨(R Z1144 u88 88),Z4495,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,Z5262,Z1967,Z1967⟩,⟨(R Z2756 u56 56),Z5642,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u8 Z259 8),Z4131,(R Z6798 u68 68),(R u8 Z259 8)⟩,⟨Z1376,(R Z4642 u103 103),Z1376,Z1376⟩,⟨Z2189,Z5356,Z2189,Z2189⟩,⟨(R u60 Z2957 60),(R Z5753 u103 103),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4234,Z7025,(R Z534 u12 12)⟩,⟨(R u93 Z1532 93),Z5092,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R Z5446 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3195,(R Z5996 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z960,Z4373,(R Z7697 u92 92),Z960⟩,⟨Z1786,Z5177,Z1786,Z1786⟩,⟨(R u49 Z2529 49),Z5540,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,(R Z6212 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z6599 u64 64),Z35⟩,⟨(R Z1196 u88 88),Z4527,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,(R Z5285 u103 103),Z1996,Z1996⟩,⟨Z2777,Z5670,Z2777,Z2777⟩⟩,⟨⟨Z298,Z4151,(R (R (R Z6838 u64 64) u68 68) u92 92),Z298⟩,⟨(R u60 Z1420 60),Z4672,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2269 108),Z5377,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2996 u124 124),(R Z5794 u103 103),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4272,(R Z7207 u74 74),(R u80 Z712 80)⟩,⟨(R u29 Z1569 29),Z5110,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z5467,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3258,Z6030,Z3258,Z3258⟩⟩,⟨⟨Z988,Z4403,(R (R Z7732 u64 64) u92 92),Z988⟩,⟨Z1830,Z5206,Z1830,Z1830⟩,⟨(R u49 Z2577 49),(R Z5565 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3540,Z6362,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3820,Z6668,Z88⟩,⟨(R u29 Z1255 29),(R Z4559 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2048 8),Z5315,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2820 120),Z5696,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4182,(R Z6861 u68 68),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),Z4732,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5401,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3041,(R Z5827 u103 103),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4311,Z7493,(R u80 (R Z827 u72 72) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5131,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5492,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3319,Z6088,Z3319,Z3319⟩⟩,⟨⟨(R u24 Z1006 24),Z4432,(R Z7775 u64 64),(R u24 Z1006 24)⟩,⟨(R Z1867 u68 68),Z5224,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2615 113),Z5592,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3614,Z6414,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3876,(R Z6713 u68 68),(R u8 Z160 8)⟩,⟨Z1329,Z4600,Z1329,Z1329⟩,⟨(R u109 Z2128 109),Z5334,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z5724,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4207,Z6956,(R u1 Z420 1)⟩,⟨Z1500,Z5074,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z5426,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z5958 u68 68),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z920,Z4343,(R Z7556 u64 64),Z920⟩,⟨Z1735,Z5152,Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z5520,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,Z6138,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1082 93),Z4464,Z7844,(R u93 Z1082 93)⟩,⟨Z1940,Z5242,Z1940,Z1940⟩,⟨(R u49 Z2688 49),Z5616,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3651,(R Z6512 u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z6568 u64 64),(R u65 Z21 65)⟩,⟨Z1148,Z4510,Z1148,Z1148⟩,⟨Z1971,Z5268,Z1971,Z1971⟩,⟨(R u120 Z2762 120),Z5653,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z267,Z4136,(R (R Z6805 u64 64) u68 68),Z267⟩,⟨Z1401,(R Z4648 u103 103),Z1401,Z1401⟩,⟨Z2209,Z5363,Z2209,Z2209⟩,⟨(R u60 Z2962 60),(R Z5761 u103 103),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4247,Z7087,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z5096,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2381,Z5452,Z2381,Z2381⟩,⟨Z3207,(R Z6008 u68 68),Z3207,Z3207⟩⟩,⟨⟨Z969,Z4380,(R (R Z7704 u64 64) u92 92),Z969⟩,⟨(R Z1812 u103 103),Z5185,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z5546,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,(R (R Z6230 u64 64) u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z6610,(R u1 Z39 1)⟩,⟨Z1200,Z4532,Z1200,Z1200⟩,⟨Z2001,(R Z5291 u103 103),Z2001,Z2001⟩,⟨Z2785,Z5675,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z305 8),(R Z4159 u103 103),(R Z6844 u68 68),(R u8 Z305 8)⟩,⟨(R u60 Z1428 60),Z4687,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5383,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u60 Z3000 60),Z5800,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4281 u103 103),(R Z7285 u74 74),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),Z5116,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),(R Z5473 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,Z6048,Z3263,Z3263⟩⟩,⟨⟨Z992,Z4418,Z7742,Z992⟩,⟨(R Z1839 u44 44),Z5210,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2587 49),Z5571,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3564,Z6370,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,Z6681,(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),Z4568,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5319 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2839 u103 103),Z5708,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4188,(R (R Z6873 u64 64) u68 68),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1488 93),Z5060,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z5407,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,Z5845,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4318,(R Z7516 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5137,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z5498,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R Z6100 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z1019,(R Z4440 u103 103),(R Z7795 u64 64),Z1019⟩,⟨(R u45 Z1886 45),Z5228,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2628,Z5598,Z2628,Z2628⟩,⟨Z3619,Z6426,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3880,(R Z6728 u68 68),(R u1 Z200 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4615,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2145,Z5341,Z2145,Z2145⟩,⟨Z2893,(R Z5730 u103 103),Z2893,Z2893⟩⟩,⟨⟨Z469,Z4216,(R Z6983 u92 92),Z469⟩,⟨(R u29 Z1504 29),Z5078,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z5432,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z5964 u68 68) u74 74),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z924,Z4350,(R Z7582 u92 92),Z924⟩,⟨Z1750,Z5158,Z1750,Z1750⟩,⟨(R u113 Z2515 113),(R Z5524 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3422,Z6150,Z3422,Z3422⟩⟩,⟨⟨Z1095,Z4471,(R Z7852 u64 64),Z1095⟩,⟨Z1946,Z5248,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z5624,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3671,(R Z6526 u92 92),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z6582,(R u65 Z25 65)⟩,⟨Z1161,Z4515,Z1161,Z1161⟩,⟨Z1975,Z5275,Z1975,Z1975⟩,⟨Z2769,Z5657,Z2769,Z2769⟩⟩,⟨⟨Z290,Z4140,(R Z6816 u68 68),Z290⟩,⟨(R (R Z1409 u75 75) u92 92),Z4654,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R Z2214 u44 44),Z5367,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2982,Z5773,Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4252,(R Z7126 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z5102,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),(R Z5456 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),(R Z6016 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z979,Z4388,(R (R Z7711 u64 64) u92 92),Z979⟩,⟨(R Z1817 u103 103),Z5194,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),Z5553,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,(R Z6260 u75 75),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,Z6620,(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4545,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2032,Z5298,Z2032,Z2032⟩,⟨Z2806,(R Z5681 u103 103),Z2806,Z2806⟩⟩,⟨⟨(R u8 Z310 8),Z4164,(R Z6848 u68 68),(R u8 Z310 8)⟩,⟨(R u29 Z1469 29),Z4702,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5389,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u60 Z3009 60),Z5806,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z776 u75 75),Z4292,(R (R Z7351 u75 75) u92 92),(R Z776 u75 75)⟩,⟨(R u93 Z1593 93),Z5120,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5479,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u120 Z3298 120),Z6062,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z997,Z4423,(R Z7747 u64 64),Z997⟩,⟨(R u108 Z1846 108),(R Z5214 u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2591 49),Z5579,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3575,Z6384,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R Z6688 u64 64),(R u1 Z102 1)⟩,⟨Z1304,Z4584,Z1304,Z1304⟩,⟨(R u45 Z2090 45),Z5325,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2871 120),Z5712,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4196,(R Z6890 u92 92),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1492 93),Z5064,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z5418,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3049 u124 124),Z5856,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4325,Z7523,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5141,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2500 49),Z5510,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3334,Z6118,Z3334,Z3334⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4446,(R Z7811 u64 64),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z1917 109),Z5234,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2660 120),Z5602,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3635,Z6436,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3884,(R Z6735 u68 68),(R u65 Z227 65)⟩,⟨(R Z1358 u74 74),Z4620,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2159 u44 44),Z5345,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2928 113),Z5736,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4222 u103 103),(R Z6990 u92 92),(R Z480 u12 12)⟩,⟨(R u29 Z1508 29),Z5082,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z5436,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5976 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z929,Z4363,(R Z7622 u64 64),Z929⟩,⟨Z1759,Z5164,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z5530,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,Z6160,Z3451,Z3451⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4483 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1954,Z5252,Z1954,Z1954⟩,⟨Z2734,(R Z5630 u103 103),Z2734,Z2734⟩,⟨Z3679,Z6536,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,Z6552,(R u1 Z9 1)⟩,⟨Z1140,Z4490,Z1140,Z1140⟩,⟨Z1962,Z5259,Z1962,Z1962⟩,⟨Z2753,Z5637,Z2753,Z2753⟩⟩,⟨⟨(R u8 Z249 8),Z4123,(R (R (R Z6763 u64 64) u68 68) u74 74),(R u8 Z249 8)⟩,⟨Z1368,(R Z4628 u103 103),Z1368,Z1368⟩,⟨(R u108 Z2174 108),Z5352,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2946,Z5745,Z2946,Z2946⟩⟩,⟨⟨Z530,Z4228,Z7013,Z530⟩,⟨(R u93 Z1529 93),Z5089,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),Z5443,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),(R Z5990 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z934,Z4368,(R Z7691 u92 92),Z934⟩,⟨Z1765,(R Z5171 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z5535,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,(R Z6196 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,Z6594,(R u65 Z30 65)⟩,⟨Z1190,(R Z4522 u103 103),Z1190,Z1190⟩,⟨Z1989,Z5280,Z1989,Z1989⟩,⟨(R u120 Z2774 120),(R Z5664 u103 103),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z295 u72 72),Z4146,(R (R Z6833 u68 68) u92 92),(R Z295 u72 72)⟩,⟨Z1415,Z4668,Z1415,Z1415⟩,⟨Z2229,(R Z5374 u103 103),Z2229,Z2229⟩,⟨(R Z2993 u124 124),(R Z5789 u103 103),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4264,(R Z7151 u64 64),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5107 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2396 45),Z5463,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3242,(R (R Z6026 u64 64) u68 68),Z3242,Z3242⟩⟩,⟨⟨Z984,Z4400,(R Z7725 u92 92),Z984⟩,⟨Z1824,Z5201,Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R Z5560 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,(R Z6288 u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,Z6660,(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4552,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2041,Z5312,Z2041,Z2041⟩,⟨(R u120 Z2815 120),Z5691,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4170,(R Z6857 u68 68),(R Z347 u72 72)⟩,⟨(R u29 Z1476 29),Z4708,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),(R Z5396 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3025,(R Z5822 u103 103),Z3025,Z3025⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4308,(R Z7390 u75 75),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5127,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5486 u103 103),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R Z3313 u124 124),Z6072,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u24 Z1002 24),Z4428,Z7771,(R u24 Z1002 24)⟩,⟨(R u108 Z1855 108),Z5221,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2612 113),Z5589,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3595,(R Z6400 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R Z6706 u64 64),(R u65 Z130 65)⟩,⟨Z1323,Z4595,Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z5330,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2880 120),Z5719,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4203,Z6949,(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1497 93),Z5071,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R Z5423 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3061 60),Z5942,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z903,Z4336,Z7543,Z903⟩,⟨Z1730,Z5148,Z1730,Z1730⟩,⟨(R u113 Z2508 113),Z5515,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z6132,Z3351,Z3351⟩⟩,⟨⟨(R u93 Z1070 93),Z4452,Z7835,(R u93 Z1070 93)⟩,⟨Z1934,(R Z5239 u103 103),Z1934,Z1934⟩,⟨(R u120 Z2673 120),(R Z5609 u103 103),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3644,(R Z6500 u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z6565 u64 64),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z4496,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,Z5263,Z1968,Z1968⟩,⟨(R Z2757 u56 56),Z5645,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z261 8),Z4132,(R Z6800 u68 68),(R u8 Z261 8)⟩,⟨Z1380,(R Z4643 u103 103),Z1380,Z1380⟩,⟨Z2203,Z5357,Z2203,Z2203⟩,⟨(R u60 Z2958 60),Z5756,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4235,Z7029,(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),Z5093,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z5447,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3198,(R Z5998 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z962,Z4374,(R Z7699 u92 92),Z962⟩,⟨Z1787,Z5178,Z1787,Z1787⟩,⟨(R u49 Z2530 49),Z5541,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,(R Z6216 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z6600 u64 64),(R u1 Z36 1)⟩,⟨(R Z1197 u88 88),Z4528,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1998,(R Z5286 u103 103),Z1998,Z1998⟩,⟨Z2778,Z5671,Z2778,Z2778⟩⟩,⟨⟨(R Z299 u72 72),Z4152,(R Z6839 u68 68),(R Z299 u72 72)⟩,⟨(R u60 Z1422 60),Z4675,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2270 108),Z5380,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2997,(R Z5795 u103 103),Z2997,Z2997⟩⟩,⟨⟨(R Z722 u74 74),Z4276,(R (R Z7245 u74 74) u92 92),(R Z722 u74 74)⟩,⟨(R u93 Z1580 93),Z5113,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z5468,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3259,(R Z6034 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z989,Z4404,Z7733,Z989⟩,⟨Z1831,Z5207,Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z5566,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,Z6364,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R Z6672 u64 64),(R u1 Z89 1)⟩,⟨Z1278,(R Z4560 u103 103),Z1278,Z1278⟩,⟨(R u120 Z2068 120),Z5316,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2822 120),Z5700,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4183,(R (R Z6862 u64 64) u68 68),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),Z5057,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z5402,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3042,(R Z5830 u103 103),Z3042,Z3042⟩⟩,⟨⟨Z830,Z4312,Z7495,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5132,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2478 108),Z5493,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3320,Z6090,Z3320,Z3320⟩⟩,⟨⟨(R u24 Z1007 24),Z4434,(R Z7786 u64 64),(R u24 Z1007 24)⟩,⟨Z1871,Z5225,Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z5593,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3615,Z6416,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3877,(R Z6717 u68 68),(R Z165 u12 12)⟩,⟨Z1330,Z4602,Z1330,Z1330⟩,⟨Z2133,Z5335,Z2133,Z2133⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z5725 u103 103),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4208,Z6957,(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1501 29),Z5075,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z5429,Z2329,Z2329⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z5960 u68 68),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z921,Z4344,Z7559,Z921⟩,⟨Z1736,Z5155,Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z5521,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3395,Z6140,Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1083 93),Z4466,Z7846,(R u93 Z1083 93)⟩,⟨Z1941,Z5245,Z1941,Z1941⟩,⟨(R u49 Z2693 49),Z5618,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3656,(R Z6514 u92 92),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z6570,(R u65 Z22 65)⟩,⟨(R u24 Z1154 24),Z4511,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1972,(R Z5269 u103 103),Z1972,Z1972⟩,⟨(R u120 Z2763 120),Z5654,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z281,Z4137,(R (R Z6807 u68 68) u92 92),Z281⟩,⟨Z1404,Z4650,Z1404,Z1404⟩,⟨(R Z2210 u44 44),Z5364,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2965,(R Z5763 u103 103),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4248,(R Z7106 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1552,Z5097,Z1552,Z1552⟩,⟨Z2382,Z5453,Z2382,Z2382⟩,⟨Z3208,(R Z6010 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z970,Z4383,(R Z7706 u92 92),Z970⟩,⟨(R Z1813 u103 103),Z5186,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),Z5549,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,(R (R Z6232 u64 64) u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,Z6612,(R u1 Z40 1)⟩,⟨(R u24 Z1203 24),Z4534,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2002,Z5293,Z2002,Z2002⟩,⟨Z2787,Z5678,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z307 8),(R Z4160 u103 103),(R Z6845 u68 68),(R u8 Z307 8)⟩,⟨(R u60 Z1431 60),Z4688,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 Z2279 108),Z5384,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u60 Z3005 60),Z5801,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4282 u103 103),(R (R Z7291 u64 64) u74 74),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z5117,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2433 u103 103),Z5474,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u120 Z3292 120),Z6050,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u24 Z994 24),Z4419,Z7743,(R u24 Z994 24)⟩,⟨(R Z1840 u44 44),Z5211,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2588 49),Z5572,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3566,Z6372,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,Z6682,(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),Z4572,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5320,Z2083,Z2083⟩,⟨(R u120 Z2867 120),(R Z5709 u103 103),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u8 Z357 8),Z4192,(R Z6876 u68 68),(R u8 Z357 8)⟩,⟨(R u93 Z1489 93),Z5061,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z5410,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3046 u124 124),Z5846,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4320,(R Z7519 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5138,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z5501,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3330,(R Z6102 u74 74),Z3330,Z3330⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4442,(R Z7796 u64 64),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1894,Z5229,Z1894,Z1894⟩,⟨(R u60 Z2642 60),Z5599,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3620,Z6428,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3881,(R Z6729 u68 68),(R u1 Z207 1)⟩,⟨(R Z1355 u92 92),Z4616,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2146,Z5342,Z2146,Z2146⟩,⟨(R u49 Z2895 49),(R Z5731 u103 103),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z476,Z4218,(R Z6984 u92 92),Z476⟩,⟨(R u29 Z1505 29),Z5079,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z5433,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z5966 u68 68) u75 75),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z925,Z4351,(R (R Z7587 u64 64) u92 92),Z925⟩,⟨Z1751,Z5159,Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z5525,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3424,Z6152,Z3424,Z3424⟩⟩,⟨⟨(R u24 Z1096 24),Z4472,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1948,Z5249,Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R Z5625 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3672,(R Z6528 u92 92),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z6584,(R u65 Z26 65)⟩,⟨Z1167,Z4516,Z1167,Z1167⟩,⟨Z1976,Z5276,Z1976,Z1976⟩,⟨Z2770,Z5658,Z2770,Z2770⟩⟩,⟨⟨Z291,Z4142,(R (R Z6817 u64 64) u68 68),Z291⟩,⟨(R (R Z1410 u75 75) u92 92),Z4655,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨Z2215,Z5368,Z2215,Z2215⟩,⟨Z2989,Z5778,Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4254,(R (R Z7127 u64 64) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z5103,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z5457,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3233 u64 64),(R Z6018 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z980,(R Z4390 u103 103),(R Z7720 u92 92),Z980⟩,⟨Z1818,Z5195,Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z5554,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,(R Z6272 u75 75),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z6624,(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4546,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2034 8),Z5301,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2807,(R Z5682 u103 103),Z2807,Z2807⟩⟩,⟨⟨Z318,Z4165,(R Z6850 u68 68),Z318⟩,⟨(R u29 Z1471 29),Z4703,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z5390 u103 103),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3011,Z5809,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4294,(R (R (R Z7352 u64 64) u75 75) u92 92),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1594 93),Z5121,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5480,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u120 Z3299 120),Z6064,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z998,Z4424,(R Z7758 u64 64),Z998⟩,⟨Z1847,Z5215,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z5580,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3579,Z6386,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,Z6692,(R u1 Z103 1)⟩,⟨Z1307,Z4587,Z1307,Z1307⟩,⟨(R u45 Z2095 45),Z5326,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2872 120),Z5715,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4197,Z6893,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1493 93),(R Z5065 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z5419,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3050 u124 124),Z5862,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4326,Z7531,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5142,Z1712,Z1712⟩,⟨(R u49 Z2502 49),Z5511,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3335,Z6120,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4447,(R Z7814 u64 64),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R Z1920 u103 103),Z5235,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2661 120),Z5603,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3637,Z6440,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3885,(R (R Z6737 u68 68) u92 92),(R u65 Z232 65)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4623 u103 103),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2161,Z5346,Z2161,Z2161⟩,⟨(R u113 Z2933 113),Z5737,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4223 u103 103),(R (R Z6991 u64 64) u92 92),(R Z481 u12 12)⟩,⟨(R u29 Z1509 29),Z5083,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z5437,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5978 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z930,Z4364,Z7625,Z930⟩,⟨Z1760,(R Z5165 u103 103),Z1760,Z1760⟩,⟨Z2522,Z5531,Z2522,Z2522⟩,⟨Z3452,(R Z6168 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u24 Z1111 24),(R Z4484 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1956,Z5253,Z1956,Z1956⟩,⟨Z2742,(R Z5631 u103 103),Z2742,Z2742⟩,⟨Z3680,Z6538,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3710,Z6556,(R u1 Z11 1)⟩,⟨(R Z1142 u88 88),Z4491,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,(R Z5260 u103 103),Z1963,Z1963⟩,⟨Z2754,Z5638,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z250 8),Z4124,(R (R Z6773 u68 68) u75 75),(R u8 Z250 8)⟩,⟨Z1369,(R Z4631 u103 103),Z1369,Z1369⟩,⟨(R u108 Z2176 108),Z5353,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2947 60),Z5746,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z531,Z4231,Z7014,Z531⟩,⟨(R u93 Z1530 93),Z5090,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),Z5444,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3182 u64 64),(R Z5992 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z936,Z4370,(R Z7694 u92 92),Z936⟩,⟨Z1770,Z5173,Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z5536,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,(R Z6200 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z6596,(R u65 Z32 65)⟩,⟨Z1193,(R Z4523 u103 103),Z1193,Z1193⟩,⟨Z1993,Z5283,Z1993,Z1993⟩,⟨(R u120 Z2775 120),Z5666,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4147,(R (R Z6836 u68 68) u92 92),(R Z296 u72 72)⟩,⟨(R u60 Z1417 60),Z4670,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2232,Z5375,Z2232,Z2232⟩,⟨(R Z2994 u124 124),(R Z5790 u103 103),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4266,Z7165,(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z5108,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),Z5464,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3243,(R (R Z6027 u64 64) u68 68),Z3243,Z3243⟩⟩,⟨⟨Z985,Z4401,(R Z7730 u92 92),Z985⟩,⟨Z1825,Z5202,Z1825,Z1825⟩,⟨Z2575,(R Z5561 u103 103),Z2575,Z2575⟩,⟨Z3519,(R (R Z6292 u64 64) u75 75),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,Z6664,(R u65 Z71 65)⟩,⟨(R (R u24 Z1223 24) u56 56),Z4555,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u8 Z2043 8),Z5313,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2817 120),Z5692,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4171,(R Z6858 u68 68),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),Z4730,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z5397,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3037,(R Z5823 u103 103),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4309,(R (R Z7396 u64 64) u75 75),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u80 Z1642 80),Z5128,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2470 80),(R Z5487 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3317,Z6080,Z3317,Z3317⟩⟩,⟨⟨Z1003,Z4430,Z7773,Z1003⟩,⟨Z1856,Z5222,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z5590 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3596,(R Z6408 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3874,(R Z6708 u64 64),(R (R Z139 u68 68) u75 75)⟩,⟨Z1327,Z4596,Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z5332 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2883 120),Z5720,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z406,Z4204,Z6950,Z406⟩,⟨(R u93 Z1498 93),Z5072,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z5424,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3067 60),(R Z5954 u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z906,(R Z4339 u103 103),Z7544,Z906⟩,⟨Z1731,(R Z5149 u103 103),Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z5516,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,Z6134,Z3352,Z3352⟩⟩,⟨⟨(R u93 Z1076 93),Z4462,(R Z7841 u64 64),(R u93 Z1076 93)⟩,⟨Z1936,Z5240,Z1936,Z1936⟩,⟨(R Z2678 u124 124),Z5612,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3645,(R Z6504 u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z6566 u64 64),(R u65 Z19 65)⟩,⟨Z1146,Z4507,Z1146,Z1146⟩,⟨Z1969,Z5266,Z1969,Z1969⟩,⟨(R Z2758 u56 56),Z5646,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u8 Z262 8),Z4134,(R Z6801 u68 68),(R u8 Z262 8)⟩,⟨Z1382,(R Z4644 u103 103),Z1382,Z1382⟩,⟨Z2204,Z5358,Z2204,Z2204⟩,⟨(R u60 Z2959 60),Z5759,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z538,Z4236,(R Z7030 u64 64),Z538⟩,⟨(R u93 Z1534 93),(R Z5094 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z5448,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3205,(R Z6000 u68 68),Z3205,Z3205⟩⟩,⟨⟨Z967,Z4377,(R Z7702 u92 92),Z967⟩,⟨Z1788,Z5181,Z1788,Z1788⟩,⟨(R u49 Z2531 49),Z5542,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,(R Z6224 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z6606,(R u1 Z37 1)⟩,⟨(R Z1198 u88 88),Z4529,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1999,(R Z5287 u103 103),Z1999,Z1999⟩,⟨Z2779,Z5673,Z2779,Z2779⟩⟩,⟨⟨Z300,Z4155,(R Z6840 u68 68),Z300⟩,⟨Z1424,Z4676,Z1424,Z1424⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5381,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z2998 u124 124),Z5796,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z724,Z4278,(R Z7269 u74 74),Z724⟩,⟨(R u93 Z1581 93),Z5114,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z5471,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,(R Z6036 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u24 Z990 24),Z4414,Z7735,(R u24 Z990 24)⟩,⟨Z1834,Z5208,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z5567,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3555,Z6366,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,Z6676,(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z4563,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2070 120),Z5317,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2828,Z5701,Z2828,Z2828⟩⟩,⟨⟨(R Z352 u103 103),Z4184,(R Z6871 u68 68),(R Z352 u103 103)⟩,⟨(R u93 Z1486 93),Z5058,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z5403,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,(R Z5831 u103 103),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4314,(R Z7500 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5133,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5494,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3323,Z6092,Z3323,Z3323⟩⟩,⟨⟨(R u24 Z1008 24),Z4436,Z7789,(R u24 Z1008 24)⟩,⟨(R u45 Z1873 45),Z5226,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2617 113),Z5596,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3616,Z6418,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3878,(R (R Z6720 u68 68) u92 92),Z194⟩,⟨Z1342,Z4603,Z1342,Z1342⟩,⟨Z2136,Z5338,Z2136,Z2136⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z5726 u103 103),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z465,Z4211,(R Z6958 u64 64),Z465⟩,⟨(R u29 Z1502 29),Z5076,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z5430,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z5962 u68 68) u74 74),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z922,Z4347,(R Z7565 u64 64),Z922⟩,⟨Z1737,Z5156,Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z5522,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3413,Z6146,Z3413,Z3413⟩⟩,⟨⟨(R u93 Z1088 93),Z4467,(R Z7847 u64 64),(R u93 Z1088 93)⟩,⟨Z1943,Z5246,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z5619,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3665,(R Z6520 u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z6572,(R u65 Z23 65)⟩,⟨(R u24 Z1155 24),Z4512,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1973,Z5270,Z1973,Z1973⟩,⟨(R u120 Z2764 120),(R Z5655 u103 103),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z282,Z4138,(R Z6810 u68 68),Z282⟩,⟨(R (R Z1407 u75 75) u92 92),Z4651,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R Z2211 u44 44),(R Z5365 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2978,(R Z5766 u103 103),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4250,(R Z7120 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,Z5100,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z5454,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R Z6012 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z971,Z4384,(R Z7709 u92 92),Z971⟩,⟨(R Z1814 u103 103),Z5192,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),Z5550,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,(R (R Z6252 u75 75) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,Z6614,(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4535,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2003,Z5296,Z2003,Z2003⟩,⟨Z2801,Z5679,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z308 8),Z4162,(R Z6846 u68 68),(R u8 Z308 8)⟩,⟨(R Z1434 u12 12),Z4691,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5385,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u60 Z3006 60),Z5802,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z750,(R Z4284 u103 103),(R Z7312 u75 75),Z750⟩,⟨(R u93 Z1591 93),Z5118,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z5475,Z2435,Z2435⟩,⟨Z3293,(R Z6058 u92 92),Z3293,Z3293⟩⟩,⟨⟨(R u24 Z995 24),Z4420,Z7745,(R u24 Z995 24)⟩,⟨(R Z1843 u44 44),Z5212,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2589 49),Z5575,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3570,Z6378,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,Z6683,(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),Z4582,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5321,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2868 120),Z5710,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4194,(R (R Z6882 u64 64) u68 68),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1490 93),Z5062,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z5411,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3047 u124 124),Z5852,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4322,(R Z7520 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5139,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),Z5502,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3331,Z6114,Z3331,Z3331⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4443,(R Z7807 u64 64),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),Z5230,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z2648 60),(R Z5600 u103 103),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3632,Z6430,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,(R (R Z6730 u64 64) u68 68),(R u65 Z221 65)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4618,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨Z2156,Z5343,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z5732,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4219,(R Z6986 u92 92),Z478⟩,⟨(R u29 Z1506 29),(R Z5080 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z5434,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5968 u68 68) u75 75),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z926,Z4352,Z7609,Z926⟩,⟨Z1755,Z5160,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z5526,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,Z6154,Z3427,Z3427⟩⟩,⟨⟨(R u24 Z1099 24),Z4476,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1949,(R Z5250 u103 103),Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R Z5626 u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3675,(R (R Z6532 u64 64) u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,Z6586,(R u65 Z27 65)⟩,⟨Z1174,Z4518,Z1174,Z1174⟩,⟨Z1983,(R Z5277 u103 103),Z1983,Z1983⟩,⟨(R u120 Z2771 120),Z5661,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z292,Z4143,(R (R Z6829 u68 68) u92 92),Z292⟩,⟨(R (R Z1411 u75 75) u92 92),Z4656,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 Z2217 108),Z5371,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2990,Z5781,Z2990,Z2990⟩⟩,⟨⟨Z671,Z4256,Z7129,Z671⟩,⟨(R u29 Z1557 29),Z5104,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2393 45),Z5458,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3234 u64 64),(R Z6020 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z981,(R Z4391 u103 103),(R Z7721 u92 92),Z981⟩,⟨Z1819,Z5196,Z1819,Z1819⟩,⟨(R u113 Z2555 113),Z5557,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,(R Z6274 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R Z6626 u64 64),(R u1 Z45 1)⟩,⟨(R u24 Z1212 24),Z4547,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2035,Z5302,Z2035,Z2035⟩,⟨(R Z2808 u56 56),(R Z5685 u103 103),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z320,Z4166,(R Z6853 u68 68),Z320⟩,⟨(R u29 Z1472 29),Z4704,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),(R Z5391 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3015,Z5810,Z3015,Z3015⟩⟩,⟨⟨(R u80 Z806 80),Z4295,(R Z7374 u75 75),(R u80 Z806 80)⟩,⟨(R u93 Z1595 93),Z5122,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5481 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u120 Z3304 120),Z6066,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z999,Z4425,Z7761,Z999⟩,⟨(R u108 Z1849 108),Z5216,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2603 113),Z5586,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3585,Z6388,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,Z6696,(R u1 Z104 1)⟩,⟨Z1310,Z4588,Z1310,Z1310⟩,⟨(R u45 Z2096 45),Z5327,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2874 120),Z5716,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4198,Z6899,(R u8 Z366 8)⟩,⟨(R u93 Z1494 93),Z5066,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z5420,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,Z5868,Z3051,Z3051⟩⟩,⟨⟨Z883,Z4328,Z7540,Z883⟩,⟨Z1723,Z5143,Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z5512,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R Z6126 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z1042,Z4448,Z7815,Z1042⟩,⟨Z1924,Z5236,Z1924,Z1924⟩,⟨Z2664,Z5606,Z2664,Z2664⟩,⟨Z3639,Z6444,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,(R Z6739 u68 68),(R u65 Z233 65)⟩,⟨Z1360,(R Z4624 u103 103),Z1360,Z1360⟩,⟨(R u108 Z2164 108),Z5347,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2934 113),Z5738,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4224 u103 103),(R Z7000 u64 64),(R Z483 u12 12)⟩,⟨(R u29 Z1510 29),Z5086,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z5438,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,(R Z5980 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z931,Z4365,(R Z7631 u64 64),Z931⟩,⟨Z1761,(R Z5166 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z5532,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,(R Z6178 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1114,Z4486,Z1114,Z1114⟩,⟨Z1957,Z5256,Z1957,Z1957⟩,⟨Z2743,Z5632,Z2743,Z2743⟩,⟨Z3682,Z6540,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42172 ok42172)
