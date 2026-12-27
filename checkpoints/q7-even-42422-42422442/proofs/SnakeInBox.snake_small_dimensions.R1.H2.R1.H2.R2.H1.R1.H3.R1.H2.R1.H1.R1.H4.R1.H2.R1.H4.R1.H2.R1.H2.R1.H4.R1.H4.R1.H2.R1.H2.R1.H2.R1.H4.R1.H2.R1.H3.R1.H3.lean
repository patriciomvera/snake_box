import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s31930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1071986469458493610) (lf 8560226100085774745656) (lf 57349)) (node (lf 7896026205551489900678) (lf 3277173) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 64325255864357) (lf 1008918477186629660) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629901) (lf 1071953477465128968) (lf 130306960629901) (lf 130306960629901))) (node (node (lf 7305658333200028598407) (lf 16577781975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 122606218043535) (lf 123156242350110) (lf 122606218043535) (lf 122606218043535)) (node (lf 11511025036863824265240) (lf 864791196093300788) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311307530389) (lf 6051207674188580175886) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 112711552868493) (lf 3162391) (lf 112711552868493) (lf 112711552868493)) (node (lf 57728185999397) (lf 864774701002719248) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292335) (lf 828747553117241358) (lf 12819292335) (lf 12819292335)) (node (lf 8265118743802991411352) (lf 129752439291926) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 14161191059) (lf 3178821) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 7379454317788934766616) (lf 1433647) (lf 1433647)) (node (lf 57730333745221) (lf 1071957876786708536) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892547) (lf 118760544075846) (lf 1892547) (lf 1892547)))) (node (node (node (lf 1335435) (lf 16040911023) (lf 8707836094666878156880) (lf 1335435)) (node (lf 84628054252196339615170568) (lf 3539327) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702591025317) (lf 7896107270340352737310) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040845511) (lf 7969930263337716285448) (lf 16040845511) (lf 16040845511))) (node (node (lf 79791760605869320014209030) (lf 135256306679992) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 24741763391493) (lf 123156979802158) (lf 24741763391493) (lf 24741763391493)) (node (lf 101716973658265) (lf 7896107283534492270646) (lf 101716973658265) (lf 101716973658265)) (node (lf 9003002018649834291348) (lf 7231862345302922264590) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 25840603750411) (lf 3440927) (lf 25840603750411) (lf 25840603750411)) (node (lf 128104984289445) (lf 1008898685171728400) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 1098963531162615828) (lf 1630403) (lf 1630403)) (node (lf 1728667) (lf 8707800033984021921814) (lf 1728667) (lf 1728667))) (node (node (lf 86321931657363) (lf 3391821) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015240155279) (lf 6715425574329711493144) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668906183) (lf 1108013062084804712) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 135255903092846) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 9463472261) (lf 13651122103080490516530) (lf 9463472261) (lf 9463472261)) (node (lf 7969822186296669536392) (lf 105563317362712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 65424767508503) (lf 963875884648546344) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432081) (lf 91268860657676) (lf 14027432081) (lf 14027432081))) (node (node (lf 7379454317793297612932) (lf 3227907) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8412526040113757855906) (lf 123158390030390) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548459) (lf 1008923977697640520) (lf 1548459) (lf 1548459)) (node (lf 118211661586583) (lf 108861583835156) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 10671480967) (lf 3375405) (lf 10671480967) (lf 10671480967)) (node (lf 3154468875) (lf 918839886764146704) (lf 3154468875) (lf 3154468875)) (node (lf 8412634141899923931268) (lf 13153894427) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810589) (lf 130852890460196) (lf 1810589) (lf 1810589))) (node (node (lf 7822230218758660702340) (lf 3211609) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526737) (lf 7822320290746845429784) (lf 97318524526737) (lf 97318524526737)) (node (lf 8560262138234951729288) (lf 7231799291609604079624) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 8560172045895129923620) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 1543626759) (lf 16443662517) (lf 1543626759) (lf 1543626759)) (node (lf 85837127663780156267462668) (lf 954848888547205148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 100617327796375) (lf 7896107278036934131756) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309182611) (lf 6789149493632830849036) (lf 16309182611) (lf 16309182611))) (node (node (lf 42334217707533) (lf 3244301) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617059360903) (lf 123158725681224) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 1107970729612066824) (lf 12685058221) (lf 12685058221)) (node (lf 1549287205854838808) (lf 7674674278363839266836) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 97316511015049) (lf 3408183) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390292645) (lf 864776900562878488) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503777927) (lf 882795697320525860) (lf 15503777927) (lf 15503777927)) (node (lf 123709958095056) (lf 16510222454) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 100615985504407) (lf 3178857) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 7379472334386467536924) (lf 3557187603) (lf 3557187603)) (node (lf 100344237589254090412032012) (lf 134149546344456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 7674728331454972461094) (lf 15503777959) (lf 15503777959))))) (node (node (node (node (lf 155659) (lf 7315693613) (lf 8560181070686570725444) (lf 155659)) (node (lf 31337759301653) (lf 3277175) (lf 31337759301653) (lf 31337759301653)) (node (lf 93089501971846011145191444) (lf 1008898686111252510) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 8560117987306438590472) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 40133315338247) (lf 1112522164304265398) (lf 40133315338247) (lf 40133315338247)) (node (lf 999903581552459918) (lf 900812289283219496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717107974313) (lf 123158188687412) (lf 101717107974313) (lf 101717107974313)) (node (lf 121510599237781) (lf 11812323342) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 6346382602072256233604) (lf 3375385) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318121824421) (lf 7895891089861657165840) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171377) (lf 1071941932995690510) (lf 106115557171377) (lf 106115557171377)) (node (lf 778315) (lf 6789140491931134230550) (lf 778315) (lf 778315))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026049777679) (lf 6641602569237720039448) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852041) (lf 1044942876092203076) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925283) (lf 135253218738246) (lf 1925283) (lf 1925283)))) (node (node (node (lf 7158066364012550996100) (lf 7449976913) (lf 8707908156658962727000) (lf 7158066364012550996100)) (node (lf 101715094462613) (lf 900827137522073616) (lf 101715094462613) (lf 101715094462613)) (node (lf 134702322458773) (lf 1008900885805629480) (lf 134702322458773) (lf 134702322458773)) (node (lf 999913480043151502) (lf 8707908112678497615880) (lf 999913480043151502) (lf 999913480043151502))) (node (node (lf 110511187370119) (lf 134155989614776) (lf 110511187370119) (lf 110511187370119)) (node (lf 88255274378863047984037892) (lf 900818886352986164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953526441) (lf 1008923976489680950) (lf 12953526441) (lf 12953526441)) (node (lf 48934106488855) (lf 792724803412082702) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 87420906365067) (lf 3178789) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716705222793) (lf 7895990169053459496976) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734412161093) (lf 882790749182656534) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 8781695096670051434518) (lf 6241820749) (lf 6241820749))) (node (node (lf 117108525670547) (lf 3539277) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015105872015) (lf 7822230218754297856024) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035269) (lf 8707502788712033533960) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 7231871364596804927524) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 10000375941) (lf 16577880275) (lf 10000375941) (lf 10000375941)) (node (lf 237595) (lf 954852741401444376) (lf 237595) (lf 237595)) (node (lf 93694038668630720082395158) (lf 1008916278968647720) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 114358605185036) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 1368103) (lf 116561118134307) (lf 1368103) (lf 1368103)) (node (lf 1564827) (lf 698139315229851656) (lf 1564827) (lf 1564827)) (node (lf 8191327264458147414166) (lf 129752305074196) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1187857) (lf 3506477) (lf 1187857) (lf 1187857)) (node (lf 11745452171) (lf 7896107262643771342864) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 13959913552) (lf 56630687899719) (lf 56630687899719)) (node (lf 778271) (lf 101166210285606) (lf 778271) (lf 778271))) (node (node (lf 30238247673875) (lf 3359067) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766697) (lf 1008918476918194200) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679563) (lf 8707538817509052563464) (lf 1679563) (lf 1679563)) (node (lf 7449927719) (lf 8560262117887677497380) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 4764917767) (lf 2007221) (lf 4764917767) (lf 4764917767)) (node (lf 990878240020267148) (lf 123156242333724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 135801968320663) (lf 7379508373079091216430) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 1071953477733564428) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 81000834017446539126980612) (lf 3375377) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707362447522) (lf 963886874261880867) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548461) (lf 96767426265100) (lf 1548461) (lf 1548461)) (node (lf 119311441764505) (lf 8707800032884510294036) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 114908697043081) (lf 3178809) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318390243469) (lf 1008892088638734360) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964805) (lf 1071946881670430756) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 118759604551736) (lf 942181) (lf 942181))) (node (node (lf 118209782161559) (lf 3342697) (lf 118209782161559) (lf 118209782161559)) (node (lf 16308936883) (lf 1008900885000323100) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 6789140484234552836104) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 8781695105466144456742) (lf 15638257865) (lf 15638257865))))) (node (node (node (node (lf 1204357) (lf 15906676941) (lf 8707800059272789360708) (lf 1204357)) (node (lf 48932092846103) (lf 3219847) (lf 48932092846103) (lf 48932092846103)) (node (lf 93091568025198314593222676) (lf 1008905283181117470) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14966988999) (lf 7969876220142187741192) (lf 14966988999) (lf 14966988999))) (node (node (lf 22541666230281) (lf 16577798361) (lf 22541666230281) (lf 22541666230281)) (node (lf 352291) (lf 123156577148968) (lf 352291) (lf 352291)) (node (lf 106115288719513) (lf 1008916279773954100) (lf 106115288719513) (lf 106115288719513)) (node (lf 134705007206597) (lf 118756785979406) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 7527046286980775231620) (lf 3375389) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716705222823) (lf 7379400270195359711248) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115624304816) (lf 738675560972320788) (lf 106115624304816) (lf 106115624304816)) (node (lf 1827037) (lf 9076536757075279380502) (lf 1827037) (lf 1827037))) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142328850567594852366) (lf 1008900884731887640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 99135164195684672269221896) (lf 972886381565771846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 135253889826896) (lf 1876069) (lf 1876069)))) (node (node (node (lf 2483101701) (lf 893033) (lf 9003074085033454960744) (lf 2483101701)) (node (lf 119309428007063) (lf 123158389719056) (lf 119309428007063) (lf 119309428007063)) (node (lf 9002839869819446395028) (lf 7379508369780556333096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978770662473870) (lf 6051198665889813790732) (lf 1071978770662473870) (lf 1071978770662473870))) (node (node (lf 110511187370117) (lf 15839494332) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119098552453) (lf 123158390014004) (lf 95119098552453) (lf 95119098552453)) (node (lf 499763) (lf 123158725656648) (lf 499763) (lf 499763)) (node (lf 103366625961301253300994070) (lf 8707908115977032499214) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 96216999387271) (lf 3326245) (lf 96216999387271) (lf 96216999387271)) (node (lf 8560118009301034123428) (lf 7822230214356251344912) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 1098963531296833558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 11812503588) (lf 15101305037) (lf 15101305037))) (node (node (lf 99516071190661) (lf 3424597) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010555477762724118670) (lf 7822239225953552613400) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 7231790284410349322248) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 828759099465728036) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 13221666949) (lf 2007157) (lf 13221666949) (lf 13221666949)) (node (lf 1302683) (lf 123158389784600) (lf 1302683) (lf 1302683)) (node (lf 93696104730989123407757334) (lf 1008901985585709100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229187940496) (lf 134149814779916) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 88859811120682653817520134) (lf 15033958435) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 855787295240175770) (lf 747682759421771784) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798001593970114710) (lf 792723704303091732) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 44531361882121) (lf 3457327) (lf 44531361882121) (lf 44531361882121)) (node (lf 24741897609229) (lf 7896161305839299887120) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 15838961772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1827031) (lf 135251071254566) (lf 1827031) (lf 1827031))) (node (node (lf 30238650327059) (lf 3539291) (lf 30238650327059) (lf 30238650327059)) (node (lf 7084346957107568115856) (lf 6346391615862070296604) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1679437) (lf 101164197019656) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 9076843009546522525732) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 11208302727) (lf 16443416757) (lf 11208302727) (lf 11208302727)) (node (lf 1302559) (lf 819741998096760862) (lf 1302559) (lf 1302559)) (node (lf 9076626847213796245654) (lf 1008906383766503470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 8560117989505461846028) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 95118293049483) (lf 3490065) (lf 95118293049483) (lf 95118293049483)) (node (lf 1384489) (lf 123159530987604) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 1044920335097200652) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 91269531746326) (lf 14564384921) (lf 14564384921))) (node (node (lf 936828446616682632) (lf 3359035) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 130304007577741) (lf 7379409281792660979736) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 972868789379727398) (lf 57729796874311) (lf 57729796874311)) (node (lf 106994141370981130044981282) (lf 108864805060676) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 100615985488007) (lf 3408241) (lf 100615985488007) (lf 100615985488007)) (node (lf 8929043885775664726162) (lf 7379517370382741323804) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 792724803009429512) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 1071957878195994680) (lf 1049465172316979368) (lf 1049465172316979368))))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 8560226107782356140102) (lf 1204359)) (node (lf 48932092846089) (lf 3408255) (lf 48932092846089) (lf 48932092846089)) (node (lf 134702322573461) (lf 900825489194156062) (lf 134702322573461) (lf 134702322573461)) (node (lf 14966988943) (lf 7969885227341442498568) (lf 14966988943) (lf 14966988943))) (node (node (lf 79790579942186610048679940) (lf 16443580601) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400995) (lf 123156845584428) (lf 1400995) (lf 1400995)) (node (lf 12416639129) (lf 900825490804768822) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 135249460641806) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 25839664226315) (lf 3490077) (lf 25839664226315) (lf 25839664226315)) (node (lf 128105521160359) (lf 7895918111459421437968) (lf 128105521160359) (lf 128105521160359)) (node (lf 581699) (lf 882790749048438804) (lf 581699) (lf 581699)) (node (lf 1827027) (lf 8560172038198548529174) (lf 1827027) (lf 1827027))) (node (node (lf 46732801122309) (lf 3375433) (lf 46732801122309) (lf 46732801122309)) (node (lf 131403519221931) (lf 7527055291976643887128) (lf 131403519221931) (lf 131403519221931)) (node (lf 110514274869385) (lf 1044953871208480856) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 135254426697816) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 4630618117) (lf 1657385143260479568) (lf 4630618117) (lf 4630618117)) (node (lf 119309428007049) (lf 810737553325326360) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772796967) (lf 7379517376979811090472) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 8559955859918876213260) (lf 5436416017) (lf 5436416017))) (node (node (lf 110512261243017) (lf 3162371) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413499013) (lf 963877534855512118) (lf 99517413499013) (lf 99517413499013)) (node (lf 417835) (lf 123159530963028) (lf 417835) (lf 417835)) (node (lf 119311441748119) (lf 91269397528596) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 96217938911371) (lf 3260711) (lf 96217938911371) (lf 96217938911371)) (node (lf 1400875) (lf 7527091316375616405520) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 1441819) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810645) (lf 114360215797796) (lf 1810645) (lf 1810645))) (node (node (lf 117110136348821) (lf 3408215) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 918839887301017624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906121) (lf 8707529810309797806088) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 8560118002699601379364) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 1006706695) (lf 13724904574675183108148) (lf 1006706695) (lf 1006706695)) (node (lf 10478020865789331144716) (lf 900809546141335580) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015777091751) (lf 900825490133680172) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 7231862344203410636812) (lf 16309199059) (lf 16309199059))) (node (node (lf 1155085) (lf 3260681) (lf 1155085) (lf 1155085)) (node (lf 127005338443943) (lf 918844280247222339) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559221) (lf 972862740790706184) (lf 12953559221) (lf 12953559221)) (node (lf 48934106505241) (lf 792724803814735892) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 1225023080250834952) (lf 3424565) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11068532865973856059428) (lf 6198808653873847435288) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490512007) (lf 16510050422) (lf 13490512007) (lf 13490512007)) (node (lf 123709890961617) (lf 13960085584) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 87421443301523) (lf 3260771) (lf 87421443301523) (lf 87421443301523)) (node (lf 864788446912512144) (lf 6420241642551826022428) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 59928820162629) (lf 118756383326216) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 7674674288259443916838) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 13355835527) (lf 7986667575) (lf 13355835527) (lf 13355835527)) (node (lf 10551960982613777399830) (lf 954852741804097566) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 31339772813353) (lf 1008916279371300910) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726246480931749908) (lf 8707836057283482812428) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 95117487743109) (lf 3490067) (lf 95117487743109) (lf 95117487743109)) (node (lf 31338833174537) (lf 5829855753602429288464) (lf 31338833174537) (lf 31338833174537)) (node (lf 516127) (lf 698139315632504846) (lf 516127) (lf 516127)) (node (lf 14564368537) (lf 108861718052886) (lf 14564368537) (lf 14564368537))) (node (node (lf 1543675923) (lf 3506491) (lf 1543675923) (lf 1543675923)) (node (lf 8707655931444491223180) (lf 1008893188150378520) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 130853695766555) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 129755526299716) (lf 1876163) (lf 1876163))) (node (node (lf 6715326495144419672198) (lf 3424627) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 123158188490780) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323533) (lf 8707610875103090622472) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 1071984266475061352) (lf 16040960235) (lf 16040960235)))))) (node (node (node (node (node (lf 155653) (lf 1941613) (lf 8707800052675719594040) (lf 155653)) (node (lf 7896026205551422750854) (lf 3309941) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 64325255864341) (lf 1008922875233206300) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 7231952413996934955016) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 1122313) (lf 16577781943) (lf 1122313) (lf 1122313)) (node (lf 855771350710796430) (lf 123155906060318) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1405154423445192728) (lf 1008906384169156660) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 134704470319301) (lf 792716007318929422) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 95118293049477) (lf 3211543) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112224777) (lf 7379382255796850196496) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292319) (lf 882790748645785614) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 130851950936086) (lf 778333) (lf 778333))) (node (node (lf 12013723795) (lf 3195205) (lf 12013723795) (lf 12013723795)) (node (lf 25841409253391) (lf 7527028270378879615000) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166948361) (lf 891820488761327684) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892515) (lf 127556637229126) (lf 1892515) (lf 1892515)))) (node (node (node (lf 1597579) (lf 131407344877742) (lf 8707908152260916215888) (lf 1597579)) (node (lf 10330573028832560988168) (lf 810737552788455440) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 134702591025301) (lf 1008918477320847390) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966907023) (lf 8560226073697495678984) (lf 14966907023) (lf 14966907023))) (node (node (lf 79791760605869320014209028) (lf 135256306548920) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 29140078338053) (lf 123158389964846) (lf 29140078338053) (lf 29140078338053)) (node (lf 12416622761) (lf 1008916279908171830) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 7305649321597894688782) (lf 1761367) (lf 1761367))) (node (node (lf 25840603750407) (lf 3473695) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716168319113) (lf 7379472327789397770256) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663171) (lf 1107970730417373204) (lf 1663171) (lf 1663171)) (node (lf 1663131) (lf 8781587010278994346006) (lf 1663131) (lf 1663131))) (node (node (lf 99516071190675) (lf 3440973) (lf 99516071190675) (lf 99516071190675)) (node (lf 131404458762415) (lf 864790094702608408) (lf 131404458762415) (lf 131404458762415)) (node (lf 119310502125705) (lf 1108016360619688046) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 135256305746036) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 10000343173) (lf 16577896691) (lf 10000343173) (lf 10000343173)) (node (lf 972878684850667656) (lf 900809545872900120) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 65424633258023) (lf 123158188589096) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206729) (lf 11812306956) (lf 15101206729) (lf 15101206729))) (node (node (lf 7379454317793767399558) (lf 3260675) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8412490009117514285188) (lf 109964048269379) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548443) (lf 1008922878454431820) (lf 1548443) (lf 1548443)) (node (lf 135804116164759) (lf 114359142055956) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 11745222791) (lf 3391789) (lf 11745222791) (lf 11745222791)) (node (lf 11745468587) (lf 963875883037933584) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 13154607172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826911) (lf 134151425392676) (lf 1826911) (lf 1826911))) (node (node (lf 7822230220957683957892) (lf 3277145) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 7896107267041817853976) (lf 106114751783081) (lf 106114751783081)) (node (lf 8560262142083443769480) (lf 7305586267904576503816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 8781532974780047196196) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 2617368583) (lf 16443662549) (lf 2617368583) (lf 2617368583)) (node (lf 103914386137229) (lf 963856087935901724) (lf 103914386137229) (lf 103914386137229)) (node (lf 135801968418983) (lf 1008918478260371500) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929188018558074372242) (lf 828759097855115276) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 24740957888517) (lf 3162383) (lf 24740957888517) (lf 24740957888517)) (node (lf 127005875364007) (lf 963882476215304259) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058205) (lf 698139315498287116) (lf 12685058205) (lf 12685058205)) (node (lf 1549287205720621080) (lf 7674737328758622568468) (lf 1549287205720621080) (lf 1549287205720621080))) (node (node (lf 114908697059465) (lf 3424567) (lf 114908697059465) (lf 114908697059465)) (node (lf 130304007577771) (lf 7379400274593406222360) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 891802896575283236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958062288) (lf 107764488110136) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 118208171548823) (lf 3211625) (lf 118208171548823) (lf 118208171548823)) (node (lf 7717953587) (lf 7527046286976412385308) (lf 7717953587) (lf 7717953587)) (node (lf 100344827885064449117683724) (lf 135249057988616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 8707800042780114944038) (lf 1908841) (lf 1908841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7315497005) (lf 8707755023276515573828) (lf 77978150488493595035746308)) (node (lf 48929945346069) (lf 3309943) (lf 48929945346069) (lf 48929945346069)) (node (lf 93091568025198314593337380) (lf 1008900885134540830) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027415751) (lf 8707691939896383438856) (lf 14027415751) (lf 14027415751))) (node (node (lf 40133852209159) (lf 16577896681) (lf 40133852209159) (lf 40133852209159)) (node (lf 8191210140077751713934) (lf 900827139132686376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107974297) (lf 7527172400960118521908) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704738771141) (lf 107761669537806) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 7526974222789667537028) (lf 3408153) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716168335525) (lf 1008889889078575120) (lf 101716168335525) (lf 101716168335525)) (node (lf 869299194305118384) (lf 1098963530759962638) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 680011) (lf 7231862349700968775702) (lf 680011) (lf 680011))) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 11142112669538808283150) (lf 864785696656031768) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729796874249) (lf 1071964473856475204) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 127557308317776) (lf 1990851) (lf 1990851)))) (node (node (node (lf 1089541) (lf 909417) (lf 8781713147352444665944) (lf 1089541)) (node (lf 119307280507029) (lf 954852740864573456) (lf 119307280507029) (lf 119307280507029)) (node (lf 6936804533563976614036) (lf 7895990182247599030312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071971074081079438) (lf 8781713103371979554824) (lf 1071971074081079438) (lf 1071971074081079438))) (node (node (lf 84122371432581) (lf 16376496348) (lf 84122371432581) (lf 84122371432581)) (node (lf 88255274414891845003001860) (lf 963869282075697204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953526425) (lf 918844288031883336) (lf 12953526425) (lf 12953526425)) (node (lf 65426915254295) (lf 1107982274886811662) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 96216999387275) (lf 3195173) (lf 96216999387275) (lf 96216999387275)) (node (lf 128105521225897) (lf 1008901983706660880) (lf 128105521225897) (lf 128105521225897)) (node (lf 55531042086981) (lf 972862741730230294) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820701) (lf 9076843001849941131286) (lf 6241820701) (lf 6241820701))) (node (node (lf 86321931657349) (lf 3244369) (lf 86321931657349) (lf 86321931657349)) (node (lf 131404458746023) (lf 7896017195049270280216) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455598217) (lf 81372987424776) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 8560036937906308562980) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 11074117765) (lf 16577880243) (lf 11074117765) (lf 11074117765)) (node (lf 253979) (lf 954846689523949592) (lf 253979) (lf 253979)) (node (lf 93696104730989123407855654) (lf 1008918477991936040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912724066449) (lf 127552744914956) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 5033287691) (lf 3326211) (lf 5033287691) (lf 5033287691)) (node (lf 30239724216359) (lf 116561118781524) (lf 30239724216359) (lf 30239724216359)) (node (lf 1466539) (lf 698140414741495816) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571222) (lf 130851816718356) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9346855575561) (lf 3522861) (lf 9346855575561) (lf 9346855575561)) (node (lf 15772016811) (lf 1008916277358034960) (lf 15772016811) (lf 15772016811)) (node (lf 47833655336967) (lf 14496235547) (lf 47833655336967) (lf 47833655336967)) (node (lf 15101321431) (lf 107763280150566) (lf 15101321431) (lf 15101321431))) (node (node (lf 30238650343447) (lf 3391835) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318390276241) (lf 7896161310237346398232) (lf 97318390276241) (lf 97318390276241)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 8707836070477622345764) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 4765048839) (lf 16443547829) (lf 4765048839) (lf 4765048839)) (node (lf 990895282651873428) (lf 123155771842588) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7010591510958326464662) (lf 1008905284254859310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 1098975075497836556) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 86321394720907) (lf 3408145) (lf 86321394720907) (lf 86321394720907)) (node (lf 8486285992611741450374) (lf 963886879429279828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548445) (lf 828747552983023628) (lf 1548445) (lf 1548445)) (node (lf 15101272279) (lf 8707836061681529323540) (lf 15101272279) (lf 15101272279))) (node (node (lf 114910844559501) (lf 3211577) (lf 114910844559501) (lf 114910844559501)) (node (lf 130304007577765) (lf 6198817661073102192664) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 828753601303609382) (lf 57729259987013) (lf 57729259987013)) (node (lf 827427) (lf 127555697705016) (lf 827427) (lf 827427))) (node (node (lf 100615985488019) (lf 3359083) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 1008901984511967260) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 8560027915313891016712) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257833) (lf 891813893100847160) (lf 15638257833) (lf 15638257833))))) (node (node (node (node (lf 1335429) (lf 15906676909) (lf 8707836088069808390212) (lf 1335429)) (node (lf 31337759285257) (lf 3416479) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973740197) (lf 864791194616905758) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730823) (lf 8560172030501967134728) (lf 16040730823) (lf 16040730823))) (node (node (lf 40133852274697) (lf 16577798329) (lf 40133852274697) (lf 40133852274697)) (node (lf 417827) (lf 123158389915688) (lf 417827) (lf 417827)) (node (lf 12953526455) (lf 1008918478797242420) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 127552879132686) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 7527046286980976582788) (lf 3391773) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318121824393) (lf 7822122127965194256400) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115624272048) (lf 747682760227078164) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810643) (lf 7305739397988488773654) (lf 1810643) (lf 1810643))) (node (node (lf 46731190542357) (lf 3260743) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142328850567594819598) (lf 6641611576436974796824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912455614661) (lf 1044943975603830854) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 127557845188696) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 4630585349) (lf 7315726417) (lf 4630585349) (lf 4630585349)) (node (lf 101715094446217) (lf 734172511369134104) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857884217955877012) (lf 7822230227550390878248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712209) (lf 6124985642184786214924) (lf 1712209) (lf 1712209))) (node (node (lf 92919001391241) (lf 134156258083004) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692598437) (lf 105565330628662) (lf 125905692598437) (lf 125905692598437)) (node (lf 499755) (lf 963882483328925772) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151126) (lf 82473304375316) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 96217938927759) (lf 3162407) (lf 96217938927759) (lf 96217938927759)) (node (lf 8560118005452542083208) (lf 7896017190651223769104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115943859833552900) (lf 1107970730551590934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843421) (lf 101166076067876) (lf 1843421) (lf 1843421))) (node (node (lf 117108257235077) (lf 3473749) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 7896026202248525037592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668971721) (lf 7305577260705321746440) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 882802294994272292) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 13221798021) (lf 1675403390463279188) (lf 13221798021) (lf 13221798021)) (node (lf 1269907) (lf 711654507528044572) (lf 1269907) (lf 1269907)) (node (lf 93696104730988573316399126) (lf 1008905284120641580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 135249326424076) (lf 1728595) (lf 1728595))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 88859811120685952352403462) (lf 15033958563) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094074925) (lf 828747552714588168) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 6789140490831622602772) (lf 1777753) (lf 1777753))) (node (node (lf 1224988445433233416) (lf 3506479) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 59926403964965) (lf 1008922874427899920) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736550504384708614) (lf 15973179502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 14967038111) (lf 12349472824) (lf 14967038111) (lf 14967038111))) (node (node (lf 47832447049751) (lf 3318163) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446912544936) (lf 1008893188418813980) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 59928551710789) (lf 107761266884616) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 828759099599945766) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 13355786375) (lf 2023543) (lf 13355786375) (lf 13355786375)) (node (lf 34636696838159) (lf 105563720015902) (lf 34636696838159) (lf 34636696838159)) (node (lf 9076653869361651826838) (lf 900825490267897902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 8707691942095406694412) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 112710479093899) (lf 3522833) (lf 112710479093899) (lf 112710479093899)) (node (lf 31338833174565) (lf 123159664312387) (lf 31338833174565) (lf 31338833174565)) (node (lf 516151) (lf 1071941932861472780) (lf 516151) (lf 516151)) (node (lf 15101272277) (lf 11812388886) (lf 15101272277) (lf 15101272277))) (node (node (lf 936845489248256140) (lf 3391803) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 130303739076749) (lf 7526983234382605828120) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 1044926383417786406) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 114362363281476) (lf 1892581) (lf 1892581))) (node (node (lf 118208171532423) (lf 3457393) (lf 118208171532423) (lf 118208171532423)) (node (lf 1482805) (lf 1008906382558543900) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 6789149491433807593480) (lf 121510062301381) (lf 121510062301381)) (node (lf 1925227) (lf 936856486444400708) (lf 1925227) (lf 1925227))))) (node (node (node (node (lf 1335431) (lf 909415) (lf 8707800060372300988486) (lf 1335431)) (node (lf 10330428896601853558792) (lf 3441023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447589) (lf 963875883977457694) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730767) (lf 8560181037701221892104) (lf 16040730767) (lf 16040730767))) (node (node (lf 79791760533807327459983364) (lf 16443449529) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466531) (lf 123158389948460) (lf 1466531) (lf 1466531)) (node (lf 106115288703145) (lf 963875885588070454) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002018649834406036) (lf 6125057700878335901710) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 17043571204103) (lf 3522845) (lf 17043571204103) (lf 17043571204103)) (node (lf 128104447402121) (lf 1008893187613507600) (lf 128104447402121) (lf 128104447402121)) (node (lf 614467) (lf 972862741596012564) (lf 614467) (lf 614467)) (node (lf 1827019) (lf 8707745990788493377558) (lf 1827019) (lf 1827019))) (node (node (lf 83418980840616371656237074) (lf 3408201) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 105015240155303) (lf 7822203197156533583896) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311039013063) (lf 1071975468972752984) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693637) (lf 129757942218856) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 2483200005) (lf 1990771) (lf 2483200005) (lf 2483200005)) (node (lf 828746454143238280) (lf 810731500307120152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638441930791) (lf 7896026211044618059816) (lf 34638441930791) (lf 34638441930791)) (node (lf 1513254010118275088) (lf 8781316788803793485836) (lf 1513254010118275088) (lf 1513254010118275088))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229502117) (lf 123157516566563) (lf 125906229502117) (lf 125906229502117)) (node (lf 11584834534455200006170) (lf 123159665180758) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 122610110881991) (lf 11812372500) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 10671480971) (lf 3309863) (lf 10671480971) (lf 10671480971)) (node (lf 3154485291) (lf 7896026197850478526480) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 1441947) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 118758262374436) (lf 14832803997) (lf 14832803997))) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959233624260750) (lf 954868684320047128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769540) (lf 9002677715489687502856) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 8781478931584518651940) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1543577607) (lf 13724904574675183108148) (lf 1543577607) (lf 1543577607)) (node (lf 10478164980977407000588) (lf 900805692213452828) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107859607) (lf 963875884916981804) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 8560027917512914272268) (lf 14295916691) (lf 14295916691))) (node (node (lf 24740957888523) (lf 3293449) (lf 24740957888523) (lf 24740957888523)) (node (lf 100616656707719) (lf 918844288233209928) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559213) (lf 1044920334828765192) (lf 12953559213) (lf 12953559213)) (node (lf 48933972287513) (lf 8781397857995132813332) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 79724190736521) (lf 3473717) (lf 79724190736521) (lf 79724190736521)) (node (lf 11068532857727317475340) (lf 6346382606463792283672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127008023060679) (lf 747687708499165220) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 14496956504) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 100615582834835) (lf 3309923) (lf 100615582834835) (lf 100615582834835)) (node (lf 864788446778294416) (lf 6641602571436743295004) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535388872717) (lf 127552476479496) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 8560118003799113007142) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 11208417415) (lf 13798700558169410289718) (lf 11208417415) (lf 11208417415)) (node (lf 10551960982613777399822) (lf 954849988058832926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 31339772813337) (lf 1008918478394589230) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400518164) (lf 9002983962463372509196) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 112709673787525) (lf 3178773) (lf 112709673787525) (lf 112709673787525)) (node (lf 57728185999399) (lf 6346364587667236257808) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575607) (lf 10403037198) (lf 12953575607) (lf 12953575607)) (node (lf 15101272265) (lf 114359276273686) (lf 15101272265) (lf 15101272265))) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486540) (lf 6420223625954293252120) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852101) (lf 882806692436803640) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876131) (lf 134153572876356) (lf 1876131) (lf 1876131))) (node (node (lf 7895918115861830975622) (lf 3539315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 64324987412517) (lf 7527172387765978988572) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960629957) (lf 8781397851398063046664) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 7674728341350577111096) (lf 15906726091) (lf 15906726091)))))) (node (node (node (node (node (lf 286727) (lf 7315742797) (lf 7674737355146901635140) (lf 286727)) (node (lf 1253401) (lf 3342709) (lf 1253401) (lf 1253401)) (node (lf 64325524299813) (lf 1008923974744850460) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117504253868195217548) (lf 7305739390291907379208) (lf 8117504253868195217548) (lf 8117504253868195217548))) (node (node (lf 13745036271623) (lf 16577650871) (lf 13745036271623) (lf 13745036271623)) (node (lf 999886538786652302) (lf 123158389833758) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1405154423310975000) (lf 900825490670551092) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 117112149942421) (lf 90169483231246) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 112710479093893) (lf 3277079) (lf 112710479093893) (lf 112710479093893)) (node (lf 57728185999369) (lf 7526956208386795044880) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819226783) (lf 972862741193359374) (lf 12819226783) (lf 12819226783)) (node (lf 761939) (lf 135249997512726) (lf 761939) (lf 761939))) (node (node (lf 14161207443) (lf 3227973) (lf 14161207443) (lf 14161207443)) (node (lf 34637770711055) (lf 1008898685708599320) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259970569) (lf 972885277557686299) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 129755660517446) (lf 1990891) (lf 1990891)))) (node (node (node (lf 1335443) (lf 7449976937) (lf 8781713142954398154832) (lf 1335443)) (node (lf 10330573028832560971784) (lf 105562780491792) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 103915996881045) (lf 7896161313535881281566) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040648847) (lf 8707800026287440527368) (lf 16040648847) (lf 16040648847))) (node (node (lf 84122371432583) (lf 1108019664322756792) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528894341157) (lf 105565196410932) (lf 55528894341157) (lf 55528894341157)) (node (lf 12416622745) (lf 1008918478931460150) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 8560027918612425900046) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 9961448974183116652550) (lf 3490079) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 128105521160357) (lf 7895981161854204739600) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728707) (lf 10403102742) (lf 1728707) (lf 1728707)) (node (lf 999920077649821850) (lf 9076734915458884042774) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 117108257235091) (lf 3457357) (lf 117108257235091) (lf 117108257235091)) (node (lf 131403519221903) (lf 7379508360984463310872) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 5460866824533992112136) (lf 128106595147913) (lf 128106595147913)) (node (lf 107598678076773038304034852) (lf 792724804888477732) (lf 107598678076773038304034852) (lf 107598678076773038304034852)))) (node (node (node (lf 11074084997) (lf 16443662547) (lf 11074084997) (lf 11074084997)) (node (lf 972878684850651272) (lf 900803493190197272) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 65424633258007) (lf 7527172394363048755240) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027399313) (lf 101164465455116) (lf 14027399313) (lf 14027399313))) (node (node (lf 7379454317793767399556) (lf 3285391) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8412526037914533249156) (lf 109964250579016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564851) (lf 698134917183275016) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 118757188632596) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11745353871) (lf 3440941) (lf 11745353871) (lf 11745353871)) (node (lf 11611234443) (lf 123158188392464) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 13288128539) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778327) (lf 135250937036836) (lf 778327) (lf 778327))) (node (node (lf 7822230220957885309060) (lf 3293529) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318524493969) (lf 1008916277894905880) (lf 97318524493969) (lf 97318524493969)) (node (lf 8560262142083443753096) (lf 7674521149379438624776) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986864231) (lf 9076680879959936892964) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 4764852231) (lf 2007269) (lf 4764852231) (lf 4764852231)) (node (lf 121506572181645) (lf 963856087936163868) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015642742935) (lf 1008922876306948140) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1044931879969292300) (lf 1744981) (lf 1744981))) (node (node (lf 42334217805837) (lf 3211535) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005338427527) (lf 123158993141827) (lf 127005338427527) (lf 127005338427527)) (node (lf 1548469) (lf 10403020812) (lf 1548469) (lf 1548469)) (node (lf 123709622509781) (lf 8560181044298291658772) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 114910844559503) (lf 3473719) (lf 114910844559503) (lf 114910844559503)) (node (lf 130303739125901) (lf 7526974227183351070744) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 972867689868099620) (lf 1646665) (lf 1646665)) (node (lf 123709823844560) (lf 108863999754296) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 100615582834823) (lf 3260777) (lf 100615582834823) (lf 100615582834823)) (node (lf 12282405043) (lf 7822194192156302082076) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 6125057697579801018376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047028777) (lf 8707836071577133973542) (lf 7047028777) (lf 7047028777))))) (node (node (node (node (lf 1106053) (lf 15906726093) (lf 7969930296323065118788) (lf 1106053)) (node (lf 31337759301641) (lf 3449251) (lf 31337759301641) (lf 31337759301641)) (node (lf 93091568025198314593337364) (lf 1008901984646184990) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730827) (lf 7305793433487435923464) (lf 16040730827) (lf 16040730827))) (node (node (lf 13745036271621) (lf 16577896665) (lf 13745036271621) (lf 13745036271621)) (node (lf 303139) (lf 123156576927779) (lf 303139) (lf 303139)) (node (lf 12416639157) (lf 7822320306140008218676) (lf 12416639157) (lf 12416639157)) (node (lf 119311307415701) (lf 108861181181966) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 7527046280383705464964) (lf 3424537) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92919941079177) (lf 6346382602065745772560) (lf 92919941079177) (lf 92919941079177)) (node (lf 869299194305118384) (lf 698140415546802196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 614427) (lf 8560027923010472411158) (lf 614427) (lf 614427))) (node (node (lf 46731190509587) (lf 3162439) (lf 46731190509587) (lf 46731190509587)) (node (lf 11142328850567594852390) (lf 7527046284777389129752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57730333745161) (lf 1098986071620747332) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990819) (lf 129756331606096) (lf 1990819) (lf 1990819)))) (node (node (node (lf 872488965) (lf 7449944145) (lf 9003074076237361938520) (lf 872488965)) (node (lf 101715094462601) (lf 123156242235408) (lf 101715094462601) (lf 101715094462601)) (node (lf 9002857885867424759972) (lf 1008901985317273640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978771065159822) (lf 9003074032256896827400) (lf 1071978771065159822) (lf 1071978771065159822))) (node (node (lf 110510650499205) (lf 16376496316) (lf 110510650499205) (lf 110510650499205)) (node (lf 88255274414894044026257412) (lf 123157383241780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12416524441) (lf 954873085050912840) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 8707800029585975410702) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 9731956875) (lf 3260709) (lf 9731956875) (lf 9731956875)) (node (lf 128104984289417) (lf 7379508356586416799760) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926090784102505085681668) (lf 1044920335768289302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 9003083047152732979222) (lf 6241755165) (lf 6241755165))) (node (node (lf 99516339658901) (lf 3375445) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403384938639) (lf 1008905282778464280) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906181) (lf 6051198663690790535176) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 8707610890496253411364) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 13221601413) (lf 16309182643) (lf 13221601413) (lf 13221601413)) (node (lf 221203) (lf 963853888912908312) (lf 221203) (lf 221203)) (node (lf 93696104730989123407855638) (lf 1008922876038512680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 129751768203276) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 88858040197222780681601030) (lf 116561118134339) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1466523) (lf 10402988040) (lf 1466523) (lf 1466523)) (node (lf 9076770979996205891734) (lf 134150351650836) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 44531361898509) (lf 3359023) (lf 44531361898509) (lf 44531361898509)) (node (lf 8633859947400709554314) (lf 7822338300747308433424) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664485213765386246) (lf 14496784472) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1843423) (lf 108862791794726) (lf 1843423) (lf 1843423))) (node (node (lf 47830836387863) (lf 3440987) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766673) (lf 1008922874964770840) (lf 106114751766673) (lf 106114751766673)) (node (lf 1925323) (lf 91268592222216) (lf 1925323) (lf 1925323)) (node (lf 7986798631) (lf 8707908128071660404772) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 9597689991) (lf 16443547861) (lf 9597689991) (lf 9597689991)) (node (lf 990895282651873420) (lf 123158389817372) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9076653869361651925158) (lf 7379517380278345973806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610133) (lf 7674674273965792755724) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 95117487743115) (lf 3440913) (lf 95117487743115) (lf 95117487743115)) (node (lf 8486322021408760414342) (lf 963886874261880899) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564735) (lf 882790748511567884) (lf 1564735) (lf 1564735)) (node (lf 123709622509721) (lf 8707908119275567382548) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 114910844559497) (lf 3277113) (lf 114910844559497) (lf 114910844559497)) (node (lf 103915728511117) (lf 6641539518842936737816) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 882796796832153638) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 130854232637496) (lf 942183) (lf 942183))) (node (node (lf 118208171532435) (lf 3285391) (lf 118208171532435) (lf 118208171532435)) (node (lf 16308953267) (lf 7379508363183486566428) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 8707601867903835865096) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 936849889374634040) (lf 15638241449) (lf 15638241449))))) (node (node (node (node (lf 1597573) (lf 15906480301) (lf 8707908145663846449220) (lf 1597573)) (node (lf 48929945329673) (lf 3359103) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 7379517371482252951582) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027382927) (lf 8707745983091911983112) (lf 14027382927) (lf 14027382927))) (node (node (lf 40134926016521) (lf 16577667257) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351843) (lf 963864884028997667) (lf 1351843) (lf 1351843)) (node (lf 101717107875993) (lf 1008922876843819060) (lf 101717107875993) (lf 101717107875993)) (node (lf 134704470204565) (lf 129751902421006) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1171471) (lf 3440925) (lf 1171471) (lf 1171471)) (node (lf 128104984289447) (lf 7895909104260166680592) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115490054320) (lf 96767426330644) (lf 106115490054320) (lf 106115490054320)) (node (lf 1810635) (lf 7674674279463350894614) (lf 1810635) (lf 1810635))) (node (node (lf 46732801155093) (lf 3293511) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524510375) (lf 864786796167675928) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502125765) (lf 1071965573368102982) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 129756868477016) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 1409392645) (lf 893009) (lf 1409392645) (lf 1409392645)) (node (lf 119307280490633) (lf 702645109250031640) (lf 119307280490633) (lf 119307280490633)) (node (lf 9002857885867424645268) (lf 1008905283852206120) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 792714907673067532) (lf 5436448841) (lf 5436448841))) (node (node (lf 110511187435657) (lf 974959) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517145063557) (lf 900819985864613942) (lf 99517145063557) (lf 99517145063557)) (node (lf 516147) (lf 123158994092108) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 7674521155976508391444) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 10671497359) (lf 3211559) (lf 10671497359) (lf 10671497359)) (node (lf 8560118009301034123400) (lf 1008905282241593360) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111747322053) (lf 11007123492) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304989) (lf 107763145932836) (lf 15101304989) (lf 15101304989))) (node (node (lf 117110136316053) (lf 3539285) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781442908838841073806) (lf 1008906382290108440) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311039013001) (lf 7674512142180183867400) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 1044931881579905060) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 7231862348606289805445) (lf 1675403390463279156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1269899) (lf 810737553593761820) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 7379517379178834346028) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 792723703766220812) (lf 5839167571) (lf 5839167571))) (node (node (lf 13624270987) (lf 3178761) (lf 13624270987) (lf 13624270987)) (node (lf 100617059377319) (lf 15033958467) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094074909) (lf 882790748243132424) (lf 4094074909) (lf 4094074909)) (node (lf 48934106603593) (lf 9002749779680795328532) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1225023080250851340) (lf 3375413) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 59926403915789) (lf 1008923973939544080) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430052551) (lf 16375832692) (lf 14430052551) (lf 14430052551)) (node (lf 1826975) (lf 13154779204) (lf 1826975) (lf 1826975))) (node (node (lf 84022336846697872777953286) (lf 3514795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 797232803100295312) (lf 6346436651858344083484) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 42336231399437) (lf 108860778528776) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 1044931881714122790) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 10134610055) (lf 7986896983) (lf 10134610055) (lf 10134610055)) (node (lf 10551816850382935736334) (lf 900806791725080606) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9076653868811560468630) (lf 963875885051199534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 8781478918390379118604) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 112711552835723) (lf 3358995) (lf 112711552835723) (lf 112711552835723)) (node (lf 22542605918217) (lf 123159665205334) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228243487) (lf 1098963530625744908) (lf 4228243487) (lf 4228243487)) (node (lf 123709622493337) (lf 101165136543766) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 936845489248256136) (lf 3440955) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 6936768500368374268044) (lf 7822131139562495524888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745223) (lf 108863463579718) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925349) (lf 118760409858116) (lf 1925349) (lf 1925349))) (node (node (lf 118209782210711) (lf 3482023) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638579237) (lf 900825489059938332) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323589) (lf 7231871349203642138632) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1044942877501489220) (lf 7449976939) (lf 7449976939))))) (node (node (node (node (lf 1597575) (lf 909359) (lf 8707836089169320017990) (lf 1597575)) (node (lf 10330573011789929414664) (lf 3473791) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916265447573) (lf 123158188507166) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040681671) (lf 8707754990291166740488) (lf 16040681671) (lf 16040681671))) (node (node (lf 79791760605864921497911300) (lf 15638143161) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351717) (lf 123156979630115) (lf 1351717) (lf 1351717)) (node (lf 106115288703129) (lf 123158188703798) (lf 106115288703129) (lf 106115288703129)) (node (lf 9002984002601856041108) (lf 792723703900438542) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 25839664226311) (lf 3359007) (lf 25839664226311) (lf 25839664226311)) (node (lf 101716705222821) (lf 7379454313390888255504) (lf 101716705222821) (lf 101716705222821)) (node (lf 680003) (lf 1044920335634071572) (lf 680003) (lf 680003)) (node (lf 1826971) (lf 8781532967083465801750) (lf 1826971) (lf 1826971))) (node (node (lf 83418980840614172431630340) (lf 3457353) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524477583) (lf 7895990173451506008088) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035271) (lf 1098997066737025112) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 135255500439656) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 4630683653) (lf 7986913395) (lf 4630683653) (lf 4630683653)) (node (lf 972861642219094152) (lf 819738699561877528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772698647) (lf 1008906383363850280) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 6051207673089068548108) (lf 14027432137) (lf 14027432137))) (node (node (lf 7379382255801213173892) (lf 3195139) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692565637) (lf 123157517459510) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564861) (lf 7822338331533634011208) (lf 1564861) (lf 1564861)) (node (lf 135804250415303) (lf 101165002326036) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 11745222795) (lf 3326247) (lf 11745222795) (lf 11745222795)) (node (lf 3020251147) (lf 1008906381753237520) (lf 3020251147) (lf 3020251147)) (node (lf 8412670172896167502018) (lf 12348489755) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810637) (lf 127554355527716) (lf 1810637) (lf 1810637))) (node (node (lf 7822122132367603810436) (lf 3473751) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524526761) (lf 963875883574804504) (lf 97318524526761) (lf 97318524526761)) (node (lf 7969930299079227113608) (lf 82472499068936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 7305793448880598712356) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 2617319431) (lf 1675403389523623988) (lf 2617319431) (lf 2617319431)) (node (lf 10478164998020038606868) (lf 900827138327379996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 135802102669479) (lf 123158188621868) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 8707601870102859120652) (lf 16309215443) (lf 16309215443))) (node (node (lf 24740957921293) (lf 3326217) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875314855) (lf 954873083104755784) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559197) (lf 1071941932593037320) (lf 12953559197) (lf 12953559197)) (node (lf 1549287205854937160) (lf 828759098391986196) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 97316511015053) (lf 3506485) (lf 97316511015053) (lf 97316511015053)) (node (lf 11068532865973856059404) (lf 6420169582758764707864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503909063) (lf 96768029392923) (lf 15503909063) (lf 15503909063)) (node (lf 1013431976714764496) (lf 15570698344) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 118207768879251) (lf 3342691) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 6715389547731715719196) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 129751499767816) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 8707691956389057855526) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 13355901063) (lf 16577880279) (lf 13355901063) (lf 13355901063)) (node (lf 86441664369572064459407374) (lf 963857187447529502) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 1008922876441165870) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307530437) (lf 81373390077966) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 95118293082253) (lf 3195157) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 6641512492847125954576) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575599) (lf 738675560569667598) (lf 12953575599) (lf 12953575599)) (node (lf 15101272217) (lf 118757322850326) (lf 15101272217) (lf 15101272217))) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 6641584554839210524696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 972878684984377400) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 135253084520516) (lf 1925351) (lf 1925351))) (node (node (lf 7896026205551489900690) (lf 3178869) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 33538930286629) (lf 7822320292945868685340) (lf 33538930286629) (lf 33538930286629)) (node (lf 121509793800333) (lf 828759097586679816) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 8560172056890246201400) (lf 15906726059) (lf 15906726059)))))) (node (node (node (node (node (lf 548871) (lf 59930564993069) (lf 7969885260326791331908) (lf 548871)) (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 64324987297813) (lf 7895963155152276619294) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 7674674271766769500168) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 22541129293831) (lf 135805189939383) (lf 22541129293831) (lf 22541129293831)) (node (lf 999903581552459926) (lf 900812295390167080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288719541) (lf 963875885453852724) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510599237829) (lf 91268994875406) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 112711552966797) (lf 3326231) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920940896786378424328) (lf 7822104113566684741648) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 106115691389105) (lf 1044920335231418382) (lf 106115691389105) (lf 106115691389105)) (node (lf 761931) (lf 6125057705276382412822) (lf 761931) (lf 761931))) (node (node (lf 14161436819) (lf 3260741) (lf 14161436819) (lf 14161436819)) (node (lf 61027123585063) (lf 6420241640352802766872) (lf 61027123585063) (lf 61027123585063)) (node (lf 57730333810761) (lf 972885282054144068) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925315) (lf 130855172161606) (lf 1925315) (lf 1925315)))) (node (node (node (lf 1597587) (lf 909421) (lf 9003074071839315427408) (lf 1597587)) (node (lf 84122774184073) (lf 900809545336029200) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702859460757) (lf 1008922875367424030) (lf 134702859460757) (lf 134702859460757)) (node (lf 1071978771065159878) (lf 8707836055084459556872) (lf 1071978771065159878) (lf 1071978771065159878))) (node (node (lf 92919001325703) (lf 135255501242552) (lf 92919001325703) (lf 92919001325703)) (node (lf 88253503491431971867082756) (lf 900818892459933748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288604825) (lf 1008922876978036790) (lf 106115288604825) (lf 106115288604825)) (node (lf 65426915254343) (lf 8781388847497343172622) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 9961448981879698046982) (lf 3522847) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128104447385737) (lf 1008900884195016720) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 738675561106538518) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 8707908120375079010326) (lf 1810525) (lf 1810525))) (node (node (lf 99516339626131) (lf 3490125) (lf 99516339626131) (lf 99516339626131)) (node (lf 96218744414351) (lf 7527082313574408159256) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013061) (lf 76974940848136) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906709733) (lf 6789149506826970382372) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 13221568645) (lf 16443662515) (lf 13221568645) (lf 13221568645)) (node (lf 1269787) (lf 918817891968114712) (lf 1269787) (lf 1269787)) (node (lf 65424633159703) (lf 7896107275837910876200) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206673) (lf 107761535320076) (lf 15101206673) (lf 15101206673))) (node (node (lf 1138699) (lf 3293443) (lf 1138699) (lf 1138699)) (node (lf 8412526040113556504708) (lf 112163071557699) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564843) (lf 698136016694919176) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571270) (lf 127553281785876) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 6420178585566483398790) (lf 3457325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 15772000427) (lf 7527172381168909221904) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 13288824902) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 11812519974) (lf 6376054815) (lf 6376054815))) (node (node (lf 1237015) (lf 3342681) (lf 1237015) (lf 1237015)) (node (lf 106114751783057) (lf 7822338305145354944536) (lf 106114751783057) (lf 106114751783057)) (node (lf 1663051) (lf 8559964864919107715080) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 7969885242734605287460) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 2617434119) (lf 2007253) (lf 2617434119) (lf 2617434119)) (node (lf 846763051944411276) (lf 123155771580444) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 135802505322663) (lf 1008923975818592300) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158341) (lf 1062946278478807052) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 81000833945388945089052676) (lf 3244303) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6715398561535624495238) (lf 123158994116684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12684992669) (lf 738675560435449868) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 8560226080294565445652) (lf 14564384981) (lf 14564384981))) (node (node (lf 97316510998665) (lf 3506487) (lf 97316510998665) (lf 97316510998665)) (node (lf 103915728511141) (lf 7822122132363240767512) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 1044925283906158628) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 114361557975096) (lf 843877) (lf 843877))) (node (node (lf 118207768879239) (lf 3309929) (lf 118207768879239) (lf 118207768879239)) (node (lf 12148170899) (lf 7895981168451274506268) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 792723703497785352) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282128667113555558440) (lf 8707908129171172032550) (lf 13282128667113555558440) (lf 13282128667113555558440))))) (node (node (node (node (lf 1138821) (lf 15906726061) (lf 8560226106682844512324) (lf 1138821)) (node (lf 48929945346057) (lf 3187075) (lf 48929945346057) (lf 48929945346057)) (node (lf 93091568025196665124454420) (lf 7379508364282998194206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027415695) (lf 7674728314962298044424) (lf 14027415695) (lf 14027415695))) (node (node (lf 40133852209157) (lf 16577896633) (lf 40133852209157) (lf 40133852209157)) (node (lf 319523) (lf 123156577935400) (lf 319523) (lf 319523)) (node (lf 106115288719529) (lf 7896107282434980642868) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704738771093) (lf 114358739402766) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 7527046286980976582794) (lf 3522841) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128104447402149) (lf 6641530507245635469328) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624304824) (lf 10403086356) (lf 106115624304824) (lf 106115624304824)) (node (lf 12765570287955020955674) (lf 8781388851895389683734) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 46732801122323) (lf 3211591) (lf 46732801122323) (lf 46732801122323)) (node (lf 11142328842320922066958) (lf 7822194189957278826520) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 99135754527527676485877828) (lf 1107993270875504708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 130855843250256) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 1409359877) (lf 909393) (lf 8781713156148537688168) (lf 1409359877)) (node (lf 119307280507017) (lf 123154966536208) (lf 119307280507017) (lf 119307280507017)) (node (lf 9002857885867424759956) (lf 864790095776350248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065127054) (lf 81373255860236) (lf 1071978771065127054) (lf 1071978771065127054))) (node (node (lf 92919001325701) (lf 16376365244) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517413531813) (lf 123157382455348) (lf 99517413531813) (lf 99517413531813)) (node (lf 7084382990303170461848) (lf 963880284305670216) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 103367511432038939215151174) (lf 8707836058382994440206) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 87420906365063) (lf 3309861) (lf 87420906365063) (lf 87420906365063)) (node (lf 6789194545579406164104) (lf 7527082309176361648144) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681079912863791333380) (lf 1071941933532561430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 91270471270436) (lf 15101305045) (lf 15101305045))) (node (node (lf 117108525703317) (lf 3391829) (lf 117108525703317) (lf 117108525703317)) (node (lf 131404458745999) (lf 864791194214252568) (lf 131404458745999) (lf 131404458745999)) (node (lf 119310502109321) (lf 6789068426640514777096) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 8781397866791225835556) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 11074183301) (lf 1108019665060905138) (lf 11074183301) (lf 11074183301)) (node (lf 1286299) (lf 123155503407128) (lf 1286299) (lf 1286299)) (node (lf 93696104703966975552176150) (lf 1008923975550156840) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085524113) (lf 130851279847436) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 88859811084653856798556166) (lf 117660629778499) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1400987) (lf 738675560167014408) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061472918) (lf 135249863294996) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 44531361898505) (lf 3408175) (lf 44531361898505) (lf 44531361898505)) (node (lf 1417261) (lf 1008918476381323280) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 15570526312) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101321375) (lf 114360350015526) (lf 15101321375) (lf 15101321375))) (node (node (lf 47832447000599) (lf 3473755) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751733905) (lf 1008923974476415000) (lf 106114751733905) (lf 106114751733905)) (node (lf 1663115) (lf 11812274184) (lf 1663115) (lf 1663115)) (node (lf 6912794663) (lf 8781695104366632828964) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 10134560903) (lf 16443547829) (lf 10134560903) (lf 10134560903)) (node (lf 8117414155484147122316) (lf 810734798842003486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9076653869361651925142) (lf 7896026214343152943150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 7969822179145682452492) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 112709673787531) (lf 3457297) (lf 112709673787531) (lf 112709673787531)) (node (lf 8486322024707295297670) (lf 123159530078275) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 972862741059141644) (lf 4228309039) (lf 4228309039)) (node (lf 14564384969) (lf 90170020102166) (lf 14564384969) (lf 14564384969))) (node (node (lf 792713258540826760) (lf 3326265) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 130304812916909) (lf 864778000074522648) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852103) (lf 891803996086911014) (lf 48933703852103) (lf 48933703852103)) (node (lf 843843) (lf 135252279214136) (lf 843843) (lf 843843))) (node (node (lf 118209782145171) (lf 3375473) (lf 118209782145171) (lf 118209782145171)) (node (lf 16308920467) (lf 1008905283046899740) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 8781388844198808289288) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 1044936280431722552) (lf 15638012073) (lf 15638012073))))) (node (node (node (node (lf 1138823) (lf 1067481769849749676) (lf 7969930297422576746566) (lf 1138823)) (node (lf 48932092846101) (lf 3383707) (lf 48932092846101) (lf 48932092846101)) (node (lf 134702322573477) (lf 1008906382692761630) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040845521) (lf 7674737322161552801800) (lf 16040845521) (lf 16040845521))) (node (node (lf 40134926082057) (lf 16443580633) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368227) (lf 123156846370860) (lf 1368227) (lf 1368227)) (node (lf 12416639145) (lf 1008923976355463220) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 130851414065166) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 17043571204107) (lf 3473693) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716168335497) (lf 1008892088101863440) (lf 101716168335497) (lf 101716168335497)) (node (lf 565315) (lf 828747553519894548) (lf 565315) (lf 565315)) (node (lf 1810587) (lf 7674728322658879438870) (lf 1810587) (lf 1810587))) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524510351) (lf 7379481339386699038744) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147973) (lf 1044949473161969744) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 134154915053656) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 2483134469) (lf 860241) (lf 2483134469) (lf 2483134469)) (node (lf 119309428007061) (lf 711652308504789016) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499191) (lf 864791195287994408) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 6789068428839538032652) (lf 5436448785) (lf 5436448785))) (node (node (lf 110512261177481) (lf 1720439936224313406) (lf 110512261177481) (lf 110512261177481)) (node (lf 125906229469349) (lf 963870386754863158) (lf 125906229469349) (lf 125906229469349)) (node (lf 516139) (lf 963886881375436884) (lf 516139) (lf 516139)) (node (lf 119311441748167) (lf 90169885884436) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11745239183) (lf 3227943) (lf 11745239183) (lf 11745239183)) (node (lf 8560118009301034107016) (lf 7379517363785671557136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125907840344261) (lf 11141341222) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 108862657576996) (lf 14832804045) (lf 14832804045))) (node (node (lf 117108525670533) (lf 3359063) (lf 117108525670533) (lf 117108525670533)) (node (lf 8781505959783715651726) (lf 900825488791502872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 8559955857719852957704) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 1071953479344177188) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 1105927) (lf 1675403390463148084) (lf 1105927) (lf 1105927)) (node (lf 1286173) (lf 105563585798172) (lf 1286173) (lf 1286173)) (node (lf 101717107957911) (lf 1008906383632285740) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 6789140486433576091660) (lf 14430150867) (lf 14430150867))) (node (node (lf 7453250302387237781643) (lf 3211529) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218610196615) (lf 15033983168) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094009373) (lf 891797947497889800) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603545) (lf 9076536755975767752724) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1225023080250851336) (lf 3391797) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11068316684945203691532) (lf 5829873772398985314328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503794375) (lf 16509747227) (lf 15503794375) (lf 15503794375)) (node (lf 123710025179345) (lf 13288996934) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 84023517546404981246148614) (lf 3162467) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864788446912544912) (lf 1008898685977034780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 59928551710733) (lf 114358336749576) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 1071953479478394918) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 11208351879) (lf 7986798679) (lf 11208351879) (lf 11208351879)) (node (lf 10551960965571011592206) (lf 918821190502998046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1515577) (lf 123158188638254) (lf 1515577) (lf 1515577)) (node (lf 102762974708232082422267924) (lf 9076626823570268815372) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 86321394720901) (lf 3424531) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112241189) (lf 5756068777307456864272) (lf 57727112241189) (lf 57727112241189)) (node (lf 516143) (lf 1107970729880502284) (lf 516143) (lf 516143)) (node (lf 119311307448473) (lf 107762206408726) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1204243) (lf 3473723) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 7895918115857467949080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964745) (lf 118759068229720) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990885) (lf 127556503011396) (lf 1990885) (lf 1990885))) (node (node (lf 118209782145159) (lf 3359091) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339638579221) (lf 963875883843239964) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724033677) (lf 8560036922513145774088) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164705535279146) (lf 1107993272284790852) (lf 13355938164705535279146) (lf 13355938164705535279146))))) (node (node (node (node (lf 1204363) (lf 16040943791) (lf 8707908146763358076998) (lf 1204363)) (node (lf 10330573028832560988180) (lf 3506559) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101716973625493) (lf 7822320294045380313118) (lf 101716973625493) (lf 101716973625493)) (node (lf 13624729743) (lf 9002902895471056437256) (lf 13624729743) (lf 13624729743))) (node (node (lf 79791760605869319544422404) (lf 135256306680024) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 29140078370853) (lf 123156980588590) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953526453) (lf 7527172402059630149686) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 6789140487533087719438) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 25840603766799) (lf 3408159) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318121808009) (lf 7895963147455695224848) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 1071941933398343700) (lf 1614019) (lf 1614019)) (node (lf 1728715) (lf 8560226081394077073430) (lf 1728715) (lf 1728715))) (node (node (lf 83418980840616371656237060) (lf 3375437) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403519221927) (lf 1008901984243531800) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614601) (lf 1071984265065775208) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 135255768875116) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 4630814725) (lf 7852679219) (lf 4630814725) (lf 4630814725)) (node (lf 972878684850667668) (lf 105563317100568) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 65424767508519) (lf 900825489865244712) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206733) (lf 90169349013516) (lf 15101206733) (lf 15101206733))) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6641602578041397330052) (lf 123157516673078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548467) (lf 7896161336625625464904) (lf 1548467) (lf 1548467)) (node (lf 119311441649815) (lf 107762072190996) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 96217938911367) (lf 3424553) (lf 96217938911367) (lf 96217938911367)) (node (lf 7181017131) (lf 900825488254631952) (lf 7181017131) (lf 7181017131)) (node (lf 7822338331541218279556) (lf 12349300792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832738461) (lf 129753378816036) (lf 14832738461) (lf 14832738461))) (node (node (lf 7822230220957885309074) (lf 3490135) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783085) (lf 123158188458008) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560226109437932765320) (lf 792716006916276232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 7969876235535350530084) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 4764803079) (lf 2007283) (lf 4764803079) (lf 4764803079)) (node (lf 10478164998020038606860) (lf 918820090991370268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 135802102669463) (lf 7527172396562072010796) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 8781388846397831544844) (lf 14430134419) (lf 14430134419))) (node (node (lf 42333143965709) (lf 3195149) (lf 42333143965709) (lf 42333143965709)) (node (lf 127004935774343) (lf 954873077803057219) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581245) (lf 1098963530357309448) (lf 1581245) (lf 1581245)) (node (lf 12691760790363645214744) (lf 1071953478270435348) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 114908697059469) (lf 3359031) (lf 114908697059469) (lf 114908697059469)) (node (lf 11068532865973856010252) (lf 6641530511643681980440) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430036103) (lf 828752501791981604) (lf 14430036103) (lf 14430036103)) (node (lf 123709958095064) (lf 16376004724) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 87421443301511) (lf 3424613) (lf 87421443301511) (lf 87421443301511)) (node (lf 3691421747) (lf 864785696924467228) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 130851011411976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 8781478932684030279718) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 13356032135) (lf 16577880247) (lf 13356032135) (lf 13356032135)) (node (lf 105014031999119) (lf 963857187447791646) (lf 105014031999119) (lf 105014031999119)) (node (lf 31339638497305) (lf 1008923975952810030) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704738771155) (lf 82472901722126) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 112710479126669) (lf 3277077) (lf 112710479126669) (lf 112710479126669)) (node (lf 31338833158153) (lf 6715299469142098378768) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575583) (lf 96767426281486) (lf 12953575583) (lf 12953575583)) (node (lf 14564270233) (lf 127553416003606) (lf 14564270233) (lf 14564270233))) (node (node (lf 12013707411) (lf 3547567) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488437388) (lf 864783497632743448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 1044936279022436408) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 114362497499206) (lf 1990887) (lf 1990887))) (node (node (lf 7896026202252887867526) (lf 3195253) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339638464533) (lf 1008916278163341340) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 1044931879700856840) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 8707746009480191049784) (lf 16040943819) (lf 16040943819)))))))
set_option maxRecDepth 524288 in
private def p31930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26342a750eb8f9e153e28c854ea1d31464035855090b7216c4968a0193da2802873c3e509a1439611789e4a1c701440de50e1852e1f6c3c750dfa08e235235cc1850d72198a86ec3170fb601c417550db8cfa433a86cc09d125724ac86bca1111ad435682389e0a1a714642a7809d21a3263450788d4936328344d850cf8a3e16bc849c0470a8542460058929141e22e283ac28d20fa0ab2297c5170a5d41be507898ca09f1c5c39186049f1f0a341544aff80de02f257ccb0915fe074c57c4f8780fe18a27a7c5170f2e15f42974f4d8b921812778c74d0eb93a5642287249d270ffc3cc803b05553a463cb85810fcd3a3e2408933141e25a2746c871115d3a2e0be81bc8227078c3a9828a821f043c00781129d0f140c8274e7f8e6e14d43024863849613c40e582788e0f21b4431878e8bd3094414345e38bc61c1c2f44e7d8e72219c45945158d66144e4678920838b1cf445841bf837e00440e24323852a01143db842106460b12062c515097a144a061c0c5001a030a4f2c06f018524c6028853e917f235c45ec00b117e22f22f6c0d10bda0432486c3bf20dd2316506890c81131eac29e40878f5a0c3c3f84085852e116c18c82ec800f428446c400580b6017402f80590292022404280871de2001c7468ef91eae3d3402b839d219a3e0c14b88c50f7624c4173845b08ca11847b28d47000a00041ec83d5069e136c24184d112d60d8445f8f37125625b63cc82a89263015c8668f8306120c4479b89311ec9231602b90cd1f060a5c4b682eb05de3d9418484691e6e3e243cc87bf1189001e0a8805b00b2001c77d86151cfd25b614b8e8a800f054402f8059000e25b474790931f1d25b600380590c2a184c74b40079de2054404380850112017402c8057000e3d647478f4f073a0a5c3f090cd211e0bac7c5845b06121ef47b38f3912631e64462c7e713ca23144b68482800f021c042808900ba016402b9091000e3a1c49890cd0c2a3a4a498c2970fc20e74749859d062a24c48634007a122021c044805d00b239f474387e30a42015c3f0908f08b611a430a80070ac61afc4534e7da122021c044805d00b23a1c02b82970fc239f4745c31108b60bb273ec39d0fc21f8c2908057000e158c35f86c5114d24c67c382ec800f0a5c2cd85931d223a2c4989075000e3a142ee8e7d06123a54027836b0f660b0a348c6830d221c92866c2970fae0c5417550cb87da1342864c7370c0d431e290859d0faa158a862c3e508d9430e02881c0a183429c4b550bf941e27824e1c8c513861b7a85bc24f0e49426e0be81fe9f0f07a45c04f4b93da25b2778c05b00ba016402b84371f0e3d2c73f8ef11de60e748474f87886e0544043808900ba017c02c8057000a00047bf8e8d1eae3d341ce829705de0b9c3b9877d0f761f6c3eb83091f0e3e0c79b879912621f9c84d89e3117e24ac154834f06aa42dc7c24f4b82a2017402c8f4b1e9e3a1e30a8e86a17b17cc3924f4b886e054402c8057211e3d2c7ac839d1d1d3d2e02b8437211e1f84290814900ba016485e8f4b0b26158c3a886c10c16185467d87250be61ccc32850bd886e015c14b87e105da423c043808900b242441cf839d062a0c2474b8e9312623a12848c15100be016484850bb8a3e0a540298028a173195c39250b78bea205a85ac7b10bf614f2859c7b10bf61512858c7370e4942b685687e691fb284447e48c99192280a857c60b0c221b043924d099a121c92856d0a713c542ae3dc80530a8142a64e98988a14f284449550a58d461b7a851c04f08520702498c7bd0f2e001400090750fce03844f482a9119b233449840d784aa035a003c66b000d0e561cd839509a1001e00380010f2e1ef43f390730a6142864f689c2a13f1cc42e4863f0c093d2e7458f55073a3d2a84ec7df05d9426e7b8908f1e95426614b82eea12f060c0fc41b782fa07e20d9c343077a0eda0d4c1b7035200a20d2c1a5036600a2135c73b04d5425639b8698a127186c3128f7ea1233d6474486151ead0a263aa8251028a0a22840c24f2101423e14b87e105dd423626e8510a117200c1ac48e1940e2382844c4df0a2141d63de9074a0671bfc819507f849e41fa843c19d210b261c47fc9ed11fd420e5088982937f1f8417649b7942e26da4a1ca13128526ee4ea89be919f233c4dd4967937e27544b35071849e41c2840c73f20ff1374136507d9312274c497507b8fde171283cc9831422270281ec73f207941de4ac8a0d122941c63a09070a0eb001c00087970a5e1f9c839c9831422278a838c4eb04d927ce1a183b291a323444f9506f89b6142a836c47509960eea835c10504d941a614c829b09a1419e1a1837aa0cb04541dd506389d22054459506185ee3d12489c8d111de0552478ca131225234e46988f0a0bf0abc2708374a0bb061414349579426255a82dc5230a4a1c9282cc6550d65415e1f2905586861384268505389c606b481a505184da09a427181c0a09f09440f08286a09b0cac1ec504b8f6a150a824c929208f283c49949d79176275c3b8495193ea25424a6ca17129941160be8028a087094414450418cae1a6a48eca17123940fe50f892593aa249250aca17142940f6127810709ce09b248cc8d3123140ee12480dd04be40e60aa90379226284c475426b849e06bc1355035849e09aa819c0b90489) (ReplayFast.packedGroup 6 0x14fa2a2c51f0a89158e290856287e30a6c1f846638a4a198a15fc295057d0a16128828485170944145428384a20a0a2a0c51f0a8114f628f853c88d301ec23446c58fba1b12042c07b0109034e14c80d2a19b01dc866508f80fe423a855c51f2155418e39e9062a3fb17dc2a051fb8996131c23649e5862605844f251f982ce02ea8fbc129005141ce2c09072a3eb0c5c4df42d18f860a3c84e82d086ff01c414b8313073a0baa1bcc37909820dfa8f9c7150c5947c684990790dc547be19481610175453e2c0914ea3db05848b351eb807a453a8f4c1bb23cf007c08451e58b46148435e8472a3c71c4485fc7150c5124ce3e08933217e44828c4c7b12311415e2809056a3230fcc0e0493d92fa24f24c6c2fb232124ce1478519126626341688551086e1a8c0ff445588aa13428f0c5c90c0d477e02385af228922ee3e088baa0e700f47489073229d24e617d8938a1ab0bec051909da1aa1f9a234c29708d242728eec8bd131d476e38f86d0a3b30e04092445d852e11743ef82e8a3af172431342ed852e0bb417584550729449639f9124a3030a5c8c049af942626ba8a7c5170f2e453a8eac311137d443e02e87e7221e47228e2c5192389474e74a8725030a198a88dc693223547461478389059d14c628b8530a39f0a3c1685191851e1f0c8c840d38ffa034a8b7c28f06c60e248b750ed8f8243b28e6c14b0139440e03d829708d2440a8e5c7c10a9d26fe14b89bea39300bc10a809ea38f04f401451c58d5215424dfc45b137d470e3ca9120a3031f7c8c051c1a0e64482887d10f11b946fe86b809ea36708cc8d9513f80fa44fa340c6810e4946f631187248d8b148403e86c50ac524160338904a3770cb43f84009801204928dcc5c90e4918be8b4862b8c561c6c31751b78f3e19bc42c48e3941e238a8dac2352367010c06051718f5645c28d8c0c7024945c6346917092e3285c4b884baa35f05e4105866b007a06728d6c2150cda1b7a8d5d19706c546a68d2809aa3371aa48cd51a78f4e02828d2c8dd12fa265c2a6c5190a99466e28c919a986719bc619519b85f21f3c8cd91a3887a45ca4c1c517042e260a8d0c5171305467e11a8043017945ae035916b22e5282e14b89be938b1bc411f49c1910a11c2350c22701811a7634e87130d41260e335803d0dbe27044e28a1113a6260c50585310ed221ea8b5d16b1279271e4648858920f05e433581d70dbe241c4be89c6a33b221436645438a3e150a8cdd15f0aa146662a79197824a239c4c85183930628440359182a32b00f433581790a62075c4c08901941e24028c9c76b0ece464621e82d0a313147c0269188a2db017c8b6809ea31f172431640a3851e028a143c287221546360bc81d6a27f1f5429085a1227d43361ce90cca3171e043c18028a2bf457c4ca51898bfe15021cbc5fd0be21c921b1c7c70a9d034e1cb836301a60d3221ac7330869119e02f87ca88c7118c23384d0a30f165c3f84989852e0bb2464c8c91311461686b809aa307263c87550f1a2da026a051c7cd21e102863fc88168003028400080a2a3031174176509b8452426a8b8c51f22e145fe09b8174a2fb23c448f517b869613428bcc5cd1001435e86b8982a2ef098c0e151758066424a8b8c05122e145ce14787cf05a102163eb8084a2e316b42a1516f932a457c167516d91ba45ae4be899721d51f2e28c87cb0d4e15428b4c39f2199459e11c832901853a3e4f387e6927310f42018e8f12714596006801d0f6a1a2c2a151638d1a06f28b0d083131d457e4e9893aa2bb1e14411515b86e217fc08651598f261f9a8abc7e722ab41bc4f0436d86da098c88b50938a2e1e7c33485308d9f14842cc90928d9b1b3438c86cea2a71ba48a8c6570d95453e3358530a29b1ed434590cea097147c825514ba242017c8a4c9e7228f027c46dc9d311b54516117806f018111ce3ee80730ac511c623884c508e53a4e1468e9292730a3c49c5143926e239e50388e6a2831e2c3bf913f8d7e158a89ec00d03f544ee14782f9059e437c04f49398f86019c1684905851e05e4104843d05a2075c49c89ed120910d63238ef0886310d425f8430a2731d442aa86c6937f01fc4df5137835e1cec34d51358e9a1d82100c0410176005c08641fd840200640fe5133a26644d479e82ff1ed544d618183051e6544ce6ed8dd10602372a898cdab1bc2101c6e5512f852a012c15f4baf88fe11e45d7512d8b9218a2895d12b1d8a3da41048efca25744ac75e82111d6544ae10b820b1de944a60be81baa24f1bec3b15125803e03cc82851238ebe16d43b0494793ea251a4a5c97f129544863e087e6a23f0cec1c8511d8f720b1a88dc6850e4944663fc8822a22f0334084413b827600a2177c5030a0a0bba88ac50108d51e363c68028a22705f40fd511181c23002887c97d13d122ee45d89e085530a3401b8355055144360be81c0a21703340a351098ea21c92883c0cd02194176128905d0e49441614b91038fbe0bba3b2c3c909520312143c755050d1d8e3b287110ec54406510897b897625fc4bd50ff8cbe1d4c36350fd889a43ee50d8963941a258a144c505051109b6127826ca1f312a4285475d8e9e1d7287bc0cd021543d612a824f021527fe50889fea1e70a641a28028a1a7017c86950f1887e0b42877c4fd0a1543b646a88bb9176)) (q (ReplayFast.packedGroup 6 0xbec61c80b3166d27de7868f091e163c44783879700c627da7e0d1c31e713efe7778f3b00c23cf475b8f351c7e3cbc4bf8179006a145c064828f24313ef67de8073142e3f047df857d1f91487674291a3243a1eac90f923b046a08e48a68f39242a18ac4ed8173246548ee90e87ab234648b679c9215243e02ac31589db02e62d2290ed1a3015648749168235047245343158eef1e7248541029233016602940b990d524733cf475b8f331e8624e4797523388622cb47998eb708063d0a916d21d245a08cc91952378e9e0a12919cf39242a468c0558b49016602940b9862b2466435479752339e6e1464875898f00c60a3c75b8e3f1dde05e401a80c9117948b679c9215243a468c9168071246602cc91ad13b02e548ce0558b49969248c679b922f9e761aa4777522da43a468c055922b9e5e3ccc914d22924560bec79e522ba2d63cda914c43d1ddd489e34a904aa43b011c03985630ee6150c37c80ab00e611cc90885630ee6011c2a085c90a8618b438c9227243a05cc25680bea44f011c2a185410e6e487419491b310ce1a6a90fc073142d468e023921f0f56150c37c91a2a44b1f4431551a3a34601cc8cd8f38a347487c02387ab0a861be490f91a31e71488e3d5922193b618aa90fcf39243e01cc8f5521f9e7247ac02380ab1e72158c23987730a86487c11c920aa0db1404836521f8df2487611f86951149486e3aa8284a42f176c29740ab8156485a8e9c01114253a8e3d387f0942701bc83540ab9d4601bc8e98a17142601040558f389d4701bc8e98a171426010c02380111e723ef411781fb03fe140c82187190e221d3c38088970d3d3a8675185671d41486645c8980a42f01bc509801120d502ae11780ab24264856742814d1c7d484e5088b4aa3a7284c008806f20d601bc909822d045e474c7994937926e0b4a909c06f14260044057906a9cb3396c2be8e589f83161c2bd8fc0a4231f642b1520f9d4a15c47514fa99f5615f47d44fb39f6a15f47d9520d86523cca509ca1300de3ccc11680c106523cc2905cf3d0b0e3cea904d15f22e5481e2ed8f4ea40322a442188a6942701bc79c8a130182451411391d3142e18ac8f1919b23fa1f443f88eb71e7611dc3d587a91e6a1a642188f430cd6100c64651d39e763ce479e92010c5628448e99203a1aa3cc28e9c5871e5e0bec6244a1394260cb47984427884e1a5a5e2c0350cd6176c2964a13a3a601bc79c8a13045e02f49018bc51e6148163d88540978b01bc18981671d0a41ac79b8f2f1c7e01940bb817d0a320a3c87580c91d6e263c01a88bc9427474c0378f392406284c79d8a1120d605f475b82171789284e90182f1040a089c79d8e851e7a3cdc75b80650f8241cc5098f34a40701bc900c5630fb2470e8e18f3ca3ff05f483551d39e72474c79851fd8e321c7c31451efa07647ae79e85711e6d474e037832d1e7a15c479b85630fb2470e4168f40a347285c8cdcf3b0ade3cda8cac0eb0051464e3a79042a2df1cd4134514b8e321a6a89dc62b21ab0e7c7e3c7db05d53ef67de8fc70ace3efa7dec57b0ade3ef285fc74d2259002e47f800aa0d707ec0ff850320a31d54821503b8fc2158a50bc7d50ac5048609088bc94271f042a7899320de42844f086e3224219943c8854294233bc43a690be941f082c8ca4a0da0b6474a483c20b120d0bb618882ec9413017489d4a078af2452a4fdc24f20a127e626b903a93ef1f0c86a49f58f8e45ba4f6c06b233527ae28f91fc93bf01b48f749dd8aea470a4edc7d123752756033919286db05741b649d380d6468a4b6c28d12d90976124825c84eb092c13a427b849609ea4d3c73f20d50ab614682ac854f0a3415342ab851a0aaa12fc24904bd0986124826084b3092412c425b8492096a296c5170a5914ce28b853284fb092c13e4279849609e213bc24b04ed0b4e14782d2859b0a3c16645518a321542167c28f059d154e28c855292ff16048f5492792fe249a48dc97f1235243e4bf890e91e725fc47948f793aa23da4bec9d5134d232e4be88ca92df25f44b748dd92fa2372463c9d3118d26564e98994934b27d44d2499d93ea2672477c9f511dd273e50689ce8f4b28343d248c3941a230a4acca0d12b124fe506893e92eb284c4ba48f5942623d24d0ca131341274650b89d08fef285c3fb4977942e25da0bdca1702f5257e50b895e93b327b450449ab940e26aa46fca1111bd22e650788b8908327ec42049d193ee21024e7c9f910811fde4f587f68f4b277c3d2477193ba1dc24e6c9db0ee1272e4ec87708e1f274438749c9939a1c3a4bcc9cf0e1d25de4e4870e92eb272c38744bb92f212ea4b9c975097523e64bb84ba91eb25cc25d417b91ea05ea47bc8f902f5230e47b817a8017230c00548c19182002a45cc8b90015231e463800a9197232c005436380ca0d8a3aec7350eb9450603e9140a2e701ac8b944738a4211ca233c57708cd0bbe14b82eea23b0a5488e50dd852e4372154c79d05511ae629286b8a1d701ac875411384a2044a749c3011d2524c628f8930921b13f448650b58a3e42d2859c51f2165022628f8088810f1f5c043418984a606221a6c29906990bae14b82ea85d30a5c1744267849e099a134c24f04d109be127826e858f0a5416342c5852a0b12160c29505810b0e14a82c285cf0a5c173453f8a3e) (ReplayFast.packedGroup 6 0x494e2d487f0900300b40a890d28b97172c40052518faa1fc2927c3e508dd49360b283d4a18343042404fb39f660672925c17d0bd149263e482cea48f396446a4c3988e210f461c524580fe0bb2921c7c900ba053c86fc389013a437c167524182d60f6a91fc0c90712049291ec07b238548ee91c82ed0ee60b14161841306c20e54268845905cd48e61b3841b057d48d62cb8540a4671f84175523186c21342826c3a10a0e4132917c02d029648b602c83632457434404d522980e2030257fc22f15fd488e01e83ff055548762dc8045064e451290cc067087a473a4e4c9b1139148563db82c49f873f0c4f1521387ca1404237520f8e221b2a906c1db21e5482e037822d0181481e193804500e2470a901c7ad058547e632b9108a3ef1cdc8f051ef807e1e8c8f583ff1316233415551eb8cd614c28eece59125147163d18f8f20fa14c28e1c7d70f5a47064c482eb058a415c16151a39e1218aa8cdc3690585464610591579daa1aa44e1c9c3132543760bc80c9006a437289dc06f045a02ea86ec51923ba3b5283cc045057d3f463e18fcf9d261e64856400b807a145c0bc800b235d3f2646589970aa53f1e038831301753f163a886c69f87429c1554fc188e2084421e8bb29f7f01cc2d280be9f7b1d542f44fb391fe24b27d4c0470b6202fa7a7c68f038106b60d684e30e7e40d27a0c7990fcd2f0e3e18bc29e7f00fc29882ab0cca464279ec7c305fa0b3a79bc8f512c21132788c05d05fa47220bbc03d02ed3c3e3cb91c10f213bbe38886269daf05f48fb91128d130eb47e346818d121a020eac1790412075276ac0692389276642f878e90f720f4849887b13b2261a370c7fd0dc13a164a388f89d0305f48614e3f8e321c7c3164bc58e3a1c8c31449aba2c20d8a4c8c6950a8902ae7878547015626444d5807122763cc24d5c31b1e79264679c80ab1d0220b403892031e811b86067834c8dbb13fc28840ab81563cc231dc5d91e9d02ae0558e848c5f1b8c83c852c81573cbc3178e8101563c3a0bbc66b0a5902ae05585b91e763ce4055828f00c61594875899321423c4476a898f11be420c28c85a50b721b7431d80ad02ce38fc5e280c90072176c07388bd0a5a095c0bb866503791b7690a80411d4200640378eef24621b8436e8211041619943348f331d6e07042118f428c773ce4055856521d626444d58f111daa18ec2e885db0bb238fc79f820186e2080276ac5650b723cec87589932142081476a82271dde1aa43704ed58dc61b84334866b0d4e3b544458ed6978b3adc5e28e3e9e2316c479a4f0f815618bc2d28f369e1b1ccc4554f0b93263c1e85086e088af115c0ff498d80ce2632752c4230d2d3a8602091f89d3b25dc4884e9b89fa143a740c0ab0fde18ba72cd06f21d538f63e0854f0f2e455a5e1c7970fcd27de39287ff104502ae055807113ee2f0c06180c1008240ec91a4bc39f7e02aa473c7950fcd1e4601c920681573a140558f3082e71e7c29840ab9e5e02ac4fb81730c5e487c1968f3700ca3ce4061816702921f3c875898f1322265c84188e7127a1e445e1862b24361f444ed8775194210dc16983811045328671e8c210396328271ec1cf039a30525e1cbc30d5a1aa47a288911e751e4671e80c9024a0e2478789db0f221eac7858039242d24de0e785508c5f3ce441b8f3c82e705cc79c862f243e3a843d592211d3918be9078ea500e6484474d417393ee24dc038903b1cb201c418d80c10082030c31781729cb324dc03891ef1e71230646081249983011c508c7ab0a8124de50889371e623ce49118fbc997f1c6c3b04a119e7247ac49bc9f701563ce40398473142e48442b187bb1982018450880c10186011c02081491f5239640648cbf07123a04092844711ce24da740cfd10afa3f1265fcfcf0afa3f0a508cf39015627dc5088e8100e6285c2b1877314223ce465f832913ee011c8a690cf017a1a1c0b9918911553a060398a171d020cc406080471f653a060398f071d020302783c073142e32fc0398a172422158c6608773229a433c346920d2472082475b4e81808e3c42660cf0d105a3c3a508cf391422466a622d047059928460398a17241527de5088239046a3a0462289f70156330479b889708623bbc75b8f431e0e100c7994f07991e1ab44488f44998301047838cc100e202fc7dfc3131e613c1e11c922a9d4f137481a4a11815631147408a109983059c7984a11942248c46604e9f8a060a0a74dc82d1d4d3a060399211142e3f02622cf3923463c447de8f3896930c6c03880be93ef38fc79c80ab243a2d2411c8fbf242a27dc79a8c450bb608d479a91e323fa3d3444b8eb70d3e3d0c3378cbc988b38fc79c921d1692485405582391f7e27dc79a85db1e72485431591e31e9a2d1c05980a502e63ccc79e8c4521aa0bec79749f780e611cc50b903b08e227dc7408e9f1d4a3c1c74d49f788e227dc7998f3d1e0e3cba7dfcf111f7b3cdc2b38f349e2301cc50b8cbf9e6a15f479e48c191ce23025a4ce851e722d2490f921d1f7a02ac8f191fd245a1ea434b8f3b1e6e3cd47a1922f0cd232fa784c31300e243525a4cf1104663ce490a8f09243a3ef4055862b16923ccc05980a502e643549148f2e9e2302ac90e8f09047e3ce490a8fbd015618ac9098fbf02e60e7c86e4f0980e648447e04f07887a))) (q (q (ReplayFast.packedGroup 6 0x70a9f2c7f921c13a96129824f0e2e1c840de8ea503754f8e3d893dca7c3094c12886bf03f54f7e15c83748f1b094c12a878b0f194f762fa8540a7b3017c17f93d8a7b70be49ecc219013d462e129825523154f5e3e88626a7ab130c38b8897115d4f4e12984c9099a09440fd8203046211b29e6d3cd0551317e5918be101be317a9e8c05b040e02629e7cd470ad6353a9e6c92f11b600129e5d3cb00a6011c66753cb99aa01146b0518d8d4610dc02d820723194f263eb82ea8d7b1af423753c784a6095416182950ef200a29e2c7c121a5110e19d835d251e250450a894d116e110c1c64e8d8e72139474649c38d4e270c3e553c38fc2470603f91c0a783108416053bf81ca097a9dec2d5092a0cd29ddc7b10f5e1a5a9dcc299052e0ec29dbd07100924e5a9dac1ed03e600a29d9c42927494ec60488158a75f140c0f0828283c71d4c0f18284a3b71d4c0f185e886bf140c0f8828286b70d7c259835aa0331d448ed8630a01f135c06e825e9c47403c711856d20314eb639d886727514eae1e28174a75313ac45746758caa1b5c33a533f8e824cfa9cbc741272d4e9e25683c527413eb66f68fcd05fa3eb29d2c7b7058d4e8e3a09052a7430b5c19743b98972103a1dac3b9098e0ed29cfc75103ba1bc4365539d85aa11c29cdc11502e14e6607f9070a72f13ac81a539581b24cea9c9c7df05d14e46401937ea71f197c0c4538d89fa0f529c5c6fd0ebd4e2626f8490a70f25344a053858956143a9c1c4ab26994e06399937f89be22c29bec7330ebd4dee38986caa07f1d2427c8879207d4de626c849d0a1d4dde03b82e6a6eb0cec40580e506b94dce19d82cb07194dc6505862aa6df1b1481d846ca6db173c06b536b89fa0f1c285536989be143a9b3c7b305854d969358630a2bb1dfc8ae53639092198a9b0c45b00f606da9afd0fb116d40fe0e988b7207e09f29aec97112820d629add35507214d6639a930aa677134c99d52cd89524b3299dc3df08f20a7c204933b06bd4d5e3d982c0a6ab24944a9535389ba4ba29a8c4d909214d3e37e8762a69b1374287534b85821edc3d988b2a10303fc8405349878614429a3c89b25f54d1643388aea6870cec1ae534181060cca99fc4eb11614cf62e48602a67725644a2533989d609aa99bc0d920e14cd643488aea6671ebc050412d8b9e04b2998c2c910e611c2997c3cd26194cb62ea8678a657136c98c930ca65303e40768028825b04b406b532783161042992c7b10a854c8e27493218e6622ba98fc73525f5258e4b18920a63b1f6c1744fd585ea3f5298dc7b305894c66838874106e222c298bc2af08594b5e26d83bf25ad4c5632b86c8a62703f483853118aba1e3a987c2cb08954c3625580c4a617191c89a53098dfa4c1e39992faa60b1ccc96d5303836a10ba980c07700514bfe39a92fd8dfa4bee3a6875ea5f31d3432392f78e661d8297ac95112c94bce24f80c4a5e301f40db52ef8e9e3a1a47cc3df059623e4976c9510719440643c83df22014ba627d92e8a5d713ec26f92e98926143a973c4df25b14b9606c829d06e94b8e0c8825ca5c3132c1bb52df8e12179296ec1b920694b1e07292c6a5b71d2c375875ea203440445b52d9878e4b5e27e85109d4f1cd475352c78a524b5496385e2a4bb49742ef52d589a61ca407292d3832e0982968c6f30e5e1d7a967c4a7259b0f3c06252cb82660eda964c7d705d14b1e4d28916937726ec50f52c58f6e0b02961c91904b94b0607e826c921723c448552bf8d2e4af60289204a577013c15f52b985aa0ec295bc7ad05814ad639a907ea5671cd4136449189f6124428752b191de248a957c05d0aee1f3c04f90d10aa11b8e33586e3214200f44c391eaa55b089c88952ab8f5a011416152a9a43e16940f480c0a43f169490f51878f56461a953d25508024302952c213244624ac0004f4f82fa08ac0248f4ea54701240e1824f04ca1c92822c07520894a863e782cea53f25dc4d68678a53b05fc1f8529b8f3200c446b88d5214e411c4b682ab1e7a134c19d929a800b027c0028000a5371f0c02e8f3d239e0f7c277839112a223e294cc7ad0fe146fe8df9092a29f00bc8e490d7229d05ce3378172a52f0524869468980ee1a2294ac7c30fcd4a4e1f982aa9d231f0c7485291809245dc0e1906923294a3e4b8894106b917f602685fd0a811dbe017858323d5075602582c282432354480904711ae0a3c90c843d02f21dbc166812103a94a361ff82a6a4e31ee4938528b92560aaa192c04f06493cfe3d18f3ea5131d4c8214847908e0fc28bbc04922ed47063dc805323814a1e03d845b131110960278425057e139c8945285809e1edc21482c4a50726e43575281809a14fa93fc02f0426281a93ec7b900a6151293dc033013d49e639281810cc549361ce924ca39b00b402c91cca4ef05f420f81c0a4eb1afc2ca903aa4e70c7421082c4a4e3014c2a1526f8c221c92936c5eb0be649ae35d86b70e493ece7d982aa9d1f236c747526987123cf2933c219000149963468930a4c71a1c33e860f0c321c92930c7ab0b5227aa92fc0532385489e028922693d701344f5525d934a25e28e1c30f2385496e3d59234a37b187c8de4325864a1eb492cc41f058949562009254a4af1e8c29750df8f9200b40a590dea4ab1e8415552178f46485a400c7c71001) (ReplayFast.packedGroup 6 0x33341788d530f6635b41b5804f05820f6c24f84c3099a10bc44b8d3f060a353a674cce919fd354e1788d4d9a2a22742d98d499572351e6a382ff05f2356a6a3cd6b05ea357a68acd350606353a689cd7f0606357a591c305164534466888d7305ea359a688c2fd0606356a67fcd7f05fa35aa67dccd105ee333a674c30505f235ca5e5c301060a333a591ccdb05fe359a55cc7d71d45241e12a8251073a051a3eec5b50c4d1f1611380ba8ab70dc408440b18f660dcc16140ab9a76241c055806f05e2094c12880b1052e11a43eb8f09164635644c48ea31aa6350c3e284370aca16e42d2855b1a9a351c0fd92ad0d4e08148d08d0e8157241c69d87dd01560bc455c80b1816234da55ccbcb0086094c261824f09921c5c2668721052e01c43eb8b23131211bc4458891085a1a5c0e147dd81560bc426484cd120e34940588d37052e01c43eb8b23131211bc75188910b4a08fc3ee40b1815634fc17882f301612ade1298255156e2ae4014490781560bc469f8d4f060202c669a8bcb1a7502ae178871d0e4202ac1028233047208b46748cfb052e460459186cb19fe02c481d8d831a4a351c6a68d0f1a86356403489c281630a5c591822d047208cc12982550aca02c48c580291312148421b8d251a8e343c0348d431a9a1aa44834cff8fae12644c44cfb975233ea674c06d00e201cc6748cfb85e234ec68a8bcb1a6933a638e872319d102ae0558d3a99d34ff43184ba989861c5c9fa40ab85e22f2c055825304a2349403781fb03f2117c22d8d35175234525e5c0451ad92ea638e87210ab602b444e86c68ab71c7439085a50b721b1a055cce91a7602ac3fc8043008e0bc42ad8d49105e354a055cce905e202ac39180470e2e01040218d3b0ab618146b2455b82da030c2da859f0fb911ce3d38816815b1e9c92840ab99d200340218045008e0bc438e8717015a030c055847325ae448c17582f1018634d42ad85b91a2911ce0618565001a010469d8043008a011c1ec838119ca11cc2ad85a30b7216d46a38d4f282e352403487c119f605348cc455b9a1e350c38b87210d323534335820b179911ce6878d431a6a130c38b84cd0e4233fc3d784330d3e3554203866f0df62ea41058d4c815702b46748043008a011c006847305e2030c12a825125ae051c5e5859f0b4a48cc2ad80aa9797094412a81471a760bc40618bcb0b6a2f125e5c2f101861c743918bcb1a2634442db93d69797094438e8255028e1c8c784863088e70bc40618d3b08e60f623eec71d0e42071c36487170d32351c5e58d4c88e733a40218045008e00340e382f1099213343f484730fba12bc17184748fbb130c2668869086511ce17887dd230222546b040ad99d234ec178816d015a05841e683c108e635bc0e384c9099a223c4348d63095d35be2618717115d358e23a87e1178911ce6748043008a011c00681c705e2130c26484cd05d63a8c67f87af086612bca038475110a11cc6b0cd111a2533fe009801509861c5ca01878e99d3071c178872309861c5c6748cff1a76277c6b080c11d4202ec6b18d6f0c0a35c440b83c127ea0bc48c582eb1a2a34d26b8c25304aa50226b7c71d0e4216c42d78b230b321b2414b80ab9a2a02aa6b2c4c30e2e205c3d788ae9ac7094c12a87870f1200a26b0c0731a76277c6748bc49a2b34dc17b8d4e99ff0bc46b68d3a99d333a40b68d3a9797343c5e58d4299d34f740e382f10e3a1c5c39080c3017615942da85b70b3e015c03680710d923a9434c8d131a221ecc6b682c306e633a46c48d1d1b262f2c6cc4ce9851e1f0c67f8ce91aee35d486e8d149a231c8438b86990e3a071c3648d111ac2358c5e58d6505ee36626b1cd9305ee358a6b0cd6105ee3622688cd1d05ee34426b6c36b26cd344e39087170d321c740e386c91ae235bc6b68d1317971aa4335820b179550a686b91c8a4e71edc939542793020e04a1353e78d2a4f9a7d9c7a1080e3ecaa13d047059d50963d683210fe1508e4958e92a7df1ed49f75421a0923e3a2a7c56d0a9d507e0248108a83b1c8c38e90cd22d218c20b4c169008202faa0dc25304aa0a5c03f8028a833435431650d9a1b23e3aa0bc7230e3a09541288147074a189aa0ac305041a0002a07c39d00ee4354a07541385ea0272a08c74904f5503e391871d2816189aa06c5850b1a361aa05c07f2465458e129824f22c5501e26484cd095e225423a48018ae620029fec01b003a1f449fe53ff8ff21f6c26484cd0f4e4ffc870887f08dd27b62bb89ec9b23083c35492ae9b07360ca03856b0b0236426c1cd831b1215d46c35407a80e364aa04c7790ef600a29eec7b1008e16ac9ee53cfa79e350aa03c5691b3150162908626a7f716943f84b478ff21f444114b2384a6095428f804700512c465a38b1101ca2c8a697c25304aa339c85d93fa8a5b0214697418da10622f40c6852ca807217c457540190be213a9ffc29727fb1e9c26687210ff21e3c44c8893109d4fbe2d393eea7f700b40198cec938719ac4e153f99a8615b46a353f782e645d468d53c78986133495b93c7009e10ba9fac899115d339e018802d19cd4ece02793b28aa31a8c2a85199819246629f9c88b115d4fae3d893eaa7e3169c2fa93ef8d1614f29f6c065233144a60289128a7d717d4050455180be15429f4c253049e013c0de53e78852)) (q (ReplayFast.packedGroup 6 0x1fe43ec8822801717d48554007800e34ea004c04b0161001e6a880ab000e00240058ba91a8d002e17884c30e2e22bc3d3836b10d20b02004c2f10e461c742338ab908d20024139802a80130bc42348111001221cc449888b001635b41b5800d278d00ae08882f108d236540558cff157200ac6cd872308ce1c5c38e87211a121594004829319ce35a422f82ff041e14b46c044698fae43541cf801d00f64ffc174445f80b233cc6d1814b24561f2a149c7a70fae2ae42b284670e461c7438b87211ada0dac0278247001a0b048b48989091a34246cd8d951b46347c6c58d8100b208644e141118e3a20641788ab908ce1c8c08882738b3a18b2088c2f108ce09ca015c24f04aa0dc4015816b0b7a01342ff811084e71c8c38e88190c6100ae12783710ab6043c02685f90b79002e6b48da305fe224c6c0400981560bc4005889319c2002438e808519fe1c84365846700564ff445a8cdc80170bc40048ab90156119c67f87210016332c03d8469227200ae8b4941d0e461c74863862c80170bc400487d708ce1c8c38e800b14160ba41cf86308017071c26184c90e2e13349f9846e801302ac67f8cd905e2132438b84cd0e4233440058ccb00123324105802b19a6351c235824105e610f46b6824727961a643358bb08057332c6648cd90416334438e84c9099a1c8444986cb08ea338422386ab047a2eca004c0ab0016332c6688cff19b20bc4267871d0992133439082911a8e224c365847519c21f3422386ab00122adc9fe8cdd103a31bc0a183ba801302ac4498ce119fe3364015805119aa0024149400b81563344178800b04e6351c148c04f1ad909ce0558cff19b2094c1288893064a08a46708ccf0f9a09cc21b829119aa3a94004803f001a07ec3518293913221ec66f429184a6093c028848d037509ce38e872104a206dc0fe807d0d8d002e05582f109861c5c005824727ea351a123c0531ad9002e0558cc919fe33641788cd50012002c44c8d471ada00344458cd319a2094c26484cd04a211b46708203087e1f343518982801700240558cff19b23324335803d19be1e7c84989871402002c4498ce1107a214a005c0ab05e2130c2668d47085e0dac95b4009815633fc66c82f10aca15a40568cd6800f354467f80ab05e2094c1288b2300120a743d98d6d06d6013c9e0800d00560b041f9800700164f2c66d8cd91992337c3cb858123d619ac4c388ff214228048d791b7199620f4670845f03f2080c10290a48017353c17e8d36800f354400487b305e20dac16083f316464f0467f8d6d00a6013c34e802b001a012c14e80ab0e3a1c84675846723021b2c47d8247000e341c6828cf91a16340ca06800b22e9091e6968d291a1a34ac6998d310f2e1dbc335883d138d001e02c80071b32361c6778d1b1b3a50340a58207230a4fda003c0070d5636846c78d230f2e1dbc005d085235d001e123824f04a2001c1488293152a298c53e84d704e64d72003c00b1a46001c67b400b80b21a74128800b1a3a348468c8ce3281a1efc8ba866910f6145c064898b184a0744465400b800e33c467a8ced281a45d441e88c8800f083c02c814b0192002c6c48d8d281a46b4003809a91f71c7439086cb00564f2c66c8cc9198a332c6638ce10a2e46bc33581790192018435588fb15d222e2004c0091aa5119ea07807719d100260558cfb17960024006807719fa119c0a4814b0ab633c2233c2f119fe2c8c0558cfb19d6349c5e58d99001201fc6c986a90aee359c018820f00b646a2004c2f119fe2c8c0558cfb19d6349c5e58d6700623664107805b0e3a1c848c08da10d96241c00488d5013615942bb903b1b250026355820f00b60bc483788e31202119c6c9940b14160e041ce843719fa00240eb4907815633ec5e5824f0292241c67e814b029e33c46cb8d0186e217e40874ceb84a61c74390825100f611a422d89bf0d8e080a674c165120d2f2e1818d34964702ac6748bcb1646344a5e5ccd31796336a674c0ab19d233fc1788d6d06d6013c025800d0056014c86a8d2f249a33340558ce905e234046a6805919d636646bf8cf11b12160c10c80c90296026c91688d51b26238c8ec940a99d70164a0683051a2e33ac6bd8d7d042a25fc0a591849a5f33a4178800d21aa34ba67fc0ab05e2130c2668cff1a8635243d98d6d06d6013c160842f112e33a4a078d5499d333a466d8cd105f6334a6aac72319fe35241788d6d001a1c74a0c4d4d9b020c146cf4d019a0e0c146804d499a8633fc05582f10e461c746a3940f1a9a334c5e58d4919b5353667f82f10156350c6a3940f0e461c746a68d491a25353667f82f10156350c6a3940f0e461c745918d49957216843144d479a8e333c66882f319a5350e67f80ab1a8622746a44d4385e2130c38b87b31a85352617887230e3a33eca0794190e3a1c8c7c38cfa8ab7093c12a855a9a870dac9e088ae9a5f1c74391940f0c593446028916299f7344467d8cda9a2b01240b84cff99fe19146a68d5319fe05ac1788d150f6635b41b5804f1a5e227444b93c69a5f0bc416083f304aa094c85d8d2f1a86353c68782fd060a161469b8d3f23024f046ac8d55107a05cc464c8c9236d34566a98d151aa60bc46a44d4d9aa60bc40068d6d1a99352644e8d4899fb341c1818cfc9a4f34b41818d269aa702ac6664cff8156) (ReplayFast.packedGroup 6 0x48f2421c2c905d2364c3eb83051eb91f4e270850b18ee2b4c56b8913055e0cbc1988ccb193a0f94236846b1a6210ac3e9923b00de210c3d4804300521e3c12a9198999713842858c771996244a7a3c0410179332e157833102921fbc65886391ea63d1c7ac843f0ca23d844458ccb214a17e482f491389c2142c56b8149188638f47a98d3b1e8e327417c83e508d6373c037923d03b6244a971c09108fa3742970c00f028d4b7643988a29e5f4b7417f82f91e5d4b766e682f31b954b065498a8f1aed4ae63789244a47b138403780bb057248f295bc6f104854ab63f78cb0a557024c65852a580de07fa950c873116d4a3627d850ea30f047c6cf881d230e248a93ac07b21a9244e27084d1122606c48795269876e0ec43ed925780e22622929c96308a5494600b810aa49b257c484510598f60b2c65250598dae41621c5d24d09720e2c1c68115116a4414145524d8892112c0e388b5051604541c950198e92218a22ec45d263a423c173937700f64062922d393211e0b9c03d86cca47b010c215523b87ce05f4215523987ce10b291ac81d26b548ce0a982f9071548c62729334a457302c6738c26a44704ec82152178ea233da8f5c8a9046a44ca8edc873103222da8ecc6ff235545e61a59178998318dc3948cc0a38f0ad421551c598ae339c65351b9898e0df2364c7130d9146b6616811f181108c611885e8a3571fbc45451a1869213420cfc5550c55066e29485e28007067c001819aa33734ec82b5199868e134215dc4e1057621ac2164d9f8e92367a8c5c06d017d461e4a883929e7b041c79e518597a6047c5f551818fc64d02489c4e109a210ac15c90f28283244c491413b828204ea89bc6e90cae44da8bac4f504f5458e0a191c6827f094c1f39054827304fc09c515f857206c4218515b866201c419b514f928e245a8a3cbeb176231ea892d10b001a441a891cf870f1e0cec551511d80f60baa882c1c7089d437e0f08b0ea18f10bc21693e909a1429626584c1085904e609c8028a10b1bfc454507d87d2213a81dc42d085e013c1614f87952e2a6c3c74f3f89c2415483483e90f1d3cf639f826e9e23134419c835c9e1f0d241dd4ea58096480a74fc26d206a01248834e919d1239fe6218c77193a4ddc71ec2cb1e8d368e7218f59029a3a226d0c3e909a1367e08f827a9b3b300c5d88cc29b37148ca024d9998962ec45eb4d9789c2104c9184d95809a15126c9cdcf1e8e363e03882e69b1b12e41c64d8b8a6a1bdc34e4d898c7a39fa6c3c50309a1360e025919a9a0f138c6834d8183a61d1c13c4d7f8e3e180a6bec78f1aee0b8c2364d7b87ca34c26bbc87f11061e3a6bac08302b135ce440878e9ae3138c81a4d6f8ea218b2090c067024135ae185923a833b00ec0ce49078b6e241a464c7cf119135a602e93da9acf15dc9ec4d65806e4f326b1c581229d35863f092449abf01948d54d5b8ae23c3a6aac30f2479354e03190de9a9f15ac71e4cfd801e44924e3ccfd138d224e3d088928a9f017c2a74d4d8cbe4e7a6a4c4df2709351e01793d09a8713a498c4d3789aa4b8a002c02d000934ce17d8e909a63138498b4d2f8b1a3c42696c03b251934ae3d592529a5301749344d27806e485a691c03f2389348601e91ea88af060c22b48f7809a456a126c24d11ed230e12688c282f709340bd4939841224e268fc4d719e133a63a68ce899bf1d3466f4cd389ca334a664c73119912a2e0398a8a9a0305ac6804d1d807e495a55cc3151571346e03592a09a3301f49f04d178faa461a689c58322e905ce01e81729a1b08a49b04d0b80de4ab2684c4e72581341e39d92dc9a0b0c7491c4d0380fa49d21b6c04906d9338e27f9192934f093c4d3426b89ba09aa587c75519c52ade3d98b0e8833106455b49918f6a264267ec521283533ee3a093a899f30c9c9554cf780fe40ea67ac053223933ce27f91da99e31cb49df4cef84da4edc0864ced89ca06d4438842e99d70b5488a4ce98b9218fc3164ce78e56403a5d8c72d1761338e2828145051533860fa8e9e99bf1cc431f875a8a2b145413c4cdd84f64ac40ab4cdb8e8e073413c4cd98eaa335e09a904299ab140495c4cd390d222b2668c4df09fe4e12667c3b3076e03349804ccb89c2128c15792e1262d33262e4863f0c0d331e31b8154998b1cb406f8cc182aa23a4475891d13424b7c13d4c6f80ee4412612c05122364c925e5c73f04d92ece40a81c49763037c12f4ba980e20c4c05f4b23808a0c7c6b64b0f80960dcc1634afd8b921c942f9862c88a317bc2fd8724889f114425a844e95d300c43cc8a06833b19b4203819c956f05fc4234a9580ba3cf2545c59f02d129f684190a71e7d2646028899094c7487c3a885a50f561b3c66087370cae46e24fac03f0f4614c24e3c7ab0b2e48d403f8543142e270e39b89838b9247e2483c7d706361fc247dc06f02fa089c0ff48c99daa457c90c4893880e0aaa43dc7b127e1214e03e86bf27a51f3621e82d08f97094c12a8a8b150e00a2267c7a3099d1c8e0e58d24899f00fc267472180d627d22adc03f0f463e3a296c30f0011133e297907d1f1d11d62d493e288d3117c1099147125d119e3d192a488bf1e8c911429385262bf40c98b0e8527065c0ca8af684e724a448081d682231e5c29740b18ee60282055c59327c5002e2c9800a8057)))) (q (q (q (ReplayFast.packedGroup 6 0x14345b483d502f60f7426580b107ca02345f940b19cea1fe40588822811b0bc41568be901c23a3460184f7024e2f4c40e863714d6299c1f982b511d225044cf89ef02aa05641ad85e50bc64a8408e8119011a0834109870b0a56286c4619056856b207427b8637055a2fa4070833b14da29a450a894d07220e3408a82c9087e4db414588b70e121d142f28c05135226849da88f313e20ad40ac918110711c361ae928f12921c344be85e482f710b486382b70ffa205a065d3670196139443482ad02923a3445688af10061cf40878df318c6037c0bd5367819631da0bdc3d71c85032e15680cb09ca21a474688ad115e200c393873d1be6318c06f8637055a3a3463284f7103a049c6058cd11722064c9b38911122e28544d288d12541049e08f8cc081970ab462880dd09ae2a8454e84e510d20fcc0a48e8d115a22bc63e88030e4e1cf46738c7b1222245c31b88ef128e26944fc85e502b2178c1ae835b0e16032c02c80310a5612e414e8431085a062c26283e50a1a31c41ea82f1055624a447188b9024e07440bd4df389ae037419d8df3277f453c1ae438b89ee25344af838a83f301d40fc50418dce410288bc04d222d4d863a9828aa5574aac5df52e3a216003488b52518bb2347291ec4f7246720741c8515f812230b28adc7370c05425e31c8158a0af42441554fd58ea607d41454fa58eaa3a1a6fbc11520a137ce26b8ce71b3922fe45f809e9bcb37cc6f283011bed3a4648b894706b5392627b8da7923a367a485c24504761bc410142ad855a21564348cfa884703c41b8915b00510ae62119396855b37c45fc890b100621a48318df105720ab41578bbf196a1cb406f863710aa31dc1de8d3b20ae32746d38e3d9222245c48e89a50bca1c241448863183921566f8886920c632d406f872d055a0abc42a8da7a6ce062c251843090ab37c44349063196a18dc156891711de055408a811f183a1d5442a490b90d20ae415684e111661ce425182af09c234c421890a507ce0df402481bc90ab410c26284a31a6113b632a87470a290fa61a183bd06ed0ae66f88bf915a62b5c15684a1055e21a48318d3122be10c465a83e9031606d431b872d01be32e49b38917134a334c4018813101e178c3c785450a521fac65880b90dfe155c2e042ad9be20ae415684ed121620541b884a510d205246218bbf17f232d404886370e5a037c0ac8da710aa392447580c30b5616d434e88f103164d9a276c4e1272e108c2764dff977e33b671e8bf892170ae46f884e1094a21a473e906311661c9c42acc43177e2fe465c8cb50122064c31b80df26ce40dc0ac4373921608921b2c72b19d90ab615c84e107e6334c409881506ca4e5c683907108460ab47af43659be237fc66988151d210ab61a7836506e64f347988f550f4200fc156892d1402215442e883d0cd23d8444a8f5a9d2305246218bbf17f232d404880df1b9e390c7ac8e7f8082494271ec193197137fe25282b89bcf282c3184d75993a310c63b8e7f1d2238f408f82e7183a210e0ef921a8a17142c7da8fd51bfd142e6f382fd06063e92276c74120e20dc445942b9a4660a246f89233057213b469f9057193a35d45df8c1d0a16072c77a806f212d13b66218bbf10864d8215cc2b909da48ca421cc4309c2415c38b8843000d48ee1448c1c89db4efc2764f3f8dfe32c2276c13f10d2457c6f88ad315ae0d0c270886f115a4ea44078371099a3cfc8b184eca4670ae46f8814907b133b60c9825c89db4db4410802905ca0eea15cc2b9233613b2421c80310d222ca276c149057213b44218ced1be235d66218bbf25c63272676c343247601b403883b090870ae48cd8df127460ae4276813f068621a4831915f17f232d406f8ad315ae0524721810b199e43dc00b882113120ec2276c2b9098a141428084ed0a1737c40a48c43177e327491e8c1c89db0ae4280850509da13146f884e1274633b464e8cb9183a2fe43a4872b10d2418c2178cb50316037c12d8911122e24744778279038e074c65d8df127462fe406f86f1048618dc6ba42b98572142a20bc4cb082e0dda15ccdf1098a13247a98843246621bc74684e110d2334c67d842d085e203c14a82b9037a3a2c01380191aee22848e18470a46737c47a988430a0613b49d18c4318ee30745fc811f1b3e247c49188f111de25449198cb510d2418a919cbb101be12cc9194843988631dc64e88431c791f4e64e87d3177d37c624f93c09bcf379c17b8df0a7a3064c33a53cd8a8a49f40268374a79713fc28752a190d2334c40188390bca1f8c38492a111414f1e3ed882290df1384437881311594f0606284e10a1e4efe26293a989c221a4669836b08594e7e4288ff986e222b2700c2e9263a363c3eb8e011fe20c147fc53938596461a9bbc81d17d54d9e06f825aa47b02440e5847d1dea48f46e8536188fa32729adc13b243541f62ab862a90c3197443e886120f94d0632a8514a47713847ac923aa633302480c8b84a6031bc43664e178ad6385a91dd3df017548362f4807520853d7605d8f590086099a7acc0410175364e38887150c61244e2e486308fa70b2c23e8fd28a171f4c270850b18ee2b5c0a48c431ea634ec42183e509a2244c23787df05d601dc1af8ccb9d12047c60e49139ea6210c1f2807b05d61f5c7ae8301060a3cc46e782b9241a) (ReplayFast.packedGroup 6 0x5246c5810f18f618dc4158e6d1ce21fbc3284d8b8e7a24544ac8917128e037426b8c79838a22bc401885106ba12e4206819710ce31f237bc9ef173e123c96e45c581ba13e43a48aa3153e135c13d891f124623c44778ce7201e451c12c815302aa31f439385c90316064404186330c722e7c63c85350dee42546c586030b7a171432c886d101a1f543c74e8586760e4427b8e85123e037426b84df1b3e51a491594738e724d12a34c4df122e251c1ae8803101607146114391872251a462e48a990ce22a2a2ac867115551365df92dd832251528bbc80311553a1606e945c872351a40468c8928d20fdc5fc8c7701ba134c1c8825903222efc2568c42872313dc19d80dd09a6244448b894d128e0d74401881d10160e4465a8115038a398e3aa84bd20850fde5fc8c7701ba09240a483d7067613dca3a873d28e651341fb91772896398a1fbc4f706760374673900f0e06517450c92dd19710d5e1ff83f71d0a0d5a96ec4f7103a22dc43392dca2ef037412484d3011a052448b894706ba200c455886722ee51dc0cb8cb8a8ef512c76e51778092479c8bb544d89ee0cec12484d3177e3d4c0c8944ca8eb13dc19d80dd0492134c0a4810f1cc6512c5d88cb4a897134ca25547386760374269873d038a22bc401835d12922464673886719712f360c88197179951c69a1914f19e151a6a349465185151a6a34946517ad51be4ac8972a8db200c40581c5180151a627f808d01ba519461a8c2d067613dc40e945d129e51a2a35c4f709e631c2a32c4a928c951a66fb8390a8cf0cec06e84d704920d7422189490e062464807546589be4f2aa31c8031016071463d54619006202c0e28c92a8bb135c12488f1128623d412c83f906ad476e27c8749078613f416a848f28ba249450f850d097e130423691db0765517e3f78334a8bb123c1e184f90e924ffc13c8115038e33542658cea9b0f361c48a545b867631c2a2cc47b1939515e1ef8c9ca8ab391475e91e9809247a2a29c3eb19d522a637c88a8a8a3123c062544f89de20743a29100a89b0964a25c911122e25c44a39444a89301149d2544788da0b241c6544589720fd41ab543f8f6650faa21c3eb09a151063d682c491db24fc476543f808a0b121c9d17d27fd0e3e1c984b7071d50f644281e91382502c98052dd8df24b72a1dc8511145454e0f4875122a550e64ab840aa86f1354395819704b936062788d80a86b1be44515433922a2564204496383a61d1c226896304f150464ac8920a42b4854641847f1769485623e8479175942e664e84791911215e83b840c856f0dec1bb804b24290ab63a4827883ab0084009810a811b215442b848d09ca023439e9334811b023442b90b902920ab427283e50a0207549b38ce510d20adc45650b982920ab404684e510ae0f9428081d510ba0ab40a483db1c7a390a0ead411021242e412a81d4a823012c024842a90af02341448856a81b317460e8bf9193a32d480c917d1a3d215e43484e52782215a71ecc5d01ba2fe242bc2ad28223174156940d20e24d9ca088857011a2efc5fc8c9d196a1cb440586371c7a347aa18cc1d177e072c64e540d90aa0524a065411811a13f442e4e4f9c9620ac7274e51976a329c91a8bf3161f064c6d5485d89ca127c2874857a8622c3c60e8c9d055a31749d18bf901ba081427283f3029221a42528e511c8a390c1ed82f1090a25ac4ff876919ce5044488476990ba1da442b54118e9213c448e8a1504f2504422081d3022a22bc8ec88b719761c5439e8651103235baa18c14927465036156810f23431cf49184b0f811a13f46a441d5a34207520a2c145161e1d5482d93d3281a205c3fd862d141a50be31885550ca150b63fd8630a8572de40488c08a83f00340de541d89ca0474459541b9d1625f2a0cc42f009e10b20ead41f03a9505e00b800d0219503e08e88aca81b2c3c3aa85c90c621c943608a0c856f45ec21682b7102d50260118015021142e685c810904aa1342a03c74909f209e2a02c04117514ffe27c9410a7fb052408793671c894fde64e8bbf08fa310a9fac7110e2a379e6f383ba92270eec5058912a7e718dc0708158a7e31eb43d4843084eb054c9588274a6e34dc41da50958a6a42529f4c1c708914f8e1a4936ca7c30a6414b83b2a7bf17348fc53db92c611224bec42b12fa0b0a9ecc74919b94f5e43c88b6a7a7207c410878ea38f07c40f58028a173132c1a481090092471a15cc7372171023604684a30571460608793671c850ae68c084e5055a05241e88869057241c4721936727831cf445742b9855a02340a4886909ca0ae46698601915e1804087515fa2be2e7a9b3d0c717d2037c63142b9857233ea9a0cb6901222f5a988cbbf0122310a950cb91012230a291acbb5012230f27accfbd00de3d62911c3dd251d460624f808ca223200c45650c781ba444282bc65f0e4939d63aa905b244537ce4908d87918a087a534c0e11981299e316862b0b9a4c420eac97d03aa10aa4f7cc0d173e4064638497d88561edc21748c380fa07fa370c3e51b0d023642a808c856b062c9cb417b8e8e1b5c9a04127823e48d46cf411d885a1ecc81d41199242231410d40cb8dc21342046c0cb17f2032c43484e5115e1cf460082ad17d203840a4810f0e4e1c4445688031d1a300c5f584f7103a049c5e984ff19a2)) (q (ReplayFast.packedGroup 6 0xe0e3a293d6867f0cfc1c18c429307329c4c18ca887070cfc1c18c769c67219c83145c1832a300a1c1ce33067e02c45fc808d191213542748bb3196a2ec448a8959122e26944778249193a0f7ca35891112e2257ca398cb9032e037c3968149103a18dc0aa8159022a0e0c04187551c9639c42e087ef011232c432885291fe5170625684e91766170419a8337101e2adc9e38e689ce313a4a398cb9176632d464e83df1ce20c543f78089196219442948fe09ce312b42748bb30b82200c1b5880f0bca0ccc9e385c7211e18c22e0c4ad28e622c4456871510a22194207829d0666423c31486310ca21f6c37f90990b8200342a24e4b993a0f7c5df921b28b24fa2719c0b1067e13a45d98df78a0602345fc8c89196a135406f8bb10c6e245c4778df702a90e2e15880af066d0cfe19f8e33187a023461a83df185a13dc5eb84d5049213fc05884db19a22ecc5c28c4b1b32064423d80df1222245c48a897111de25642068851115e1c4431b838b07060552719c4ff0162136c7198e4389261432719c33f185a02c440e84f7011a30d45eb84d5049213fc26d825119a2124c5d98b85189636640c8872d01be18dc4888917122a28544a688ef1362055408a8fd5189e0a0c3a288b710e6332c4b88339070613442309473189a06fc33a939f1c65332e25c83dd288d215e0cb8856998b0104085433f81620f2427f84db21f102c619f8c5d067e30a405884df0721312643390408f6f1edc64442418df209023dbcbbf1c8606448f48eba867f0cfc621833f0f6e2fe2622c14923011ede19f80b1029203743db8c45021e390c144940d198a2efa504c5770f9e2822622c7b7067e392c66580dd1a76390c39e84d7011a30746448c9d188a12b43a48f531892247c4788ce704b232e420188671ebd392e3db833f19963114662c4ad01ba307464e84f10e9233144888917123a23bc13c8d81038e32ec3788243010602e40ac8e418c7232c2662c4ad01ba135c7254c4989e2172413c8d81038e32ec3a886f113861c9411f865f0092070a622c0dd09ae023460e8c89193a2efc80c8191123e23c412c49d18e7a27423dfc1490f7d1ede19f808d19121edc19f8149016203740878289092e4ff416a8e411892081421b8381183a32d424184f9101618dc662896900c63112624c0dd011a312439c81bf1bfe38ba722c1971c5d1ede058833f1c8a0234644814901ba125c0468f531c863d0c7388ebb08060ffc7af87b71e613d0e24b873d05aa3122742c33128920cd2739c867286939c6a0484970e7a0124084801f0042070c43388a90df222ac3f688a3101a35da722c33f011a322419f8ccb01620b5439e84971892037426b8e45183a2b5c56984f90e922a340e38279123e23c467382591972100c1ff886711520c847a14e45892e052406e84d71c8a502460e8ad309f21d2454681c704f2247c4788e4b99ce096465c818b11521be41968244951b125c5468cea989303740468149289a2efc6248191106e18e465887ef1d8e47a47254c4981ba135c5df819104b2245c48a88ef128e25640ac944501064aac3f78333053a103c1ad885122ed2a369ce84bf1227220c3ef47bf821e390a3dbc7b700960b1a19fc0b109be0cfc1c88bd6867f332c05884df0722302427c80b109be332c1c88c09151a023461a8a9101ba135c4898c4b1b321cb440586371222245c48a89f9123a23bc4a389a512b2045408b811b27e60d741ad85e30bca00cc19c84b9067e0a942e3870b1ce2312420087be9ce3065c7398d8b1899312626f83911896135c27e840d10a222bc45687110e7231349638c4925d230f46f39319234e12ac84249139812137c39e88af1226339c738491389be1cf44578851038a200c06e8749011a30d426b84fd1222245c48a891d142a251c4ac93ff04f20d7408a8339097239cc2068e85187a36042208c4f116e1d4440c89129d0b1d2448e8279038e4ffc08a84df038a2044406873d115e2a4c547885f0fbe4b049e982e320d939ce0cb8e7190ce31326c5c739115d332e14480b093d3257c4b8844906720b241d8439189fa4d22058c39101622fa44f48c0a98f302346298be909aa4d9c6318a9d976218dc81c49e998a213d40468c5309aa367c48f88f1176250dc6318c650e7a219c62e88cb89be22ba058c0b1119631da4e8c81110ca22aa465c0b107221bde19d814907ae1bdc0938bd28fbf1cf40e288af101a20444ec46f78292037472192e31995171606e833b28ba247c6cf40b1872202c45e982a317d502c61c8808d0162129e6088c6b05470cec093c4f5024d02c674280b109be129c06e82490722303427c944b067e12e448b89a5128e23bc48885c50236045c5508a9d185a137ca31835b053a0a9415184010dee31ec396863727e617942f1870b0f7f1d2427c8911123a09e410687df13d2232c48b88d11222285445b88390f7e16143f348cb903622d44e887708fbf25bc46581d109051bde26f81c51022203439e88af181a1d2427c891d04f2071c50a8477153e217c89186f7116e21cc2208c7105ba11c237bc7eb105e20ac45a815901060ccc3ef8f9c81633a141c88c2d09be02c4253cce7201e31f439393448163037426f808d0292244448b8915123a251c4ac86f7094e362c63c810f18f6202c0588e7298f3135c39e8c789cdb065c2064d8b81ba) (ReplayFast.packedGroup 6 0x32ea42bc49719d51d968388c1d029231dc885811f1d12350c1eb418981621d940c4484b831610320c4ccfb09d60e44254947326a6212c9cb81a1011a4cfc8388ab7276e51ac67d885f0f5e0524211848f03122a7c5518c0d18e2078440b9125282e1df43fc87fb109e31fc101888910f2074c782484f8ea250bc6b741e189d603cc427418988464e5c0d093b720e213aca39933f100633ec3d78149103a215c40b81e1224a1fe431b8e97023e062242bc08d267e2adc67d885f0f5e13ac40680f310ae049c8c3833b05922a6c54b8f8700521fac053833290af2a04542884f8fbe00a416fc7eb014e0b7c199484b90a2108c247884b18e2314463e8b9f13de134c0ca847b123e255c206484b8846123ca3584a910a2212c6058c2716f2305c269833b032a11ec2068d3d28dd212e0938d9f09660cec48f8c651722315c4ab87ef832a1c3623d840c894f003c00f81c0891f12e41ef8c17024e31c2211c08d094e314a0c4cc0b0312309a0f0cc630546308a0c4c4d306761ca4070870c819702c4046848f03c24cfc40780cb15a62b5c67d87af09d61d0412785570f1e1fac21181890a0a0d0c26884192069108e2569071272e4edc55b81a10845062663b881d15ae4cfc67d87af101e2b4c3a085570f1e13aca398c89193a0f7c3308cb50c6e05245df81891fc232ec4408d430fde157487f881fa72e4edc0e047ef91361bbc72541e18162032c247808d19124cfc67d87af10a213ac3a08661196a203c5698ad728e6155c24b8d7719721e3c39487eb05ba229c23886d3038e07840fa8bbf1976065433a89b5121e087404187dd866a0dac199448f8162032c569933f19f61ebc2758741049e0524a39885f091e05140468c89193a0f7c2798c5d09a6200c0a48c7707ae0cec8388d390fb9123e065814915a6093c99f8cfb0f5e1d0442f84eb28e602342818145191231742698ad315ae200c0a48c7707ae0cec27b881d091e1f7c3c78cb50ff21ff40708d7924461342247c4970fd60b7419a8331008a0b1a065d33f19f613ac12784ff279641c49cb8511091e10641e183c901951f7606c928e8f1b250c47a83fb06b11e2e3aa824f20d21cfc4d385c920ba39d2330c4e91765155e274940287df13a426843e989aa215ca1b43af98ee307465a811f01be2a720abc083017239040ab43ada2fa34da1d5d2e508110ea623d844c87271354124946e867f41dc69b41b389aa0644a198d3681eb31ec27a8c22816303d419f8c4325ae02c207ac33f016238cc7a180f4831351645df414387da11b207ac0f5095a13a4a3983bd011a06fc6ff8eba81eb050c0a483bd068602346448ad709d22ecca398189022a06cc66a83a906ea03d4008800d07250ea62748bb3077a052414a82b327a6217c45691d9156e19446d140f5903e20842748bb3077a0d0c1f4837510260754085878f002e217c45791d90e2203d490886f110fa228a0d9c4e9176651cc0c4811515ae05241de8343011a3fcc1da82d703660dd41d48011072702bc024890a83670ef41da82d9052e13a45d9814905660eb44078ab70f1e368c42f91d90ca106265fc8c1d072632a20a1c4e902920ef41a1808d19122ecca3981bf15ae050c0c481b3001e0ac41f483751b3a204c9f28cc510be0cdc89887ef255506ce1de834315ae2ecc046814903660eac14a82b327a6217c4568ab71b4619443f791ab0b6a0cd21d5c331065e36743f78017017906ce40f8ad706860a5c1d582d703660acc8708e690f1a13420d9c3ab15ae0234a3981bf17660ef41a1814907d20dd440993e521ea217c268884b11421fbc18d878a83132ecc1de834302920ed414b82d90312003c15883e906ea203c4098cc50f1e0cdc42f87ef115e194438891f283130ef41da82d905ae0a5c0d984c506863354a3981bf176605241d482b3061e0eb455b880f1b464db43c786510052198490081890dde07f21d6c8ad22f227621d4c3bd076a0b6414b8bb306860fa41ba880f1026042c3c780d110be22bc388862d0c6219442cd91aa82872b5c0a48bb3077a0d0c0a1813d07520ebc1d68d9d052a0acc15893d322c61e341f743a982922ecc09e8ad7077a0d0c7f983a913e63674262829505660ac487b8557101e419a2abc08d28e606fc8b185570fd61e3c42f8661109e062443e81fc8aaf155c19a43a9976651cc09e808d037e0ef40a4829705b20ea487b8cc5002a0ac41f48337101e204c3f7878f10be1e2e955913087530ef41a190671a760dd440788130751155e0368149017a0234a3981bf22c61e2c0c487190e3e19843c785570fba3d7a3c5c1fd030a1d442aa86ef0d8e48046b943a9852a0ea4268878b1cd13fce1de82d50a0227ca7f6c59f01793f86279838310f2073c87e4fd589e64d7c2294d9997de037c64940f581ea03446cc4f5fa25608fc5df4f4385120cfa1f7c3ef09a11e2e3c5802707e139a616c830f06161e3c42f8e689ce3007c0854e69909622826cec375198a0cba6ccc6510c510cfe19f8d9d18862f5c0468c3509aa30248d693ff123e23c46cc80b109b62eca6cec0b11b3a1d945fc4e4b8ca23fb26cec0b1067e02346ce8c1118d613d46cf891f11e202342748bb319262ec425981269b3b02c419f8d9d18ee38ce3b280b09b3b13dc3b284d5183a367c48f88f1176250dc65a8e33197132a626a94371b39))) (q (q (ReplayFast.packedGroup 6 0x4d5c456414582a6032c04681490436322461a84dd19f651cc432885f04ea320c15684fd27062eb490a8091028a304415a8118828b4cfc67d8741155a093c0a242ad82920f540c4842284eb023426e9473192a33ec42f8865267e1d046298c35155a2ac4127814909f6124c485938327960f545d68c1107ee024427c874909960fac13a80d901c209bc649818b2186210c0e382791242231410e86db1e9a18f46484275921613ec0468c53155a2ac40a493d3055a09e413a8923022a23bc1dd93f305c61f7c64942ad89262ab455881c7039a210c64b881713821fec1ce844a8437054c065808d0292086c62183db18ba0a7c67d92c51e61086e12780cb011a052426e821b09fa4d4c9c182ad18522a5c62b92a1172248543a08cfb267e51cc432885f18ca065408c814518150466279874903960462156d38309ba093c065808d09a61d0467d933f28e621444018463053e485415680d904de062c20c841109a2256c19c894706b10ab60469215053e134c1ad894512b2102c1ef9235055a2ed2231c85109a613741278c3d170a31341ef847b032a10344ad8947272e41c420c80d91e21112e9e9884e8233046413c43f7a0d245ec26883951afa47ec88a801d004e0c1e44281fa855b0ab41ad8945129224fc4698307106e4ec2156c831106a0c1c47693b084371374065808d02920f540c4890b28d633ec962821b1852314462b93931815086e10d82a3853e3cc210dcc2d054630220c3c8512221054e1fb80b1019602343008c8918a62fbc27e84df09ae0374a399461192a001c6738911122e257c477894711a20d741ad8339096e12e426881531906061c64993f30c6e0c0c17a8839116a0bfc2254187811a320c5f78c5309be51cc64a8ce71222247406e80b102921cf445788470832007c0088019030e042410d8cd1175a02ec04881931b49086e0468c111b0217248848c9682a713f404684df0162314ca30800717de135c06e9473192a339c48b894706ba0ce4268835b11de2ab455883ed04360bfc0ac815327e618cc31c8115192632444e887df27a641f210dc493011a314c26f946117de135c06e9473192a339c48b894706ba12dc19c835b122a231446888ef122224740588007155a2ac40a4821b038e210c0878c9327e618dc18182f51072398445a84631ced086e046821b175a33441568c10843702440c9821a8c030fdc05880cb011a05243df860117f242e41ed8c5d1c7a327414f87b707be1bdc65c88670e721be4455880326ae4cec72a818b021e17fc34e46f789aa065ca198ce68c0302c427e84df28e618045f48c5718ca092426a83df08f213cc0cb943707d2244448b891510a225c447788d112b222b445783390812200c38887150e7a4d9c6318c790c6e04540ac83031bce206441c460189be51cc27e80b1011a052414f84d310ae51b45f98c03000e0f7c23c8601218e274439e82c1115e2144205895b128e0d6419c84d1108e1064008801926d212ac9a08b69017606546d6460188f20f7c26f9473180651b4269829f09fa1bdc1ad933b26ae25140ca895916d2102c25588510c02395a42bc4d301620a7c26f947309fa02340a480dd0dee200c1ad89451292256448c825f238a1c9c1ef8479115e214420547bf8162032c046814925d60f6c62e8e3d0f7e0a7c4e882c11e61210e26f849312261f7c3eec2e308e11bde26f81c526fe22b40878717258a219442f90691cba209c4058e5f15ce4f4a2e2c7d1114d0fde0a480cb07aa02341fb8c8918d6314c5f784df13de207427b946128ce320a1fbc0cb02920f5405883f70dee137c4f7947328d61f74255884308f2315c5f98c710b8a305a421c4df016202349fe81c50e7a4d5c4578fb110a20a7c42b47dda8e602c40469215037e3d4c62287dd0e7a4d5c42188ae8def317437b8c7693df137c485c4fb1c850fde065814907aa02c41fb946b12162fe462e8c77193a092426a89d9903a269e19d88f8921702c4046814909fe137c668850d28e648540df87dd26ae210c457873d26ce043c71a8e55080e39aa421c8511132215c14f8ed11f6a2f344158beb09a6210a42bcbe918ae31941ef83e890870a7c19d8d5d1da223e45e68bf28fbb05240e288ad26ce043c44c8e67106239921fbc08d0292140c3ee8bf918ba38f41fb84990f6d1f7626f8e428ecb137ca3940cb85e2032a36eccb9032a103233ac13b108600a228ac1950ce9078619d84d311e9062626e86dc82ff16d48cf4157a8d6367c4f740cb8162032c0c48c1d15a62b5c99f8cfb0f5e023442f817f095a055c0f0880f077a1e3c3f582d906622adc83841e1983a13e40bf933f19f61ebc42f81570eca327425684eb28e632e43a48803029231740f08cb5102e29a43be87f90ff604544278cbb111221e40e986550a2a1b4c36a92ad114d07862568ad315ae4cfc0469071272e4edc55b81a103c11d962759473197233ec42f8c1d15a62b5c99f87af05aa14043b287dd27a63fca3eeccb51006317440b8a690ff20d2c8324765895a13ac54687df12261fac453822b272d055e25684f915a62b5c63b811f024e367c8c3833b12460b2462e88ef101e055c3c787eb0fb905fe2759473197230740468c8919f62efc0ca9397103e00640be817f03021d9442b8c9d2862516480c8ef51242223c44d88c51e0a086c43c92ab2272) (ReplayFast.packedGroup 6 0x2f5c6148c2d187a1d2426a833b103a0f7c88081e112e6313c50c894f12b222dc1c68873087e12ac37888a309be51cc4288e6d18991716a3587d30b8a2f4c5f98be910962faa2e2ca690b8a2a0460645c589aa0fdc40e8a850b8a315c469c1191721171648d84d5053e0cec47c8bb50b8a200c1ac89411292247448c8cdb11a650dc39e8982950b302c4d38c1695032e7c08c8c7094d330246148c2d109630f2510c4d712c70d94a398c9492b74e1c1ac493f8df20694122491b8e2e4e44003490b8aba1b422e2c4df03221354456937f10a21c9c19f8410881f210c04a8b351642242c207847908fe2cf49c48b0a881f025458d8b35081e246c59e83df127e13f4844411987be06442e2884f05ea046249fc095167a2c84595881d059612bc4278b5516161bc425592451fa5246e4f7840f812a2c6c58b8b21166a4bac59e840f077e13f4593829f0b8a35245854913832e50cca1b45c587be13540c8901928221022207c095166a2cf41ef8b2116560b2c4278b0b012a2cf45908b2b166a0f7c40e84af16aa0b2c1ea84ab0de249147ef840f1fba203c41188810b89213e27c81cb109d242e421809516422cd43aa890b08f211fc59e8e871615242e3aa884312160a2404a8b35018a13fc5908b2b103a13dc2498b3d07be244a485c7551086242c1448095166a2cf41ef84f309fe2c84595881d12270b2c0a2490b8512210c21183d4908712a442148ed8eaa13fc66b48ab92222554455484390860312469cbf3176a32943968d36915713540c88d37081a1c9c42bc851115d213e9ed9018909720743a4824b07be13cc0f0833b1432247c4254843895202541e7946516361d2412583c9164e0f0c595833b09ee207459a84d310862cf41ef84bb12f623d44928a211097253c45b838d088e09e2423ccfb272e2144425484389be4a3241ac1e505c211c23f7d12f2576099a3e9d215186a2e1423d8c3c85bb0b7419a4469806611a23dfc06d25c202f23dbc49705aa47ec66a46f78c0207e2364d45b18ad18f685c8c428c03007c00c81468b83204c43288ac896f13c44b144af89e621e41c190fb261d124626a848f8e564b4a207c4ab1a92131406293a90792131c26f947325ae1984248880326fe22b438987110e2a103c25788351062123a257c2e71b1e01ec11d448f9fb23f6c32888970b6e0912207d28506fa4a8c0248e7087ef09241258bd287b31ce434b4357a67e4e5c838880305cb062c9ca418383b6514a0a2c5e92086071c08a844925ea0e3a089c33b289d040e124944b06ae0982065c4e71e7902560468095019630d40a281491912136c3308c930c6e044c60882e5049e1d0467d933f10060f64635834309fa0efc9c184d113de055c5d688471906040c04880190306072c05d8dbe87b31d2427c881d1b3e047c8c3892319ba234417e883885cb02346088c931b32062496b8c6a831313e46cf811f0ded044e04686611926136ca398c950e5233440898bad17de3664048819302b240dc12d41139a860622078cb851812072c61e40b189fe3ef204ac145019602c456b8ad30cc213a4a398cb5197202543a08cfb267e155c4328803101e1e3c089834307b20a2460e84f91a86055c06c810301e2330408a8821076a0b9401481a1272d0f662749473011a05249888d43096d055e137928506e9044e4288cb50c6e310c63b84f7103a044c0ab8c1d0e92049c6cf811f230e12cc25c891f19ba0bd417c943882af05241ec8fa51ae9044e63b84f702920f64046931102ae044c1fb8c1c8227140c089415798ee310c2578e010fa5044e8388f591b9d02560a28661196a18dc27494731972032c6218bf9049213545d880df1222245c48d891d142a23bc0ac815501064c4404a811519621bfc0ab83430226307427c874904f2071c1218477093232741ef8d8107d232ec42887510aaa1b2445741138e5214140898cbb0e8a195438785c70eaa437c6f38c9d10320ebe279838282af32d431b8bf901be13545d8891711de05649888149075e0f646fb8d74816302c40a2840f261a4b5c0a284db12160624247946b019633ec42894730b8248d48af942b02ae049c8c3891f09660b2c4ab8b850fde31322e0c0cb028a136ca39808d029212de6e7881f00323d72207c1451a8602c21fbc749023e3372058c1450162136ca39930d011a06fc1568eba81eb3b7c98e8ed8816305141df84db176602c4065947307ee12ac66880f50c0251ac24787bf09aa32a425b8911122e24544a688d112b2170423c82ff05f20c142078c708b832ecca3984b70c7a17043db88511ff238da3dfc0b117d62fcc9c98bd28f6f062ca398bb30162135465485c1122a21444ac88ad08120dc41b582f523d64b24730460189b612441fb40f58c0232a431e8911122e247447781590c6e03d463d8d9f1845103e40e84f7071a0e3c25c814f081e061c41c46f7a562331a31ecca901be244407a8c7b1b4e308a25bcca9032e12da300cc0117d62f4c8c2863709ee4f622e0cca907d212de4888c7d1c92309a231c4f71b3d0fde26d9473077e2ecc058808d037e0ab421183f71b5639448af881d05963b2c98e8eb887ef02c40a48d8f07ee3ae4717910501be112e5f582cb17e5108e26d92e8883321441f443f79cfe3a82156c2ad179a2da2156c1910b8109d63a9915084374e342874153a58a)) (q (ReplayFast.packedGroup 6 0x2a8e7998f4905ea374254ec73125b51c7e38f87150d2d143626c86c90a192a6e39b8696951b41d42994a8599ee22145054a818cd247c2534c019283d299e39786970e321d7a510cd3722fa336a507c6431de127a61f2848b260521b643486e08b9720342e54811902221b445949d989aa09724d3c0772791260e1818ae892e700c46b345c1849e33f2278c4e90b810ab627882ac830712540c1496582ce5012449c03b112504f609e93e292c70bf494d493380d624ca0c6c517031923e627788f892b74f84667495580ca43724a9c0751dad23d628b8a0e91a701f49b748ab8d7e1fa2427c42d244e10aa423c4d704bd11762e4845c90871bfc37885628fef062c11d47ef823e45d23f4c07d0ac51f4e00b800d021117fe2c58b1c888b17fc22247a58ee6158a370c4e511651b2626284bd0859180e00f8011021917160c081bc898f1d0445944b384324a9a258c4d921dd12be12886e0891f017c6a744798f56150a20bc4e1082d117639e8602889703ec0144147801e00340a344498f6214f2222c7b11b29110e0398045017d103e03387cc8817102c221840f05ee0c0c6f2444388160c1417d8de4881f37a417e8fa68817102c20782f305fe3792207cfdb05ea3822205cfb91f560be46f543e38ac61dfc33140ff81fe2f2a1f0c7c912090b7624c80b30fd60b721c1d43722fa36021abc13503c50b9609a93ae855b1d1c0e9827c84cf172408086412191061e05993aa82a71ce4a2a414581ca202c7488d1e82331d2448e8a15129a09e445b838d038e4cc207ac50319b1038e072880b28e1036e421809501b613740718b3511da420460892d909f24ba49898c3518d6320c165881d012a2cd45568ab118a603c44a88a1d0706325c3a88cfb267e41c43d7885f102e1df43fc82e91fae05ac0ae8a6681c7036c26e8843012a03d408c80e325ae2cf41ef8b2108f213cc595881d059612bc5aa8751028a2c6c0a9844903964cac5854153903a0ab20a2c4ff0289046607a80db09ba210c08c88ed21024b64a3583e1018a11dc0a9818704960b94133835687c313743f792d92102054c0c3824b05ca20741ab826708f21b2462b8ca5053e134c4058359128225341c6933f20e20be417d81671bde469c6f54267903a099c1ef8123059612bc63384ab0de249147ef8cfb26664cfa1abc7d306ad0b966388c5118f6202c9cb82e520e10d5e125881d04ce0f7c09182cb1722072c22482ad92c225944ab8951071a12cc42342678d92315c652829f09a6202c1ac894512b233ec9cb8851264d061e6058c0d182e308c14f84d301e20cec405895a82a7302461e8c29189630b4125874909a6202c40e93370885046607a80db012a046459e412389e6134c4ec4119812a210c5908357164d03d69a980da81c703f41e68267211a131c1ba837b009e4c6a06dc843081e23b41fb92eb01b630d46088bef190613e4071930d01b603d462984db081e23b41fb8843186a2fbc9758c83182213e407187d3175a406448f88f1020631ac27e813706860ec4164884f0962258a081d0191246254440e82cb1b1a213a07ac40f11da0fdc06d8843186a2fbc9758c83182213e407180f5261a2eb207ac0db17de135c20788ed07ee210c61a92eb1906304427c80e3155a2ac480c891f124623c44a88cf1192619040788c6b026e4dc441084df0fbd03c640e937281c723b46088749155a2ac41e683c718a631ac26b881d05960cec1c684df129e254c4a8946111e2250c47a8925143a0d745108383116e03945d68c9710e6111464984ab0de209f432085c90fbe229c08a87d11add036e06d930d01e2136c97580e31086036c96b8bf307be2f5c23c8beb26ee112c2578c0528e606fc1568edd08ba3b62078d2eb01c62fcc4218bd708f2103c06d8be9053e137c0a980f109563ec2078c4df17d2134c5eb829f17e60f7c23c88ed17a613e41fb85c516d213f409b81cb13d22554204840b055a21446c540e381b64c3407884db01c6036c975840f11da210c08c92d70fa6040c40e82cb28e606fc15680f482334bac5da80f101b6064426d9473037e3aea081cc0d02322e7a078c0db261a038c06d92eb081e23b442187d309be054ca3981bf055a040c0788c5682070a7c76840f191a6302a071c0db25d6103c476884301c6136c9868c3d07be30243e98b852032247445540e3881e210c97580db261a30f41ef88ed181213e426a83f70fa629a45c280f109fa04dc4f484df1155036e421840f11da4bac1e683c70b8a51ac1fb897301b62fcc5f48beb26ee134c4d340db9086103c47692eb079a0f1ca3585c512e6036c6388c5108f20f7c14f84df02a612ac54f8aa309aa51cc63e81971da610244ae891925aa123c63d80d90c821cf43ef8f39115e3d3441b92270fd23ee206dc4d51086103c47692eb079a0f1ca3585c512e60fdc40e8a8509be054c06d8c5708f20f7c16584af18ce12ac37892451e91036e26f881d09aa51ac14f833b11f22b0455d8abf157a12aca398187194e065c395810301b2039406d80e3194a190439e81c50fbe3ce44578f4d10061eec428852706b24d744a0894507c60f844a689b1246619e441b81230e161e9446387f71399061e55e8ac109aa3eeca398ca7032e061c96a8ca50c821f7c79c87d1106e3ee20c3c917122a251c4ac8359030e10424b9c3f71812) (q (ReplayFast.packedGroup 6 0x3696018805b013d368e0be8227008629f26cdc5f52579357e1de83c1017d282610c8a08975701c418d91b4974308245d08b6d03a62eaa6a7cd2721ae31fa67fc31324512fbe02e8bee99d702f4021826e99cb059c8b34c25862e353a60bc329199d2b8600a863f0b921cd4127874d0e4a2b84082813b15e3060482e84bd20692b8639a824f0c0e1814612916e95af195c372869684b7064c12d4ac58192357a225c29f06b503be00a80ef089503de00a80f723291a3e77a8dd1040e3af2299c015182e00a407581ba8a4b00543d993e48917004489e43a5997232ec36b8bbe804f122c9094015802a009a011c9b11345005634780270e9a1ccc011853320b61d8400a85250c860e945624ac186860f041db4ab18a0a4b2a528c88514a114ce299802688d30bfc2344a938d5a3d5a118c2312795121e27d848694db3d447d083891d310e961d280268f970f1c4f7436589ae0d92243c487249d148e27c8cda803b115c2684015803a00542da80bc8437086c062452189be43e21d2c3a50046148429187cb0eb23bba52ec5710b1638323e5c3a51b36232c26f80230eae416c2648cea8f0f140c2f44781812236923bcc73322691a3e37e80228c53176c2ec8e4c8c2f33ec34793968a3f02d40ba43a5874a1d3401343a58f021e1c411851f0a42148c31483a51a76416c39980268a3f1e043c3882314ba1de4290801d002a147c30b80270c861d6431f905b098634ec9ea88b119fe02841de87ca8a4b148428f85248f974f3c3e540e389ae038a52ec023004d294624b939c946315e4707437386ca064c1b94525a7f2333227ac4f51441126e07f931315e10ad62948ebe804f009c53687870ef20254518933f26264e6440b402795ae036c0138a9309360fcc6d14027804e127c17884d907e61de49bc8da3018a13141e688692075009e3b28257004e005452881bd093e136415a8ebd08fa4ba456043d989fe217215ac3d914a2062c15a8ab103222b8215ac2b507b2062c2928a5c89370f3c24d80c495e3205c99f42b5856a29b256dc4d915b52b9e434869f89ca10ba292c51f0a4a21c439c869e87b30f6456b4ae1a72e29b24bec89106650f666f782b514da0f640c580150df22bc44be8197156125f626c849d259e4de406284c5079a25f21eccae715c2062c1ec8af1272e29b40cb8ab1094a368c05a824495b70f94243842e9547128c157843094bb2bc40c98a5094533e5c7b484011e75042e7978aa280472b9c6fb8cdf15b61d3457a8df715ce29742998a290e9a005401185d101be042c6728dea9bef1ccc5074327864e0b12299c74d0f0e1e0429085230c8e18a42998d9a9bd71ccc82d4de989fe4a226f2c74f15eb1cd43af4ae79bd237945738deb1bee148457a85811f0537de28f85690aea3dda6f5c7810ef2147c5d68deb0ad23d526f5c5211ead37a66f28de90a4215a42bd8f7e9bd3148428f8de51ee615bc7b84de59bca3e4c5738de9065a3d6a6f2cdeb0a3e37926f5c5211f0137a62908f810aca1e043bc87f10a3e3e4c6f2c56b1ee92b9e6f48ae70aee37aa57ac5210a3e3dc21ecc86707b127fe01f89fe95cf37a45738df7260e14842b485811c36222c4338dff15e91ede1e281370f6d2b9e9838df71c0237941ec8ae70c8237ba573caf10a522b9a1ecc51f0a4a0f62700c5211bee15a470f851f0a4a0f646fb8669260e2bc257acaf50daa2bc26ffc5210a4a3f126fbc51f1ba537be04a8a309bd7147c29085831ee137a6290851f1eea3e042b68dd89bcb148428f8de51c2238642b38e209bcb148428f8de50ae615fc8034de58a42147c806856d202d366e3a68d9a9b9f1d343924dbf8b0a385a6d3c4d90a21368e518808d156114ce09b882288b319bc299445588b211526cfc7730efa205a6cec071236536660a580989b2b01640a7858b0139362e02d8d8a926f411c8378937239d363602f803121b1362e018820d05fe027a6c3c0c90296357a63ec66f02e6100c84346ab8e9e1d7a354c79b18f91a9e3538ef90d563e22353c6a90d4e3c126bccd791d7e19a47664d798cda19ac7bd4d7582f242426b9c567230649426b3c5b10f56276a6aec03f0a61232e39988ca9a9f08e406047c580de1f12221c59f02da110a6a4c065239531f601c8c7c9a7b08448ab4d39886e1a8c47d4d1593c241bc2a7c7c10a9d33f602f802f0426027a678d18302e533ae44d850e99cf013c92c4cd78b6a08d4667c16d018524f645a8f9e85a724f416946bd94161af467b4cc580b6083463d4cc1a34a027a654c04f24ed22ee45d89dc994f072445e4c97a48e472264ac05d029648fa649d209164132460ae91068f271e4c5034c8380a64f9a63fc02d02a2027263ec5dd0a5d31ee2c2927a98f345546224c6b91021b1a633c2170dbd314e0388045061a02fa626c75924d531163cb856b224130d63e887f0984f1eb4190836b0581305e0218d14982333dc30591f8980b064c6c3836498071394399933498031d3c27f85e89577072c431847b1be52a362e490b093ff1e8c54648c985e62322350c06f00861a824b5d0a724a925a64959254890310f4240896912d6411c4ea496b92d625a44ff904715751db63b6885897970c845e54bef8062504a5e6c20f0d521b7a5e5c3691d492ece3518b20975b16dc8dd4b218f9e43a2574c43724ad2aee42c876d2431) (ReplayFast.packedGroup 6 0x3a3e76782271e093a1e86d91bc9d0718547c44e75a3123e7a734c89d1edd36fe2c18dbb913a3e626d7c6131f2136b63098fa09b4749546cec8971f4534e63e7806b1b4624d44c791cf1a722c826bec6bf1f3135261828de28b773c246ce8fa0883f3e6417887e30aca3df46a48f890b7605b420f8f511e123e846be8d9d9ede0c047a28b23104a3e7a6becf091f421f046be80431d9e25fc4c0906f1daa0d8c7828e99073a3a3a6becfc7227608141198f0522ae19ac7674d6f80e201146b5441f8f820bc417b82fb1e8a3dbc0228b23064644ec7cf8fa31e0a19a476a9157131e082c8418ecf0d52107c729836920f135262cf8f9119963d4417b8f45164634ce4198f9e99973c24662c82d1f4132a61808f44992b3124622c7c1188a41cc4f08ecf20de1f1476a8f0498931e5c194831f06263dbc7a28f5100ce47bc6998f051d9e368c4f14bb19a9e11a47298e7f1d9d2eae03a80790d4d2df610a820f1d9e39fc7824b0f90fe0fb423744c789d6131a575c5410a8617cc2f58add8cfa1c9256bc72524d61d5c3804ad38066160c8df4acb8806084c5be4ac1802200340ff4abd808a48a2556c7d128490e261c48c952286346a170c50107824ee41704aa78a0212fc1f583ed1c822b02170c50106860ec417084e9154e39041299442954f13a428083431a76432c560449b860a49fa033c0670935096e395825a88b300f422c4a9f860a331254bc57d1b7d2a3e39c8c488f8b010c3e24a2d8ea63ae214cc2991cd1258e3978ad6904716e45d54317862e3672408c22919511f362b88d488f1b1cf440842778e9209da193c7ad064d046627b81188f13134c3c6478380ba258a081c4ef020512d625a8cca8a0f094473a44cf8a0235f20c6c03d0319044e269811282af139c0ab449b85f61f32078c4ef01e1119e17f846687ef19044e18bc504aa094c2af80ef005214ec827429b8b9219046b7412390ce44da009ca2d0f121e0c14b829b00262b4c26f92e7099e4b34974849b153e2a3c55e83f712360b2c8348823103a3f5c1e68507152e39c40918aac893728b43c4877b093528b653c8013145929e6009809494b341847a84a5589aa2ec2524c5551d0d290e33e86b887af0eec1eb40139806004a51cc11f028128ce11682390d9528ae24c943c944f1adc3314a23a6f61d6a327c0d9092112262448eb484d31d0413444479d523aac2238e82899f094427f8ed2896f1cc475d43738e9a4b420eac64f224d009643c84b6804321e41d4401b8e5e1bcc3ad4013a5f24c1c379877b00261bec2a180250dfa070400d8295017a207c01081d514862a9c5138a591d7e38bc6d58eb701be037404884ce83ab4c1c37e80250de6207c37d8013003602f40ea87830dd6158c3bd854303820a541b98a391466065c5114373852a0dcc0ca8a2394463b042b68ebe944736cc6d88dad0ad636dc44e88971b5e10046dd4373944629540498b0e83ab4c1c37986eb0dfa1bec0ea8a79003a2b2a0eacaeb1492006c012873304e207340fd930b15ba2924009801b017a28ac0498dbc82131b6c1b9402180260084084866103a93b760e394069daf0ffc749821721810a6614d8299049e13ac2684ed389be41a21d4c3df075102be05782b1065d3ad616a90c499c7338c6e28f1504263ad2671cce31b6a08347704ce38412081c703401d89fe1d3c9068c0119c6094426f93812112143c069801c9da314148c945cb8696172a766c64123c13af609a921a9d771d3431f87609d2f137439a92b31d2e40d275cc65f03da1b2a752d2a500222bfa74bcc011cfe338a341c73d102209443aa8a8d0cb21724316912d1d2e398434188b29d2f1724316912d1cc2456a292c3430a492b061a18ac1078214961d890670a4a0dd234dc69b22521a5a6f9cdf304f105ee0e6817a9d2315fc6a74e8f88b6363a744c03105ea0174a1091ce97430ffc5d0436f86de137c1ed4e87a3fa44e2740c88503d24c02298c0390a6139fe0668049002939de2c19266954f2a9c0c88a589ce31394736c869281d39ae3be848d07ca1dfc3b98d7c9cd31ccc3a784eb206a4acc9db91930bd2033400a4e6789d2155c27888b1101e1e3a732c7d11d4535763d1866b1ab939863fc87d90f1d2b8602c802d1b31230e7c88e99029e378a3aec63f0eba093c2e4874d0e621bec37586fd15c21c948c9912d2436061428188c29cbf4b44379914a9cbb1f6c1cf845505d1057e0af91069caf013422285450f6a22ca00ac015208924fe00a893e9cab00548e34675802a19d2728c01526b51f7e00a87de9c9b00549e9413b802a04ea09cc0150271256e00a895a9c9700549f24d7d802a35f26bbc0151aed392600a93b4834b00540d241a9802a06a2721c0152521390600a932892a700544a94e3d802a43ca383c0150e0d1e3e00a878e805300540144e378afe494271ac7c300ba1e6417f80311c6a473c71b809f08f63f0c94a4e378f323a3a71ac7c30f320bfc84e4c9186e23242719c05d12c62fba710c5c92155058e0b1918a9c3f011c03985990ac61b3c4e185408edb1e543b688e69c33053c8694e1782fa08ac35f88c300fa444c2818d031bfe12348624e11809e470a707c07b04fe11940db4e0d86124f0a221c31f08850c9e02283269c0350a43b74dff8d1a08ac7404df78d1a430a6f7c071062646d26f5c0470a7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b67b08b230f720c7c6c1927123ee42aa1c4c0811f3a1f043dc8f61063e360c72980471d9e16ac0b6816318a602fc74c8f5100de0a3c4aa8f0486db43ac7a841b78d1649c2056c58b0c2a3e42040cf6106da1eac7678d59010216b41c480ad1bc6298c91040ad9d9e0db404083891f223a640db80ad0ece48942d687ab0fe11f1e9168fa08ecf35643ea889d1ede0be417f8f5123823d12056c0810b5a3b3c1b68e9907123e440db802f01061eac3b38f89113a44fc05688971ede08ec7d18cd315951d9e3c587bb0fe106de0a7802f00b20bc41958321062a3dbc7a28f51036e0ffc04c88d70242429c78282ab227e1d9c7c4878b8ae638621c4c5ad1d32498444e8e531ede00d43c58de3036e0e241788321062a3d141ff82a68713498472987ab1a5630d468b87d71f423e247a882f907111e2e2d687ab065a433c37c8cce81030db474c87ab1d9e35647cc80811bc6298c02385b1065a276c7c48fa10a3201943e3817124c2241c0b68e531ea202fc01a80c9051e01bc78286a702f23f220b8cd5914c61eac2d8922081033e641b68e991d9e020c02c802f042a020436082f106560c8418a8f6f048a3d141ff82a71f22230c2c4809b0cb6235c7c490a70b2e0aac581879d1cea05c2153cf511d3201649308e531b32235c46a90a7208e0a9c15582a9069e1d9c7cf82cf27d629b2360ce990f561b0493085a9186a345c7298fa11f1215dc91746c19d32020c7c888c30b12196c68b8f888cb7016404d88d520de43ac9168f5122d23e82040cecf1f320854017836d1d320164041800d01023c1403e807b1f123d442bb87cf0cb61b0446190f08d831eac93085a9186a394c9178fa08cb715dc017805905e20cac19091c91c323dbc7a288d71f22429c93084751a5a394c1aa8f9e81033b3c7cc8215005e0db474c80590106071c11e808105e20cac18a8f6f1ea2048457080991ca64984461408181063e642428f450c363d4404082f50faa165c5c08d2b0b123e4230dce9900b2020c3eb807f1a563e2435388c30aee46a2242c00d01063e6474c8bcb1ca6052c24280810d9a1a9c3eb8b091a5605c2242cbcb1ada1f542cb925b1a5649c471090c886db3b3c1b6800d00ea01b403c80771e0a378c7c48f51040e00bc2428f451ec20c8490194410c363e645d585770cb64344590461b801a0c846b68f9f0b5a2ab4360436d86da3d14029861b1f3216b47b083211ada2ab47cf86c1904e3e8230dcd5906da3d143118f8924be3d440298ecf0c36378c01782150aee3d8419092032882491c32dc05d1ab235a404d8f6f029241346cb462380a6165c50b925b138649c230dc5fb1ec10db6767836d1ea218668668f608bfb22647b7436d9ec217ec6f182f50bfa3e242cb8a170c4a18543518fa11f221f244148f9f015a0cac7b7836d120a16246be8f048bfb3d842fd8de305ea017401d828d0f56356428c87cf019a3e440b292610b52394c30d8fa10bfa188c2bb8f99113a3dbc32d8f9f0f3a0d5415487f51d1224a44eb8437087a41bc41d8f050c32183c2a98aeb0d462b04360853d0d7242f2360c53b0dea194232dc5a90bea498c044462385ea45b22fec213042a17c66dd8f6e819b1f3c7b085fb1bc60bd40668573252d12167b085fb1bc60bd401887ab001a01d403c8f051f1236447cc85ad22e245942a18ecf1f46199410383e182f23eca066cf61081e3e742fd8de305ea03341958f6f090a15942b985891f123e6450b862522e21afc3518fa11d9e0f847824485881e3e747b085fb1bc603341958f6f036e0bd4018805d013e235c46a90a724aa3e8c2428ecf244e165c2284485881e3e747b080cd06563dbc2fd8de30062017417a81b7013e23647a583ff0909114672c8f8886db3d842fd8de300620bd402e81b7013e235c85392551f46235483790470f5635643518b211f12165c91386250c46187c7678fa10d220ffc3e4853d055648643ce8f051f3e1b0422841b78432084c7cc91711d9d03367b0840f1f3a17ec6f182f5006201743d588f7019a165c2d68f891f32364478285f11d9e01440be85fd0d46324c59092af086e265c10281b711ba09fc3a98c7f0d8e394c32b836d0a8a1e2c0de45fd9ec2103c7ce85fb1bc60bd401880cd0b2e3e242d68f991b223c1447b85f11d9e05f402e8d590bfa235463f809f1ca608145be836d222607fc28190688bfb3d842078f9d0bf6378c17a80cd0b2e3e2447b8e588be33d842078f9d0bf6378c17a8f9900ba325a066c40f1f3a3d842fd8de305ea23dc018805d0f56356458e8a8702a2394c02680cd0bfa150c2a080290be2196c3928751142e3e2472c88d51252027c5be8f9922e21a2c76788931f4523de2b285730b123e247cc8625142e44fc8b8889d1f421a8c7828ecf07c23dba2fdc06d02c20cb47d4440f9ec2103c72980cd02ba23dc699440f822a355c2078de30b1605444168e32881f0bdc3e187991ec201b40b08047081e3e242b88e870b5e3e642fd89df1ede23247e78f051d9e05f449945fb9f320bdc7c485710c6602e42fd8f6f045a1b343538763189d3a1e0238f61017e02f41948f6f0bf63e648a68aff233e3e8c78289391d9d17ee17b87c311923f3c747440f808e3d840b0806d05ee1f0c3cc8d590c4a16647d080bf017a20a41948f9f1ede1ec490285fb1d0e3e642c38fcf081e) (ReplayFast.packedGroup 6 0xd9c6af89e91b1d00d60298f89015600d478281b7005e3dbc7b080811f3a3b3c1398fa3093624e46f18f51008e3c245d4827f9f4205b44ed42738156014c7c4802f1ede002c0408f9d1d9e45343458de324e215e467e94231e8902ae0298f89005e3dbc00580811f3a3b3c2b285af1bc60c1402f87ba806b00bc7b780811f3a06dc0558ca9006906de00580811f3a1e643ca8f45036e3e8a01ac0531f1200bc7b7800b01023e7476780ab1e8a3a4c49788db006a3e8c8a68de30af233f201ac02f1ede02047ce8ecf01563d1474990a713c6014c7c4803500163d8424d88e71bc615c40238aff015b05b47c840ab80a63e240178f6f00163d840408f9d1d9e126c6f1831f23bd014e0178f6f00163d840408f9d1d9e35642ca80531e8a383493890ab1ea21a2c33e8fa312723c1445587d9151a3e8430889da80a7002c2ca802f1ede3d840408f9d1d9e00ec18080531bc6011c8a68fa301563c1449c82091ea24a9c3f0831315d102ae57f88ab02da1f646628f9080a700d40178f6f01023e740298f51071238d2029c02f1ede3b3c04180811f3a3a4c49788db0602002c2ca8d591a06485c67b8f050d6e362c6a380ad0292230c309860b189a2bf43284035805e3dbc0058f6101023e747678d590f821f0c3de8f891ea23e842ca8e0d1a0633dc784839f1e8a3c143518de3211e3a4c02d820702f210dc139402f9ec202047ce802f0f8225547c4402f80163d840408f9d1d9e356401a8f51062209fc6f180ab005e3d1402987b91a0a38346b58d8305863e2403b807b1ca60d842bc8e991e0a39740a582070f8d02ae7b080351ea20c44005827f1bc602047ce8303015509fe02385af047248a2055c00b0156226c7d140ab9ec200d47a88311001602047ce8ecf112624a448080ab0aea378c023827e8aeb159418885791f1247545058cf7231a3c12055cecf1126429c4f180811e823e7201ac0811f3a3b3c14780351e8a0bdc2ba86871bc60174055804d1ca61e0c7d18893125224bc46d8c7f239a3e4474c8e591d051e0e44d800a81570a3c01a8f4501023e7417b85750d0e378c02e8ecf0076002c6ab89df1ca602ac7d187b50d16150c2ca85a71f123e44400878b0f0631fa055c05d01023e7417b8ecf0016224c494892f11b631fc7c885a7015611424efc28f006a3d140408f9d05ee15d43438de30f323b3c4ef8fa3215a224a4efc0811f3a0bdc767803b00161ed434585450a8617dc2ca8f911f1221ee207878b1d311a1e767803b00163d8402385af229a0ca48f6823923be03046728a891f463a6478280571ca6224c0648d748aeb00d47a2800b1ec202047ce83891bc6011c194827e871315940408f9d05ee0b2402e85790b163e247c880ab009a184c72985751252411c1c482ce8aeb002c767889305523e8c43d8f9e8157002c7b08d5901563e7c2ba834f06aa394c4f585f702d61dcc94094170bda1a1c93585628aeb02047ce82f71d9e00ec164896d1252411c167861307131854536403580163d840408f9d1ab2014c18e80350aca49c4343867d04fe378c2bc858b1f1238849378f9084ff159411c80c1199e099e0398f910ae23e2201ac0531ec20c746b687b90586002c0408f9d006a0bf46f185af219e459c13390aa806b3d8402987b9063a0b0c6ac82c51b2e35b47cf8d831ca649cc7d1800b01023e7476780351bc616bc11c8ccf0ecd00d63ca805d006a1f9c16889e113ce10dc82388db059e027c04e91cd0702081410381491d323c1413f86f680173d840408f9d1d9e35647cc83891bc616342ba8f8900163dbc4aa89df1e8a014c9398e0d1f463d443ca82fd221d277e0408f9d1ec215d47c4800b1ede25547cc83891bc6163476787990606277c8878f5093bf02047ce83891bc60c0c7b085751f12002c7b78ecf1f3208542c691d500fe0c4411e90d517023e842c989db905a3e424aac7c30f7a3d447d0807f120b0c4486a400b8aea3e240408f9d1f320e246f1858d1ec23b3c182800b1e8a38d47e78ed71ea21ef421b8fa1073e423a005c0811f3a3e641c48de3060a15d47c4858d1ec23b3c6ac8e0d1ea21f0c69788db13ce45647cf800b10d720dc7c845759d9e3e641c48de301023e742c6805f0aea3dbc18287bba1da33f22bac0811f3a1f047678f990712378c10a858d005e3d846ac85751e8a014c9398fa30f2a19b4503919105fa3c147a8807b1ad515d610a898287133e641c48f450f763e240408f9d0f8215d43cc8f611d9e21ac47b8f6f120a26544f387e705ee3d447848fa1105a20947c893dd1f3d24160408f9d0f82011c7b08ed51e0a482c89d85ab02c23e443e68e9891ef0c047e7486b85e20ca447b47bb9f320e247a285751ec202047ce8ecf0f760bc418983291ea23f447b747bb9f320e247a28ecf01023e747b080470aea16644828d5912aa3dbc18083ff1f9e30c43dd88a510d6387a4aac073017e059c72981611d320324060879900760a349058f0502f201844aa82f71ea23c2490b8cf71c7e28ca4aaca89093222f450589e3252a3d42482c07302da184c05f8fa105e20ca43de88f79f9e3dba2bac0811f3a15d42c38f891f224f7441dc6131f3e16b64128fa087133e647b080811f3a0e242ba85871f12110c7c843899f323d841c48f89088616642d643899ec22c8c7cf80811f3a0e243b3c8331f21)) (q (ReplayFast.packedGroup 6 0x2ac03b807b1ede3a644618f050f9a4344a0a406780023d4401b8f890f820c0c018878b1d3201dc0404057805e159400585a70bee17d47cc8e531f3e015c7a283031aca081410780ff1e09015e2f985f7005e169c29b853500023d44041800b00a20204055801900f6090c4fd81bc800300bc2b2800b0f860bf4000805711ae2354853906f00ce14d443585a70b2617dc2fa8f991f12394c7cf8ed505523c144088f4480cf015c46d89e705fa00bc2b2800b13223e8c3ca929480af017417e802f0aca020c00580571e8a00c45f7809f040a019c2d385931f323e241078f0501fe264445d8fa281ff05f402885350bee17cc4fd8e8a80cf3e4420788c280af000402b800a80030bf43e1802f0aca002c7b78e351ec23d1414a81b501fe394c1b48cf527663e8c3ca88e700ce2784782906f1cfe00042fb816b24fa341c08740018aca020c46190eb00023e2410c85951f3106d63e1802f0aca002c46a88db208e279c4c688e71e0a3e8c0be8991276640f464140ff805a01742b28c7f1ad203fa01bc07f006d03fe7c885a71f3102060408f6081570c2c6734081801601446ac8081060a0c0c7b78d6b1e89020601b8f890f820a5c0178565001635640558fa10fb60e7c86a890506123dbc7a2808100623e642d38f910f163a6407f814902a2394c73f828705de442a07fc031278902ae01b8f890f820a5c041802f0aca1f8c00580511ab202ac7cc85c301023dbc1888d6b1e8a03fc72981b51e0a083c76a90d11b4906d614b800b00a205f4686845b05ce0e0409c8d871d3103fe0558f99005e159400585f713223e8c4ee898313c22df483783631d3102ae01785a713b50206005821913063d143dc83091b060a447298f9f005a1e4a01bc02f0b263e4401b8cc480a739fc72940379ec2002c02980370d2a3e8c01785951f323564706839f120a3d148478f6f006210dc259405385e243547b04037806e3dbc4828f60806f00bc2c98f910b2a3e6400580511ab208647b08e0d073e3d148478031086e4a9c7d189911a661ed472590b30bde188474a402f801601449138fa30f2a00bc02980371bc602047a2803124aa429c4f180ab264a3e7c4128fa1036a448441980fe836b15e42c580ff9b5e3e22055c0811e8a014c00592271f4600bc01b8de30062495485389e3125a280420086650d1a1db42c68f988103002c913805308ee1f8c938868d114900de040800b00a201c401b8f450f7249c418682c5036a030201bc0ab1f320204029802f0016489c7d18d59080203fc3328693006e24b48538a0113c627743b68f890b0e30447c840378016489c7d19255006e394c4b28f6081ff002c02893251f3e02044128fa11e123d82055c081001637bc7b040818016489c7d180530f2a3d4407f868d24e23d1405580671c6a3c146f18227010102ae00580ff0d1a49c47a28f5100a600bc9138fa30156378c2bc80311f12495470b89291e0a411c4c640ab9ea2002c07f868d24e23d147b08051264a3e7c029802f046a0204782898d126a429c15480ab1ca6059c061408180a2150c3bd817d00de020401440ab801603fc11a868d24e23d147b08051264a3e7c4988053005e489c7d182a90156394c05e85f704cd03fe02984770fc6002c91388a481570c7c0b38f451ca600dc92a405380163dbc0298f4500af00d418e8f6080a73dbc02980571ea20c447b0408180a224c42e08e8a80af3dbc02b8053005e002c9138fa30f2a355c3e18f610652378c018805d01023e6494a82d113c627844f390a7208e236c4b682ab059e027c1fd840509de0cec1078f368103014c7b083291bc601743e18057005e002c0288d59046e1a3449893251f3e1d9c04085f70bd617cc0c0817d1ca62b5c78282a91aca3e2449b892880af014c0058d591ec20ca46f1858d0af2162c7cc8f891f2208dc3468081126206042f585f315ad014e02b8f5100a6378c005805101fe02ac346893113a2150a055c02f001601447cc80ab1e0a26fc686928700f6116c3b9909b0a861d4c3428c6a81ff08144c1849914163e2202bc0531bc600c4017800b244e3e8c3ca805d00ae081411b8f990b1a452494a40578016489c3f1889f00ae014c6f1800b00a2356434689310a861dcc07f85790b163e247c8926d0ac503fe00580510d1a4c947cf893100a6378c02e87c3005e35645c08767010217dc2f585f30302394c56b82a91f1224a449b817d1e09015e0298de3005e002c028801900ae3e2403c807d1e0a02ac7cc868d1bee020449881bd083a3e4446180ff0bfd02ae2c6820f17010206028868d1bee24c40de841d0bee17cc1364057803201743e18031005e002c9138fa30f2a15e45c080571f22020474c80751e0a083c49b8f9912524a4c6fb40819ec2002c6ac87211f42020458e814b1ca618342fb92810ca21d3488d4081829205ac6c68e53069e0d549f58f9e80af1f0c018887a80a70a34017800b00a20c5c90591b304663d44782805700da01cc0618e991f123d8428c8ccf02ce3e4472985710f9a032401b8b81131e329c8b5402f80160bc40178f6f006a3d1418182f71bc60c5c7a840358f72339a017c2f100160144182830105f6378c7a28f51157a1ee493881b50589002e0408f9d1ec2002c0178f6f015600d4178830506020bec6f18f451ea2011c8a68abd0f7249c416182c500e2) (ReplayFast.packedGroup 6 0x3df47b780051bc6002c30c8e9900ae3e44461857f010200d4055cb1d02ea2ae41cf8f9f10523e82040c0011efa15fc02c8033281644747c48f05041a46a202bc6191d32002c0028de31ede1f5c017940b223a0ba47c48f05041a015c17f80679e8a0196a128f6080af00047be856d188e28ac5c0402f8fae3dbc01a802f1f12184c7d08ea3006f209c7cf402f8fae00047be80330ada3d841cf94251f421fc47a283630f52263c4b58fa2801700146f18f6f0aca002c7c485a10b3a502c7cc80350c3200047be8de30432230c73b8f0711b1002e2b280011efa00146f180331ede1f5c2a3805f0016269c9e4911d05d23a64782835f041a00bc46191a8805f16cc12186cd173a2ddc08f86451611002e30c8f6f000a378c01a8565005e002a01acd5905fe3d147b0804f240651041cd841520a900be0028de300be15947b780011efa16cc7cc854d131e265c84188dd1a2625cc7d192851e89002e6f1805f00023df401988c3234a0272002c29700e2010c9e48381000a1a840be87c50aca1694014814902563e240638e9900ca465c2a6400580e24f243eb92570a02208c7cc8f6f1e0a484c2378211000a15942d28f8900d2002a00ac6191d31002e785854c800b010c14b80710fae495c1f5802909964f242808d59240e3d144118f9900023df45a480c102562a9c0028f89243e454c721812c800b151c2b486cd188e323c14f8c608003356400580510002378c0028f89002a3e743d591710b623e649138fa3005e3d443eb9207120e0c5c038831b05d6495c7a28f911ede030435080271d0210042b786a7191d00be00580151f3a45c47cc80011bc616c40028f89059201ac3e7802f0d423c143538f610bf6359c0b88a6d199e08cc2a98f6f132e10f4169402f802a3e74000802d9bc60cb47b040158002378c01785ab000a00d47b0801523463d4200ac02f005a26544f380151e8a1e642b282f7252900d600a8f450002378c01785ab1f223d842078ccb1ea100b601680011bc600bc2d58f910b5e3e642b280051f121f040058ed50f9a3c1474c87c502c23d82016c0151e8a00046f1802f0b563e440028f89005a278483787cd1d32103c7a883131ec100b617880151e8a1e640178565000a44847c44015805e00046f1800b002a3e8c34a8991276610a4942903d017206fa00ac02f0aca00147c487c10002378c2d78f99002a3c1476a899513ce16ac7c889dd10660bc47cf82471ec100563dc80011bc600bc2b280051f121f0400580511ab205f403782272176031c00a8f51061a02ec16182c5084a052471e841509a211947078d8f1d320e049f640158002378c017800b02fa089c00a8fa30f2a01bc2b280051f1224cc17882fb006a3dba00ac695214500160008de31ab2298c2cc802f1f3900066ac80011f3a00dc7a280571e0a00147c4807d0c45001600580011f3a00dc7a283251ede356402880571e0a35547a882f900ba0a3c0be91711f32086414a818b1aae14642bb80671d3201d473f80151ca6031c06a802d000a22fc50492af11ae235435186a511be411c8b98437087610e4101824d0502446c938927d0b5217447c8815101ce03a426b833b0975019e01b8f4500023e746ac800b00a2015c7828d551ea21f3c8b88f990aee0c947b782f90e423e843e88f6106422f2c6958e531f2200b43c54057801600047ce91711f3200dc7a283251ede08640418d59038e090c02b8f8913da3d44708830f00ee12147b04057801600047ce9171006e3d141928083038e090c7cc8f6f04321eac0288d590b2e188c4e3925b244e150c00c8f511f46199417c848107e633d481e81ba806f002c0008f9d22e23e643d580511ab2015c01b8f890b2e150c349868501023c1410791bd00cd02063ea89c30fd1019e005805100023e7401b8f89138e3d447b082f50b2e489c7d187d50062019c7c88d2b054e0cac2008f6e80cf002c02880011f3a00dc7c489c71ea23d8402e82f50b2e489c7d1803122e23e642c4809f11ae429c68b925506563dba01bc031001600047ce91711f32020c2bb803705e20bd417f8f611ea23dbc86687d7010a3a646958f051186083c30d865a806f002c0008f9d22e23e642bb805f0a8e00c401b8f050d4e083c660403780ce3d4400580011f3a45c47cc85770062020c042807b1ede086401b8fa3244e16a430c8e991186196c7b04067801600047ce91711f3215dc02b80310f5601446ac8d910f9e3c140338f9124c216a423a85eb1ca6150c7cf911b0f3a0aa41aa8d6512523a246c68205208e10dc0a4814b1a363a641c082810ded019e018800b00023e748b880671f31015e018800b00023e748b88f990f56014492d85411f1216a47c880571ea20bd4033cd910f9e3c143c58e9900ea033202bc00b00023e748b88f9900a2496c7c489911f4600dc7b7803106320214782820f1ec2433430d86c0806f1e84018897308020bfc9454001801600bc2b280011ea200dc7c487c100ae26447d180670b4e3e640408f450606260c4ee8219041e27847b78f0520de01ec22d8551213502060058057005e019c2d38f9900023d4401b8f890f8215943dc8081015649f403d8f6f0cca34f4782406780ae00047a88037005e1f8c041800b1f22170c033868d24fa3d1202bc0011ea200dc7c4802f0aca020c005853700ae3e440338f450102))) (q (q (ReplayFast.packedGroup 6 0xcc0058981131623746b4809f1f320834782913f08a1002e0058f89005e3d140028f5105f201740008f7d0066020c01a8e9900ae184c7c888c3013a017c78289d5024214bc7b08ecf0bb20c841488f9e80bf00147a8805d05f200047be803500163e2402b802f1e8a44fc7cc8d131f46017c7678e0102ee1e6c2e88f9f1ec20dac8d3405fa50a0c847b0403580163e240178f45000a3d4417c80011efa18543128f911f421f2490c8f611e0a0c845e5913f1ca63e642ed86a902ee3e7c1488ece801700bc7a28295000a3d4417c805d00023df401989d31a3645cc7828381086e00d44cb88dd1ad2002c04f809d1f323b3c1028149009e05f402f813b0ded017e0178f45000a3d4417c805d0106230c02b85b3155a3d8201ac00506d900be0028f5105f201740008f7d00661e8c01784691d9e00d446b88d52106429c837855b055649541a783f507fa014c7c8805f00d31854033d0eb1f11017e7d187a9069e00047be8d1d0ba227d48379047000a3d443d1828f0a2e355c74c805701423e7c1a988070c263e243e78d1b1642275c1c2865512f6210202bcf511f4229b4924405380023df468e85d1000a3d447b0805d0066353c71b8e531f3e01248d38c911f42490c74c4035800a3d440008f7d005e0be40198d691b163e64782913f1f1200147a891dd1b4500be0028f5105f201740008f7d006615b42c1857f1f123e647c8913f0c2a3c1444b843d1f4649544949047059a184c5364005800a0c547b0400b8ada33f2002c7d700023df40028ecf0016378c01a8f451ec2433474c8059005e3dbc23482ff0aca15b42c187f11f123e643d493f100fe3e8c4218aca805f00d47a2802f0016378c0028ecf010a02e444e88991e0a261c7cc8fa302f223fc0ce40359ec200d40058de3219a2f2c74c814b1ca500d601a802f0016378c0008f7d000a3b3c01e87d71ec2433474c805900a6235c46c9083214e428405c8f6f00ae3d14a1285650b6616747cc8f890cd62f349168f0524ea3e8202bc2ff08bd014e0008f7d013602642b28583284a3e647a2889d05fe3dba01acf61000a3b3c0008f7d0016378c7c8857f00a600d47b784671e8a00bc01e90cd17963a6472980590192176c04d88d72106237c29780e70ed60632029c619118500d60058de3010a3c1402d80011efa15fc01780051d9e00f404d88d7210605cc055402f8016378c0028ecf0426081c7b780851e09002e0008f7d000a3b3c01e87d71ab2481c03892571e8a4f241c0800b1ca6186474c80c9005e3e442ed814d1ec23c247d0803501d20d547cf8ab90aca16945628f88806b23844c288291a4e3e7c2b28ab8805f00047be85b71d463e7c2ee83551ec216dc0008f7d199e2eb424c87a91ede3e8c1ff866f13fd002e0008f7d1ab2481c7a287a300e24f243eb92570a0210dc0028ecf0082005400590cd0d120e9c0ad895b1f7e2d2405d8f890aca16e40ed8f991e0a01a401740158b6e05a2005ce99008201c43eb9257000a3e4400580151f12487c2d280c10932271200acf0500c200047be8d59240e3d143d187d724ae10dc03880051d9e151c2b3802f1f3216e46128015018100be35388f4802b0014767823f002a3672005c04100023df46ac92071e8a1e8c3eb925700e2001476792a91f12159c017822f1f32002c690402f9d423d8200ac0011efa159c0b9800b930241bc7b083631e123e82002c7d7052e00046ac80050d4600bc0058de3104601c492b8043243e3e649e485010d4e05f411387c51a161184014895320860d2438c87110e36134406b82630a66109c745400b805e3e440008f7d1ab2020c019857f00163c1402d80151e8a0c9470892851ede01dc7d1820d11861e7c04d88d7210614bc2ec85db1f3e14b4729401580163c140178f91002a015c7b7401580023df43d1857f00660bfc6c588d72106429c71b852f1f1e3e7c2e8834f234e20bc7d0400b805e3e443eb82971ab205f4042807b223a3dbc7088381006a3d140058f89227e3e6410c801500023df42bf803300b2053c748809f1ca6235402488e3236200a2005cd5900f638447a280851ede1f5c88e803502fa00047be802f1f2215fc0198083052e151c02f8e911762394c74c88c30092002c04e85bd11ae08ac53e402f800a1f5c0008f7d0102378c019802f0aca16cc2ce8f991f121a9c02f808500f644747b780350432027c46a906f1ec243348b48e9906c63e82017c0811bc6001435187d700023df467b8f890ada00bc7cc88971f46014c782806700023df40198e691b160bfc4b440538fae00bc7cc88971f4602046f180011efa00143518cf71f1215b47518d59010a01ec88e8f6f1c2200d47a2840119a630c2017c0811bc600047be80050d4633dc7c4856d0fae3a8c7cf82971ab21a9c042807b223a3dbc708802f006a08647a28e991aca014a040c0050d46208c2db921f1f321a843534005800a02040638de30b6e0c5a063c0011efa021478280b9130e428444e88991f323e8c2c1820f0cd21b7a05cc0011efa227444c8f991a263e8a040c0011efa00141928f45007e021478280811bc6208c18b8f990aca16947c480690a9a263c8419093015722647d14081800a0c947a28f9100af00047be857f007e0214782889d11323e647d1820f1501002e7c8814f022a00047be857f010602aa002c7d70002) (ReplayFast.packedGroup 6 0x1af410483eb03ae00a44818045214e3a4c7a2400b92ca394c06480011efa00e428b8d591ade459c7a28149051a2302004c0091e8a002c7cf801596463d82005c0091e8a01140018f9d00023df44198f611f220c7c221816d199e3e2405f800b21061aa47298369282e1f4c0d682be801701ac4c791ca8013000c7ce82f70012278c005400980123e240398f6100023df401f80031f3a0bdc6ac9083214e04444b685d1069e00544f09047005a3e7c6cf8563005e3e443c88e530082059c086810f017e03449cb8265189249ac7cc402f8592184c30a8e9900c6015a016c0031f3a0bdc0008f7d007e429c4b690831016044200ac0031f3a002e0008bc31ef900260008f7d00063e7417b8c7900063e7403591ca800b08bc752400380023df40028f510006378c016800b002a3d147b080091d9e00bc11980372366030c667807302ce3e447c48e5321d645846934037800a3d4400a8f451ec2000c6f180091d9e00bc119800b005a00047be85b70b4a3e447c490eb131e35cc8418f9f1a3a349c2e88e5302ce0802017c0091d9e00547a2800b0006378c0028f5100023df47b782f3006e3e6401785a51f12232469c8f04805f00547a280051ea23dbc17980091d9e002c01680031bc61a840174037802a3d140028f511ede0bcc0018de300123b3c021800b005a16e48a2802f98723c12004c0051ea200547a2800b005a000c6f180011efa00bc7b782f308be47bc4948f9920de16e40048066805f002c00a8f4500023df444e8f991aba261c500866b11323e8c2038768802b00547cc889d005d00d64d58fa0805f000c6f180151f324874782802f1d9e05e40008f7d007a002c7b7820918fa3672017c0031bc600547cc921d1e0a16e467c800b005a00147a88325046a3dbc23880c3087a32641e68f60802b000c6f1802d005e3e2467c8295001600147a880011efa1b4c00a8ecf064a4a1401b8fa30d461b343cf8669164201bc0be87c5131e39048418084802b00047be866b006a1f447d080051ea2000c6f1802d005e3e243e7804500164644782806f00be014c2db8163002a02fc74c8a6d1ca60524562405f8006378c016802f1f12002c0028f5100023df4191805e806b000c6f1802d005e3e2400580051ea200047be8035064a0c8c02f8ece806b019401a86d30006378c016802f1f1233e414a800b000a3d440008f7d1ede01a435186cd1642263c4c9908321420204767928502fa1f147d18e410f3e19a4042c5311ca502063358c6680d3000c6f185b7006e014c767405f99e23e8a029cf6f042e3e447b080011efa19ac01e80031bc6002c5e58b230c5218ba01bcf6f000a3d440018de3005a00bc7c487cf19f20c9c270800b00023df49428fa30cd234f478288fb1a1647ec25740358006378c369802d005e3e2419383f3001600147a880011efa01bc0548f050d4e1b34875898f11fa46bc76783251f823dba017c7ad0faa4fea005c02d00023df42b2800b1f3215a47c487d5005e4a647a2402f805a000c6f180011efa002c7cc85691f1215ec7c88a8b1ca615943ea8ea31f3e17741aa8f6102da2eb47df87a900863e8c6bc8ecf080e27fa016c0030059002e0018de300163d143d68565186a3e847b08b23006d002e44e8f6f0aca000c6f180051ea200047be829d05e63d840048f890ace3e4444b8ccf19ae3e8c21886f91d9e1004619400980023df401f80051ea20bcc0018de300e644fc8da88971e0a3b3c7d1820902f219bc7d9400380023df40058f6f1b7e002c7b780011efa00bc0018ecf042a22647d1879f0dc5000e00187d1005e002c7b780051ea200047be83251e8a0bd47b0832b11323e8c00486691a263e7c691898b0ff20d3c46e847317de29e40a4836f0fbd00267b082f500023df43d186d300ba00cc6ac8fa30cd2344c5698d231302262c102820f069e0d5482388dd119a3c147298bef055605f4024814907e606ec0e083d504c609941c083a307321a5c16684d10cb210dc94e40039ec23e840018f9f0fea00047be879b000a3d443e4802f00163dbc02e8033051e145c6ab8009064a3d1417a80351f4619a46898ad31a4626044c5820f208e275c46682cf239e20fc155838703c225841d44035801617f2004c0051ea200bc0008f7d00063e7c3cd8ecf0ede2604837805d1c020bd47a28bcb1ca600cc10a898b11ba026c0a58e9902a201a47c84003805e1b4c0058f6f000a3d4402e80011efa00cc01a82f105ea3d147b083250012309c1b58ecf1ca60fcc210866b042a3e8c34e8173130e262c47f88dd0006026c06e8149171e12741ed4035805e002c7b780051ea201740008f7d006a3d141928ecf1c021e7c7d18421184e3d8201ac0051ea23e843e4802f00163dbc02e80011efa00cc6ac87a31ec238041958ecf006a3e440298e531aa63a6430a80d302ca3e246c88f050452017c1a791dd1f1d017e03a83d507b60e041d08509059e134449d8457132a2eca029c371009249040b585f907aa057c27e8f0f021900d601780051ea201740008f7d0f4638047678f6100163dbc19587c90066353c9218e531d320dc40ae8053284e0f52017c5f1001700147a8805d00023df401982f9005e002c49d88db132a35a404f8f99041a3c1489f8066805f00bc7a280011efa15942b68f890faa0192005c0051ea20be402e80011efa)) (q (ReplayFast.packedGroup 6 0x146443c86b482db092c28e851b0e1e249c13c416b9242233c0b34169958e28949cc8a5682cf147428c81cd0d61059642888ca82c719dc382867a80ef01dc145416181be28e43f7415f87ca1a7a005c00f0ea21cec12786e70cae1b1c2af91f90b9a173c005415d8a3614744ba415b8c7e42fa03cc079142d05460d080ac829f0ef466a414d8bea11220a5c24f15e21c9209ec47b07be106209dc3b302c20eea09cc65102ca364a096c0511be9048698993991b3e4cfa088c6fd0d5503fe3a6863f23ad03de07b80ff16c6065c5e040ff832206545fe40f797da2e940c98c8c81df1fe4a1640e9880e216c15540e78f5e004e3fd805a8017004c00540098026002206ac01307ed034e0098e7e819b004c34140c980263982063c0131ccd02fe0098e6a8177004c3ae40b980263a5a056c01301ed02ae00980ee8153004c49f409f8026395204ec0130ce9026e0098e508133004c3ef408580263932040c0130a0d01de009813880e3004c267406b802635da034c0131c91019e00981a480cb004c0d4405f8026390202ec0130e0d016e009878e8053004c01440598cda00ec1f040579256224a029c72f261501066fd83031fd100fe7d6803f1fce0bd4714403f86060bdc6fc403d867648f201cc4a51ce100de37d8a0e806b1ae439240338c8618b200ac50507dd002e383800a801f195c37387510aba31aa005c73b03524102004c4df0fbd000e39e88b2800300047be80031f3a00242b2856b0afa16142c08f891f22378c7cc800f1ec2002c2218a58801f000c7ce80011efa00242c28de30afa3e442b58f89001e3d142218f60801f003c7b780090aca00047be80031f3a15f47c8856b1f1200e42c08f990b0a378c00a822f046a3c147678e931252411c90c8f5100163d8200ac00f1ede00242b280011efa000c7ce857d1f2215ac7c480390b0a378c03985811f323d84005816d1ea2467c05e8ecf00223a4c494904724323c1435f861520d5003e0018f9d00023df400485851bc615f47c885811f32159411c8c171ec100260018f9d10d600546f1800f00023df40018f9d0f2e002446a88db20de279c2a7803e801300546f1800f0012000c7ce80011efa00cc2cd86150aaa15647cc8e9900b2358c63d8ecf040a083c8ff8f04806700047be80151bc6003c00180411f3900b6301881e802b3d84007800900063e740008f7d005a3e840198f910b6a05b430980148067000c41b8f9c805b000c7ce80011efa003c004882d1f2216d40b6859f002b3e6464a8f88801f00240018f9d000200b47cf80331f42003c6f1882d1ec23e442da841e801f00547a882f100063e746ac830506063d847b7800f1e8900560018f9d05fa0bdc6f180151e8900ce0018f9d1ec200cc7a882fd05ee378c5918f4480673d8417880031f3a3564019800f1e123d141818de2805b3d84004800100063e740168f5105fa378c20f85b50ecd00b60018f9d005a3d141818de31e1216b2016c2f100063e7401690d50b5900ce0018f9d1ede16ec6a4402d85e2000c7ce80011efa356400b800d00ee01c403f8e991bc63e241828f6f1a0a00b41b483611ca6397401a86a8805b341415f82c308261dcc3ba839505d20d3422a40098012378c0168d5905e2000c7ce8f61060a3dbc17e8f5106063d1400788311f3d003e3d9836b1ada0b04007800d0836104c17683950efa0d3422a82e6805b00047be80031f3a1e5c016805b1f1200cc3f389551ec100ce02d8f8900023df40048de30066000c7ce89e711b600dc0298f90806f000c7ce805b1f1220ec01e8e530012378c4f0904700b63e240168f611ab200dc680939704c618543098d6100ad00f60018f9d00023df40048de313c6420c4f388db00b63e243c891cd007a3e4202dc0011efa00246f18003091e3e72016c0091bc6000c7ce80011efa00b402d8041891e3e22016c0411f2200047be80091bc600cc0018f9d0f2e235c46a88db2106411c4f3863b252a1f9c7cf8f510f7a3e847b087f9005a4f1a02dc0411f2200047be80091bc600cc0018f9d00a7365474c8625198901067b780011efa00246f180031f3a01044f089e71a2a411c7c488db153e3c1430986151d32016463d8057043235f467b404180023df40018f9d0f2e448401fc7e700723e2201ec6151d3100e60018f9d0f7a36b201bc05d00b63d448ea8f04805b000c7ce8381073e2a547a840099ec200e40168f8900123d4418989651ca600dc7cc80031f3a00047be8c451ab602b201bc0031f3a00247a8802d1f1200dc7a283130f8201c48da8ecf007a23dc7b7403d80123d447848313005a08e48f68ccf0c5500e60048f5100063e7417880391e8a0c047b08f6f1e123e8401e8f990472333c4ed403d80123d440018f9d00723d141808f6f062e3b3c7b08f091f4200b47c487c100023df44bf898120de3b541b18f051d3208b44f2403980123d447b0803798a6000c7ce8f0904fd00b67b080091ea233dc35187e1242e01c414b80011efa000c7ce8797062625941bf8a0b28163a6421b813d00163e640168ecf12fe262c4668037008a3d147498f6f23ea3c1403088f4806f01c414b8cff005207a4017c3eb271d00b602186a100520604365400b92ca0c4ca05813d07360e0450584370fc20dfc74c8cf70d4601c414b80031f3a37bc35f8ecf1e0a05e4030800b1ede) (q (ReplayFast.packedGroup 6 0x29aa056c0f3020a00a2009c0ad20e1002e2758e7d0e76093c32b800b001e47e49dd887d0025048e29a864b0e3e181204dc4a508610196052823c804704a404d815d15e601940118a4f02ba1d040919231155d048e0ae847b08fe2b5455f8a9113de02541e78a2e8047048c0ae816702ba2bbc3a085170a3a146c6848a99272e41c49cc818b01b22b940dd86731016008a032c15d15aa0574127851709ba0194527826b0e824e5c83881711eea111499f41718a2e146411b8f651ec61adc35d83971cad01969cb815d031605c45418749031a2bbc0dc8aaf15762afc39d824f0a2e14643a891f90b9e01940fb855f262a1a347b8418d8a2e19940c6816310a233ea0c6c7490496057428e851b135a26d448e8977121e218c0dd8225157e4204517846301222a848ed8a9082e3057456a80d38ea637a427f9071272e034c2f4412982ba29aa06ac13701a9026e0ae8a6b02e205740c68129145e026c99c81ba813705745728517038a4e5c0d581af034206d40b4824b1b0a2a0c115809a838b1d0428b851b133e26b410081c50c6e1782100c15d0a2e14740c581af0ce62bba0e2c15d01b2038413784e7153104a60b89339025106760ed81e5015904a60b8818d033a06ec094409da72e41c407593b7013904a69cb81a103164edc0ae85170a3a14645778a830ce604a44d68abf136e1d1443c86ae83770574577872915c906760c687470496057428b851d0a362bbc57293970e52062c0ce4129a75e06ec094802882e305740b88a4e837704bc1af417182e20574577815d0eca2b520b8c15d14d606ec0b840238046179a0ddc66509d606d48388445038906d627587411cae09a402889910a8a1ec4263417182e21a8c33281b4836f226c45741b582ba145c28c8f751ee2374c2d1870082e3057453581710e522b940c6c15d02f34e640b341718cca1a8c0b887450a2e14740b48179135a081c339417780e61e94367415f891a057a0b8c15d0a2e14646a58d4502e235020b9c18b04d105c62ca870082d70b2c2274167812a28ba0aec16702d6145c28e81b50e8a06ec124872b02d226b40bb815d0daa08640db86730ce2071c43c818b032e21446008a7115b629ba0aec74502ba26e40b3816b02e629d460081c7043205c436b8ab525de29120bbc1b50e8a05ac0dd872b0492057448f81691222059c0b984f919b605dc5228d81286e2ad49a88aa882ef06ec27c81b50e8a05ac395824902ba247c66d8169135a266412b818d02ce145c28e85190daa164410c81b70ce6020c0e381d310e6062c0bb84ab047506ee25b81bb036a1d140c6816702d619940b985170a3a146c9c088030892080436a8ad91a824972100c167119621449c088030e8a05ac28b851d0a32146c33889ad136626dc0b489a50d62092c2ef81c7180229da0ddc1b50e8a059c0b587270e521d3425b875f14be02e453b84f904021bf452341b582ce05ac98281b514ca06ec10b87290405085e9828167017229fc12592b501b2063428b851d0a3625e44d285e1040712dc57141b5a60a05ac3958249031a059c28b851d0a361ccc9c088cb1806200c4288aab032e19e44d689b312ee26943a185df0ec218fc571418d8c661de20bbc16702d628d451e8197090e28ea0b3c16b260a05cc28e85190a362b0c56786d502ce29043a281b514e61d3c9778ab310f21abc4dc82030c6605dc3b08a570e4e0632101d305159e1d140b38a41036a29cc9778ab310f205ac0b98ac30daa147428c86af119e286c1d789bd133a145c415858e836b059c52081b50c664d3a0dac24b260a2b3c3a28167148205ac0b98ac30daa145c28e85190a3612dc563872912ea08640b4899b038e074c4d68591156619cc04184990fed059e9828acf02ce295c124816b0e56064c28b817315861b5428e8673135a05a628e851b0e8a25da0b3c16b260a2b3c0b98ac30daa145c28e82570406059c4dc89bd135e2674339872902d2085c0da4167a60a2b3c3a2816b02e62b0c36a851d0a32059c3588a73038e073c3a7822684071cd40b5818b032a35c455241b78a3a14640db416b82d6080c56693ad14ad080e0b582030e9e02e49688a608407080c0b581bb02e6147428c822d14ea29ec5298d0709ba09ac53792e9146e29c436c81cf09e600844b386b0845b08b437e931f02d60dcc530422f8e6a44d2116c4f9040605ac0dd874d0402292c1168a3484034c140b981cd04f2248446781670da62bd4100422d8de62bd2101c16b260a299457687350de64bea0ddd3050e8a1d2453280b914fd05ae9848203260a05cc1b98aed15be292c0dd816b003a29ea0b5c74509f205ac66d420384924c1428e851b159a2b3c3a28202844f1e1c559420384062b1c3968979134a1bcc28b851b02a61d8c40186330bbd08663a28178842f05cc31c8ac28423147428d872b1d3a0d920bcc51d0a3205e2033c5c923f2195c12a825300ce079c2af931480cf019c014853b0d31080e3798cde8403299436c8a5a83af144c35841bb83761b6c36c8aec8377292c36a8a4c836f057494141b58a2e1464049859082971cd43a786f30dfa33ec8389397276e300c7a781c102ee48dc307814a835b071c75e41a98e9225da0d2c53f0a7a00343d2419d939219ca04ec1a101390636124897482f305744dc86b082ef1d3c39a876082e71ccc01b41718a3a) (ReplayFast.packedGroup 6 0x12b481941a9893e06a2010c4f3004105de2cc817682db21fc0b6414f8686053a157c501091102fe28080be85571e7c22c410388fa040a010c1cf00410aa63978e5e81af035c01442a58aaa19145e282a484070f9c07c81bc80171d440058741272e4edc99f8cfb2462070488687af10be197c13985cd01ce057448541ef80be417a08dc64502362204524402d805a41c2022c331066a011405e419f94564ae208dc555178a15543a8819f03de47f44fb41178236045c10142a785c60a9a136c011056209b2082c73923f101a614181ed020a173c03442a7910e11c2033c75100cd0a963a881ef0c5647f4368888713ed07be2aa91e2805f07bc017429790fa0a5a131c8ad04c6228a14cc7130e2231aa14bc881111e089c4564295841a36aa149c7770efe1fc2148c2af214a417a147c71304d64bc4363428d87be0644386424d894a21a4669886f049a228a145c8690515009e1f288850a021234013924f051710bca0c8e8a850f1c4c6bf4285844e334a140c6e70cae1ce42748867151e39f483192be84ff32b45fa9437190900561a1801484e7094c82b40f389d22194079426f85262c4c5838191166109b61f8877f131109ae389920e84cf0d0c1de837484cb388c54b8a31200901a60f980691c7a035a03bc50500ed098e43e822684af195c02e815d0a722a6a126c80f02b9009e0f48026814f12841de82af014e4e82056c1e7015908d60398fec80171b9c005406d817a2bfc03682848467127442e886919a64c341b586c8815b07740144009846a00cc9cb81a104d633ec42f8663261a350c255874120fe414c9bf8ab709be093c10d800919de03446e78232801312ac9cb81a10e8241fc00482df015908d601988550eca207c3a0937f20fe08d430185f9031a44d404a4235846a00cc26f92e903fa1d0483f937f10aa2adc9cb8765048e207c67d818d25ae0dc430080c5095222644478f5d05ce142c6038c2b1876047c2234247803200340e0423fa74a2adc26340818eaa492c040423ba22e4cf211bc1531ce620340354033806612dc11941bb89d251ca0d7c505053100ce659818d046608dc0dd8c1b0066316c40580e10c6e1ccc6018c870282045411d8bf7021e29540a28917053e23bc4d28c4102b2178c0d786fd095a283c65785290b0632dc7378867080239ea0d7c2330e6606bc0c6423b8e9a1ccc1278cfb275a4cfc432885f1b3e205c073808501de1c9431686630c86024600c8562806732cc31b84e90e9a1ccc60180c728e622c46438821196e200c394809117ee037c52a8141122e04544d285e30bca14a42e38033195d02463a6873301224e2c5de4091849e13a4a398cb70e66031c4108c03190e22c42ab874909f2065411d8abb19361404171809113e60dc4134423b8da61b6c5078cae81230d0c268929d1fe60b8c62083bb0122045466e4237831a32cc31b8c750376306c11b8bf704731d240b042379966306c08f8637266e05020ddc2331966063411a8bf701be300c6438a55122e23bc3998111035f2ef40dd81ae846b052c119c095031908c640482a506b5087e0ca821e845b21240c286628447024423f8222844f204c407805a844b125c4348d7a8423216450082108047008c49441b98372150a011c0231171086601189cc842f008c3b842118046272a101c023118d080601188bc83f7479c0fd41f78cfa2a320e2ccc9264a427a0ddc093212d05060a093fe835f00dc6574155823e055447488eb123a268496f87ee82231ccc08841ab818a232c44d931e831b2d54399818d09d222c45a1801d163206bc58a92b506e24ba498681ab03fa3bca0d7cb55031a300c5998b430eca2d44a1b8911123a06bc0dd83bf165106ee5aa818d1686007458c876516a2300c599943712222474a038a150e9213e439984e9115e214440e88b703762cec1ef844107d106ee5aa818d1686007458c84f90eca2d446018b33286e244450a8749103a22dc439891d035e0f2458f894d0e6613a445788512712124c27d8b09096a11fc1f441af96aa2d0c00e8b190e9227bc98681ae831b2c945a18b550e66300c59981bb162a07140c68b28838b1d945a88b5518062ccc0dd8b15286e244400e8b19103a0cec4258b3b092604620ddcb5518062ccc00e8b192702200c26f92b51d4e03640c592e91676212c594839126762c7a0dcc0110cc5052e0a58de4803b1d3c27f84df003a08c49be41af9676218c58441ab93de4c3459d81cb161106a6434850c831b137c26a876526fe0e444578b5110062c7c4288197286e0a7c48b8915128e25641dc835882f3127c25841718f6a14f20b6c3ed280105a644088a281a721a4069415d910221f402d402382ba008c56a416783162a3a011c15d00461d94577402382ba059c011815d02d2293c395824911da2a0c3a484f9042205b454c81cb079a27bc55f416980461cac0ae8169122250dc557808d145e12ac9bc80c5259e13141e6803882d30574011824902e22a0c0b48cf315e505ce2e48d8881e7204c45940678dd21cdc03340d3894a228a011c15d14d605e407981bb02ba2b940118a8315de29ac06981718496147428d81a881a74cfc4018cfb10a2145c28e851b133e26b42f3867901b205ca011c15d15aa05740798aef14d6008c0698cd115e61b5c5274129813e0a0a082c75300d20a2a079c15d275a))))) (q (q (q (ReplayFast.packedGroup 6 0xab440c8115076a0b2416c82d702a2114c2b183df1b2648c4644409d895a1cb447889a1029d012e5fc83c518ba202c0598501016e0b549de8cb10fda18d4168815319a632e49638c8880273174405881d002630740258bf9019e135c9a18941142a253401e8115275e078c64e83af1975012e009809d1839004e62e833b103a13dc405824b0e92004c5fc80cf0e5a135c9a1928f128225241ee8a15123212b445b826110e6062c7398ae719724b54644401398ba0cec27b9071272e4e8c0d0801301b2322402584d30256515c94741678c8a147a04dc869013502969cb81a1002602948388499106a059c4468cfa82cf12640ce8242815312b41e280b30de2090c12281e703ba017c13380a90562070a0a8c1370c8a061a0a5c1e9256d051683893972746012c0a5815082633af409a81d903be017c0b7412b895a02cc0ce82db048625f42384127a86e2764092c167197101861c08bf90e5a1d2427c8ad118ba033c405884709ae001c48882c3028a247419c833d053e0a84a03827b1912018427282d3024a327447281d10401045e50c8a1f11e2249476e943713b232e40c58240814f13a4098401f90d2029c08b8aa3003e049a054c16f025602a20ccc7ed05660cda0a7c26103160afc1228cb10df2053a0c7ce8d1971060e658814f828232e2057c3c105aa060c0a78495015d04c63788168815f04c409580af005105a60b48262822f0f041a1811681931b3413580c91161056605983c502dd052e05293a6828318d40cd4127834606c40144117814e07ba073c6f10499034662b80e318e1033e62e80e517f102e6644833909ca0b4a03fc73525b5015695a88cb27021ebc39984df19de367c40b80cf01a21e143fc8116806f1ccc03f402f8a020b5424b806b028500961ef8024805b00b45e4802f09be0254585803725b22e7a01bc095161623b404a8b0b16f2036c42a8b6901c62e4421182c5176a2f3c6c0881d03e500be5df802d81ce00bc01692d70e664be46018765006e2e645b28b05174e2f1ca1b8911123a118c03f8b72806f00bc97c8c030eca137c974873325b6007402a802d25ae18dc39992db003a232c9c084df0e9a00dc89a875f036e225c06283c906d6333c8998b5916f608e45b5405583fa06fc1378af91d6500be9c0802d256a0dc40d5402da702232c3d788170ff2300c3b2802d005e06fc02a8b9916ca2e9c5e3881d032e3b2a02acc030eca06fc97c810f05ea01545c38b5b17122e3c40e81971c75015617a876518064e044018733006e0be402a80e317262e6c9638b9680ab1d949c0880316ba2d9c09382f715ed00be016938111961ebc40b87fb0ff21e1439980b8805b1d9460188cb27021ebc26f839125ce0b0401681bf021e00bc5c68b65174e2f1c5c18b05032e0af2017d2e7005a043c6018765005e0bd40df8b5b171239145c7402fa5ce00b417a810f1806232c9c087af09be0e441608765102e1ff43fd87f91b3e200c399802f00a9049e3998b5700ff4b6c00e4055806e0a245b882f916ae2db49638b74805f06fc27e874d006e3a8c061844900aa049c68f8911123a501c9ff81c7022a18c41dd8de7150a33dc03f8493005d049e5af8b5916c61f9414f8e5a805b4b9c0164117822e02e605c8ea7256a093c3a693590e4a2bd43408603224a4d943314117849e13f496c85110a1e505c74f82ed0775039e0da80e717162ee45ca80e316c20cec0a58b6f024e4d6458040e78e662ee45c5880b059e2c0431b80e101ce2d843968d1f1222245c4db88ef134a23440ac85e30bca149c384870b180600dc5d18bb7258e16142c1856d177620e443388b512c61abc01940e797160b3c5808bb901c218dc4058a3f0e66093c0d78b6f02821d3460193ad19f600dc5d1933f17762144432885f176e367c3948529102e039c2f187f30e4a268c4d489a10ca626c4479894b13e219c433c815906b608c40cc818f07f2163408b8839103622d44e78218859f2ee45c5880b0e66300c5d1935916c21d3401b8647176e1d6c31a92c70de62eea0dac1b517710ade20b82b6836b1ccc167803709d251cc5db8bbb0a52350c2749473036a3d5217cc6350c6e2c0a167c733006e13a4a398c03037e1ccc45888af0f5e14f4167837106d62edc5dd85291d7e391c79a874d25f21d7c13781b701be3d8c1ff8b5e859f2edc1678bba85ef1ca40aa42f585ea038406f8b5a85eb2bdc0728afa85e70f3c29040e98f4203a2177c4d508f63012040c4ff01010bae39c887128390ba626c92e885bf073c0e68c1284db073c43c9058843f04746694069a49a01a20f9c925143e0eba0f6c3c12335027e1f2850304a20fbc1a284e12332027a0afc86902bd02063a093b701024e5a04fc48d10d20aeca0c806b013e493a034c47b043d01769b081ed03e6017c670825109d20fbc1ba826d00d1003e007805c805b13f43b2885d00590b4e28090e685a3469c40b834b076502de24b83c505aa02dca2f42cf8a523d52166c13705c10b1691887110e26127c43088690eca137c1e682851b4e220426288a105161f5436842c39a3e03949df42bd81ba0a7c718416b88fa05aa06bc3cf28a100be237802f0996035a08ec4c502390a5e02f822706f60de41a38e3d057a016a146c4e9052d09b6006826c84af1b9c12b41238e6e048a11fc4d50519012e025823e857f) (ReplayFast.packedGroup 6 0x127c3a484f909be314488c881d020630a41e782f3116e06a4262887324fa0a2c04e8f1d0cce3cb2013c49f09f60f94056401f81b63172005c00b25ce007c606804b10aa48c45e9873d01c6308a00fc00b0096007c1e38178803f012c01384f9001602bc3b2849f10aa334c918873d1b3e44643a4801f2032247c491892511e2254450f806117d60cec40e80f1116e0e34055843f079e3fc2057d1a10059007e00f8ca4815b137c1798e6c80c30d9468f8cc28097036c0054027a5d6002e5df8c1d0016009c64e9019123e23c442a8bf906ca063a013c00b09ca30745df83e510aa2fe40258061197622142468869055e0bac013406189ca148c48f88f1017e347c04c8cb4809731dc07191a11969002e60e84f9177e3224269800b193a11ec80c891f009601945fc404ba032247c4ab83df08f613ac67d947310a21b72005cc1d015a002c5fc8061009502163f58e8480c322145df8c8917f206440a487510f6e04dc6218061196a1cf406a89d1037e343c042404b98ee038c65a87510e7a1724139804b022a4ffc9aa803c815b32242698c1d0e9213e45df8cbb0a46247c49088f1118a233c0568bf90322288468f836504b21c9c3828cb51972036443381cd191219040b98f4d196233d436c8df3043a1ac423b857314523bec6ff8ec2815b32242759473177e32ec291891f12860734269874909f2092c65c83a5032a05ec6f9887308fe310c3db8c77067607841fa908b267d02ae6168bd701c6312a042c5c905361c9432e808480cb092403240a990da04d43aa8641231e00ac89640a78a0604d43aa82830b92190431681f103d644b4055802b1d9901960c883df00c90296128873d0b92336409a87550c820d5c75e918f097a1c940ec915d019a198a025c7510c820a6c896802b0abe012a04dc49913a208da032c95711e20964204840d06aa0d443c4404b8156478200fc0d117e5004e65a802d0026007c274804b06860f041448c1d059a06ec2788cb9279a019440c88b5105604dc9b883b50c8a282c6588d930a5222bc7fa888b1fed01960dd8cb909f21d241668c9d07820d0c9898bf909d2026c65d80e7014a286445b8873026e029c37880f901da02b46a680f900be070c03240a787820d0c8338375287e05ba04dc74903a60ebc81f8a1b022a233c04d40a592ae23c464e8c890c7a13541ef8491032e0eaa04dc8790caa1acc36a81671961012e00f931317f231dc27b881d0136307402582e5193a02944a7895112ae28741d788b7197621cc0f186f1145a039c054812f00bd02966218c9d0596012c27b838f071a045425c81e3197621e40d68fd48137310c63b881d003e4c4c5fc872d09d206ec65c809b193a0b2c0528cbb0de2039c644863d09aa0f7c0cb80af081a214405388af051a09ac05481e703ba017a057d2c312b902a6378819f188631dc64e82cb037632e412484e9191218f426a88f907be065c2048339081a0a74428837d014e22bc44f826b168e08a476d40a58e9213dc0e98879075e3f5450e84b925d9026e0dd8cb90e9231dc40e84f726262fe4396824909d2310c5158cbb0caa02a4052809b1006334c4568c8910a213540578261122224544bb89b10ba619e2057c72d049217742eb929e814b06ec65c80a90e5a09242748873110621fc45b8285044e286464488ad11e226bc4ba849110a24cb204dd31317f206ec65c80a909321d2440e80a5013623c44d0809d092205046448cb110d21bfc451409b923e27c404d88388153062c0cb815f191102963f187e51e7e229a04ec72d049226bc4ba85d50ce619e4369943a813712643198635196202d437f8243038e07940ed827700be4e6a00fc01f2476007c6218c5d101613e43a4809d17f2033c39680a5193a026c50c8961015e206445a8137015200e491884c509964fd2054cc9d1886322431e83df015211340e98cba8137135c04d40af916e0ebc4398cbb0de202a40698c8881534cec0cb8124814b135c396880b188612640038949123209840c5815f19124b5465c88670df239cc45481530d3a091444185b11d450276052809d1939026e478894304c2112c1ad818b19120a7404d409da0e24e5c9d180d903164cec6444007800e112c05c835c80971d141ab8cba803f317463b881d003e038c5fc401f87a6310c62e907127464cfc090912f1912446414f8fb6802700b4009931309d20f2c5fc804b015e0a2464e8c1d003e32240548cbb037632e404e8819026e05441da82d919ee364c063409d875e40fc50c811511e2193c0ac404b805a004c1e580b3009604c460e404b98ee207427b802d00260f2c274931301661d2425681bb1972012c64e809d19761bc40538243048a21a442f81e703ba070c14b87eb071502763a481d310f20ebc81f86551436045446781750d66191436a8cb0809706ec65c80b3079612b40cc931317f21cb427482f115a210dc112814b05ba322465d80c709aa065c32a871302da089c02d88ad0fe60d1c428837706f60a7406c82611222245450a8959136222dc208867910ea21dc241852b12de085a009c01318ee48ec62e801318ee05145fc84d70e5a033c40583c51a7602cc27c8749095a012c64e809d1432247c4b080b719761bc41218245038e062c13e8261022a245c0c389a50c6617942e38151020a060a05bc4f9078a1a8c0e98879075e)) (q (ReplayFast.packedGroup 6 0xf0c04e825309861c7438b8251123607e4052809f036e1d7a052c251170a30243918c3c813f0f0c1e383bf0986086a04ec4c309fa4e1204dc60b0e49003e0079040811f24c402881c481171ccc3ad40858e66031a03dc0730ac501de30f926a801f4f7c00740718bee4a02033d2ff00ce4e8c04a8b3480d721143314067a5fe019c034c3f301b5019e97f8095168901963e98f4680731354072880b0071018631b816080bf1cac9e8401584a2005202ec5a715d500ee01d80e880970f1c8bf400ba5aa453c005404184120a52012c49f004900f63bb87731111009606283cd259a009201cc44b229e097a015cf951bba085476440279d8a3acc1078daa804701442a0401f9c4e40a417e8fe4802705f48714007800e009c00384e9003e008c128801306860f0455881330a0a00546d08525076204fc07c805f0fb60b5c03d822700ee0adc38886e08027008c476800700464c4c00f8013007a027c7468c9d0056018463b803919da3b6498e881d1dbd00e6003801f004600ac669886909d20dac025402b8026001c0119313003e027c102803d27ee3a3464e886f14d20b9c621806100723f4c673802a807300f4003801f0046027c0099313040a3a3464e8061188629a41738cd306d60174015ccb50056207463b402b9d1a32e41028a6919a6203c91887110e2621bc4348039197621840ae822700821bbc65880970a5246d4015812d1d15010644f87d5053100ae36586d1113a00ac0208fae807300e44dd83ae80c3310c1658c7680bb001c00f8cd306d600f40118c43013e004c10293131d1a29a417392310e2a1c4443484e9085a1b241f385e9037a07fc021816908161bbc35f8b470272189a025c433098a3362011c00700460f34979801e8047008c00f8013040a001c025834307823a3402e806527ee21a40304065800e007c025802306860f0402e8e8d09d221bc9e6801310d248c4669880f183a1c4410284f917f2327465c81cb03261d246f986d3074a35e40ae828e80c3417c2518aa3040634c202ec0fd0e8233ec82f81568097008c009803d183a327463b8103188500f600f8013040a001c1e5886909462a8c698829107ce03f407c8e8d0379008e00f800703da007c1f28013040a001c274822510d212340af9419057606ec6698cfb051606f4407801900d622849e48470803f036c0098007003e0d0c1e08c89196a00f45fc872d00460b8464e847b07be012c558850510320ec47f0805d1975012e5fc8c1d075a4062011cbf9022a04cc60e83ad27fd007e0258cb5007a327463b8013191211ec1ef881d1fc232ec5fc872d0322135412484ef000e06cc12e8911122a24744b8895920320d0411f8c1d0f42007c37781350235007e568834f1962007c1408cb8803f135423d8109003e023c04b808b0392008c7c7404b8096004c102800718ee322465a803d17f2064439684f51a6e32ec488891d27fe501c08a81c7054a06ec278853d196232e40df82b4809703d460e4013800e009c003802d265e004a013c101102a009a01ed313000d00e63a2826c805f00840e786d700d1009e39e8ecc804b127c26f885d10d2087a005c4d726e9001e003800b11da3172005c00b11da001a005c0070512001c005885517f231dc0718cb50e7a02a2005c00700163344003800b0512001c10280a50025002e00388ed0015007e36d82ee8017001c1448c8909a62efc0038c770676002c65a873d27322fe4124801f193a11ec1ef84ef00ca0e4c50c823f10a2207408989711976244409383650e0632e445b86e70cae21cc34d8274803f2efc644800718ee002c65a873d014d002e269880b01c62fe43a084eb272e41c49db818b01b203ac9a18941128a25344ac803d022a002c64e847b07be215c206400b8a0604a2003c00b000e317426f801f093a21a4669885d259e047200fc01f000f002c0038205004e009442e84c50071009e9678205004b46840094007800e036c60e40078016009c00383c72619001e102801319124e642698bf9005e310c14f8007193a18f41ef80251976244c0338cb8800f00bc10280130e7a001c0259357225e3b32025cc890546310a003cc89005e0814009939917f2001c25f84990a021d2427c809b13a232e4a1b8911123a09e40e38b0f222a01c41cf85ca800f12643a484f90e7a32249a58007123a09e40e3809911061f72003c4990a02310c14f939917f2134c4888941286e32e437c88671cfa1e34401880d000e0d6403580d9067222940918ab91cca04ec085402f840a004c9cc8bf9191212b405983c5005e327402584bd0982021467a89d100c20b1c65c804f0df2219c34e4085898212f41ef83c5016612b427c939917f20cdc19787eb0592018465c8e7302a621cc40682571976074c9298d8080c30f7c3a484f9286e1cac1c18911022e32ec48e86f104f24ffc08a83b7103222dc43984410832228a025c20500260f14256873d013222bc16c8084805f0f1405984ad0e7a0b549de82dd065e1fb467a82c701f600bc2e587f90ffe1822017c02f00b5009e00580db040a004c6448c7727320cec5fc884b103a327424c8119122250dc04d8cb88017002c62e8c0b1722137c00f8765093e21546328be9004e315c80c891f124a23c450f825b26d62e4462e802718ae072c66992310e7a367c631885517d21d94632819310d2) (ReplayFast.packedGroup 6 0x6c60c8cb1022200dc0058caf195a32c45db8009014200bc0734009806e2edc00480151962006c60c874f003a32b43958b3f0a06464c08a8733004219843b08c590c6627e2005c037003630640048cb10dd6337c005401b806e006c6578037260a32c200dc4f90012007401b8cad0e5632c40258bb71442039a00ac0371962017c05084f3002a32bc43c801b1832074c02d8cad09da1b4c21a401b806e006a00ac149006e005406e8c18802b016c1388037195a32c40048c030096022c07b81bf176e193400a405f806e03d460c8cb10012300c02d827f12222474a0381c700962edc2918021195e193444286eb01b1016e01b80a9196100de030803700c2012c004805f00b6137c3998765037e4ba496d80d280b7017c0258ba50096002400e805b286e1d945e0405b80c2016c041803700be303a041c06100b6244448e804b00be2e94a0385230126323a02fcc0300c1016e02d89151362244448e80610096002400e88cb006e1d94428808316e2308402f8c1e8107018401b93ff280e045404192eb1941020e03084df009600b404c8ce90fb2056a02dd2eb01420184004801d122a2564025805b005a059411f405b953a0182025d30900c1002604180090096420402d4083896e012a004c04b2732002200dc14901b90026658804b19be02ec60c863f0e9a2cfc0338bb70e7e13e40418c73023e118c49189510012206488f8c59020e032c00d808f1e9900262e4874d0e7e002485b40839962012c12780d11962012c66f80bb1832019c5db80091042012c27580988013194c3a486d30b9218fc3a6873f049e03fc316854724d6045400493ff039a075a025c04b00c3001c02dc0951695012e9ac873525f6185c9db9071272e33ec99f8c030dfa226c44b84a7156e091c08680bd1a8644cc0628337187d00e6984802c8043002c00e8c03040a03dc0df8015195a323465e88cb0e5a00e200ac01d0e661cac00a80210096306463984f525b632ba025c72b119600e642880d525d60282010cc031916303c634874925f201840714015840a300c00a8c8509be012c1c892d70042043c0718c3101861e0200ac01d0e561ccca1b8911122a24744d88015264603cc27480850aae4b5c4288c1901aa14549ff9407014232bc08a81c711060b8c37580c920d9005600e80152702232c26f804b0722367c432885f0042043c3f8805b1c721fe44158e3a802b32ac60c8c59007230fc2919407203232bc0e38a510141002e00e8c03006e044401680f7037e32146568cab01ba020c3948a5501be24544d8800b18e6039401b8c03190a4c8c042801510a20f7406a851507d20284657847703ea0a9a005c03701ba300c6428a55122a26c448b88ef01be1ca40058cc718b20454991885101aa14540508ce1195d039e6018c8481c7300c59640dd81062cfa06cc74b1445009e013802c80831a3c020809e815711f464040218042317a049c1c70396024c050401d97fe1ccc05492fd003902a643386f302a60aa45338d9b0ec500765fa8bff180606fc5b1873325b64bac00e80d28143328c97c80a917e23264651938110062cdc050866125ae327c01b8c6d0e5a037c31b81551829028659b80a917e2315406e8c991946232c9c087330f5e1d3425b875f021e028444b8e4e81533264651938111961ebc05584b7015102ae6518c99256a03640408c15166e198496b8c9f031231b2034cb45015613fc034885d166902ae0748b4f01ce2c5c5a280ab01c62c9c11980da81d32c6c8d08b3501d22cac5a292eb0cc22cf44258b2681d30e04055c0ab1689039e0738b4f16162c5c5a284df23421d949758b3516a64f0409e8b3c81cf2c5c58d8b0b168a1cb49758b3d2032247c4788d1f1a6e2c9c6f88b3481cb043c71740e180c6411c06740d5867e08fa025c4fd078e144426080c509521f2c27e83c7026e191c934804a81a707f407b8ca11d65030624580c081a31cc42e48dce80430d3c0108b1101ba2fea067c7c923a1008658880df01c20082045c74b0dd6022a009c68d002503365d78ba2818f12f48dc40af815e099454b8a5c817f3c0405f8ddc813b346404e40bf840e3b2205cceff040e3b1a05bd2f9000d02d63238006804f009c05a8207042a3bf205acdd9041636f2059c435000d02be13280af0afe159c70d40af9c2615cc8044003a64a14fc8258002815b1c5465f40938e664dfc3a586eb092622144f789c101164674453859d1571020e003864700a71d3c97b402598064eb40e0402197d200845e8803717bd00860108b5b26122fa2010cbe9260a2fa45ef8be7039a020c58692cd03aa2f545f086d9012e024c01089090442014c5f28195004a2f6a029c05317d100864af80ad17b600849758bdc815b4b345ea84d9093e0ba49b58bdd17b221e40b5409388fe11f4056408397ce07343a484f917be09e448f8921135e23145f488cb0eca300c4288be517b6065436b82230a2a08740b18bd50e52020c049852717c62f8437d864920f502b65ed82e917b902ae05580db09b23a6c24f80da8157001c04a8b2a8153205c3a6937d0b9a1e14399938109be093c95a8e9f0c2e1c943018a2701dd029e4658c0310ce4bfc40f40a58c7e1cc411d8cc8813f1a3c6de82131d6502766878ccd040e349203acd3b073a027412984cd04a213f404f849308d611b403a8306813f))) (q (q (ReplayFast.packedGroup 6 0x37a00fcddd0012034c7c6400f8232049499e40099aa200240a2812508ba1724095811903ee49ac048400980123544007860b1ef200c400f810502960224013889e803f354401890ab0c2a184c67b81a500aa00fc0158020801f003c00f901101ee002480a913f1e36045c016820d113a03d2007c12b003e00246a8800f0046041449880892046033408180b901c9008e6a881a500aa04a48118725019a19f4814400fa156007c004861f0c3a003c67b81a500aa408c01f80cd20521a2c93280219f9a3ac48178fe720623bb403190491125003e38a801f0012157400788ab026a499407280891dda081c793400f9aa2003c08a9022801f0224011800e803f00246a88e151c521eac00f853d0a8204a40068a1723f204d4305813c803f1eac6a8811301a201342a1867d028900266a8801f1c2a0084713808b1c4a00247168125006305c4095860b0d2100260108e270116389405987e31aa200247cf86110d8a372409290ab1bda182c0138cf7034a00fc094911b00fe36e40658058804f049430586c5020a24c401340098042389c0458e25107a04940108e27011638943f18d51215637b400486650252304401f803b1b7200ae095860b223500268558ded0042389c4988db90cda002401d402180421afc0159265017e0392015c0210d6e354406840218fc635440998cf71bf235448559265034a37b401f8db902521a2c33e812b237a38b43928da91126187449480e11c55007e6a8808d1ef2007c010802b006233dc02590ab24ca0694094868b0cfa038c7748207011a024c2a38d511fc63ce481380f3237a224c3ec8ead125240948238d28809735440994031803e1afc0ab9265017d00ae7bc801f011a024c6a890210062182c0928105126200aa018cd510256182c09281a5223600aa00fc08d01261f8c0b780b32042012c67b801f1fca185409286131d5e00b4855902b00ce3f2c69489351276429c01888db12da2b841a7810f1cf1012e049808d02de40846a8813900963f2c18180570252195c04d4057827235440258fcb00e239e430a8125011e3abc0b88eeb15c2015c816416f9aa203940b786b701a105be6a880e50267024433e80d08123044c068804d0a861ddc3b980910cc50396016813301c905b608f81372282182c0928725005a04cc35c416b8b5e37aa080c1011b6905a605b916682cf032405e8db482cb04a409b8adc82c706fc02040a99d8e3b040548ebe813b027401641619b8a37040678dc68243061430a90af20d50126095811b0241001e024800682bf4bdc00340dd81ba001a035c06b000d01be037800682bb4c8400340d181a2001a052c0a5000d014e0298006804b009400340ad815a001a042c085000d023e047800682b7071400341599e1a001a0abc4b7000d0556768800682a33a9c003414f9196001a0a5cc4d000d05266748006828b337c0034143a702001a0a0d323000d04fe97d8006827b3bc4003413ba13e001a09cc74b000d04de3ab8006826b1b9400341338dea001a098c6f3000d04be3768006825b1bac003412b8e9a001a094c72f000d049e3a78006824b18fc00341238ec2001a090c75f000d047e3ac8006823b1cd4003411b8e66001a08cc731000d045e37e8006822b033481441139992001a06ac6fb000d025689a800680b708bc003401581aa016c00a407790fe050a02aca17001a2842017c149005e00e602a8076805f1d0426e88af012a350c9a380c4802b044c00a8b410eca2d3408a8b39260a06340178038822b4bac5a0411380362cba088ca69233d04366e8889d1bb1042e77f80a91ded041e7a38cea814f005475381a7014d0286050810682133fac6fe80c91fdd01263a692b515ea0124323863f0e9a17b40868681094d041e808901b015e3892050c1070142030470a4107a016034c70e4103811a03dc0449028820336dc05e8db281ff040407f80d3019e3822080cffb1c0e036480040ff9c0602347fe40b99f1602e406086bf1f0503f678f80d31e3103ee71380c1203903d607a900281f337747bc80af1f0903de06980cd202503d670580d31ffd03ae0758dd681e7408480d88ab1e4102ae05580f31eee02847c140f3819e02f47b840f19eca3d8c0548f6a81db3a5445040ab9efe3dcc0548f8a80d301a4003c00700ed020604080ab186e11ec61740ab975e02aa075cf8b01b23dca074c0e91ba6376c0548dd481cf479407340e981d23ddc0578f8281d3032406c8f7081cf33dc23840e58de20692071c6110135037e7b68ddf041a3c0a06ec6f30df64c9206dc48b0fa607ea004c7e5001103662c2800881ab18e400440d38afe0022067c57d001103362c4800881971b6400440c98af20022060c573001102f62b88008817715bc00440af8ada0022054c56b001102862b380088133152c00440978a920022049c58d001102362c580088117161c004403787ca00da031c063019d004e115801281071b0c116401b9806006a040c0cd16fd008e3d5802280ff4dfc0194077812a0052037c6f30eb21d5c93c406b810201fc9a981fc80ab12dc02a4069896e00b2030c06f0181009e11e802680bf46f403b867f00d5016e31a80088037001c00d404ba15649c42f582b8806f12344274021812e002200ec5bf015e002200dc08d002b01a442a80db1689002e33e8286801300dc65880a9006e) (ReplayFast.packedGroup 6 0x4c403980e7001e02d408f817f018608d4022831f002200541f180e2801f0354004812d00e648448f2800f01aa006c0678f2b116a3ca200dcf23116a3c92007c0031ded002601f80b5022e00b400180d50262002400780e901e20824054817f0222010c00c8024801f001c09680b50066045c0168009112e224400086ad1eca082400d8ec0801302d4004800301aa045c77b8ef9015e042c6de80c3065a3bca004c0090006035400e801f01d2225c00d40098042045c06a8003005a007400f80e9112e001c09680b50066018c1098de11baa374c04b80991122000441e8403236e280c85482ab140a23344fe90470cde1e7c08b802d0426225c06a8131004e0bc40078ac900122014108402788be028c6e580871b99008606a8003003a007c07486d31ec63d94057810c803f02d406a812d022e2bfc008848b1426094400f860f023e04dc096813100a9007e096811701aa02d457f848b04a2004450980050a06030c08f813702620c6c03b860f0069007608b80d5025a007405b8aff00a6122a00ec0b701aa000c00e8897022e00dc00dc1170262006c67d81be801f1e9c3f881411b3d000e00180d5025a045c098802b003e003c0108125005a37ac0204021823e04dc24585430a7e1ddc2f58034801f00ac08f8137000603540968131001e140c2f49051004e00842f580548043183c010402781aa04c4013400f805603540988027022e035401580b5026e00c4001801f026201c4134814d001e49c4003812d005e00e401e8ac10bd2010406380a5005900f606a812d0262150c825803d114100e6821921b1cc6055426280c71582506c1e88081021100c6023806c805f00ac06a813124e204b408b8333066e00bc018921b1582440c026403198de0174450402f873a0552015c117016e0354015804700a2015a015c0d50262055c29f40038006045c68880d5026249c4096801584a207f426184cd085634946878d35174234fa001c4c304a20354098812d022e00542458002802b130c26484cd08de22340ae400f81aa04b408b8cf7002a13342648d1908d6003a00ac12d026203540d28015001a4c940484015825a04c406a81a50232158c908877f0ee605240dc91bc801f04b409880d519ee05dc9388007022e13342618d110856005450b800e802b03540989271022e344426184cd085604b40bb8cf7000e003423c800f8666020469f400781aa04b4098802b016202dc0188007029e069408c916520964844008814900be01d40a34007801e02dc017802b000e035401c803a801f00c405b802f0056001c08b812d00d203540988079142e003c02d8a68801f02dc0a88ce3001e005201cc0c5016e00bc0158007022e01a406a8131029e006c44b80ff0412083401c8ce31b62033c6db4039837e350c01c4031816e00bc003803100960072018c0310097225c0a7403181aa04c493880b7005e00ac0038117025a01a40188051244e150c450804b26a600f2025c1bf21c6136491c400f801a11e405b815b0292003c3e9890d168d00be01780c4808b030c039921f19ee0112017c0d5022e030c01580b102620f241e187bf0036012c0328059025604ec017405981aa04c40b5804702b5012e08e804a8057001c08b812d01aa04c40158059024e13fc06281230a1e02dc08c84bf018600146f588d3065a02aa02cc48b03fa018406b8afe8057045c035800701aa04b409880ad00b202dc0df80370232048c09381fd25d2136c06d813b0056181a031cebf1d8202bc6d5400789be001c09681170a1e4ba427f81fc80bb04949f74059825a045c1ec82e903f9001e0628137016a045c03480d5026202c402c8157000e030c3df83c9005f0354096814f028621946cf881700f603ba003c11700d2031405a804100ba093c01780a71a86001a02ec131022e01a4020801b037d016606280b509fa0f0c9a6850f018613640b1404b82a2137412381068047346401140318062012a026d04b114100c60188ce3040e084c0608f128063012c0188ce30412371c05e8dc2802704b4009404b8202013477280c11dcd004e0988117009600ac009889b02b100fe095815e8027012c8ef80b7007e04c4009811700af055c01bc02d001700540058dd68057037485a802a802749c40098dff09c600da02ac725141a020c450404d8202059c0468ee2807f04b401f804b0262045c560853f264a044a01fc04b0262013494085430eee1ae40968055072e049c01f405584a200fa025c0b721ca007435f813122821ae467b86c510a6034400a80ea807f045c0fe403b82c203f406c808d1e2d00c67038e05017a3822015c48b024e048a005cec304263d9a004c0090056002c0608f8c801300247c2400b8076002470e802b1c4a02ec07d803101423544005803b023200ac8f0400b809a11e400580d08077002401580a10062387471280bb01f604c40444031805600240188e1d1c4a02f4714403180620234060901e8063408c064901a805700246ee802b0061007e08f813724ca014434685f70bd601743928777003e0604097866280633e140648f9a805700ac00480f88057054c013c7ab024a14f2010c11f026e1c940b28a430eee14f200fc051030227ec2e240098012007c0108ddc8047047c03e816d01c60814090402181b23e6a00fc01f0c26046c09f913f022e22744488069127a)) (q (ReplayFast.packedGroup 4 0x4c408b812d000600140928137000e002407183e30ac20214098812d01aa04dc08f8001000e049408b8003000a002407186630f0a1ddc44d881702b1002612a824f04a602745348028800f182c008800d07c634ec3924005823e02d40b4807b046a1dfc0088d3b0cc6038a000c003112a000405a80d5025a045c002800702d2030c254803315263bca003c0031136227406a8131000e03a2002c0b502620354001889d000a03a444d8007829a0562002c00301aa04b408b80c3092e0012001c1570236002c0018009022e00b400380d5025a025400b8013001e005200bc02d016a00cc073861524360b7a00ac0950016000c0048117005a010400a80139a7e0834666400b82360354004812b0262450435c81171a3246f439285cf0016035408b812d016e474c57f400b81aa045c0048023227e004c096807d19ee00b405b8333001605f402780288007002408b802d01aa04b40988003243e285c00d8017049e29a404f401b81aa04b40048a17243e045c098811d023e29a405b8036802f000c0958123001f002406a812d142e005c90f8897022e00b409880b50082182c0718a69048e01bc42684e319de4c5c14940038012045c016800301aa003c01d80411a4a005608f8137025a04c430580e300de06049b180ec801f002406a812d022e) (q (ReplayFast.packedGroup 1 0x4309861501aa04b467b811f016a000c44d81b7029e12f426083d6800b049400080031136035409680050032158c0a08d9f02b1001606a811f0002) (ReplayFast.packedGroup 0 0x49007e000c44d8141000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31930 : (runProg 6 (evenMask 217) (s31930,get4 s31930 0) p31930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h56 h63 h64 h80 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u48 := (R u64 (R u63 (R u56 Z3272 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 Z3273 56) 63) 64)
  have good : Claims4 f s31930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2731 u125 125),Z7706,(R u1 Z3 1)⟩,⟨Z563,Z3847,Z563,Z563⟩,⟨Z1322,(R Z5160 u48 48),Z1322,Z1322⟩,⟨Z1970,(R Z6825 u24 24),Z1970,Z1970⟩⟩,⟨⟨Z139,(R u124 Z3033 124),Z139,Z139⟩,⟨Z768,(R Z4234 u48 48),Z768,Z768⟩,⟨(R Z1437 u60 60),(R Z5587 u32 32),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2166,Z7054,Z2166,Z2166⟩⟩,⟨⟨Z289,Z3422,Z289,Z289⟩,⟨Z1004,(R Z4740 u32 32),Z1004,Z1004⟩,⟨(R u93 Z1590 93),Z6126,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2290,(R (R Z7302 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨(R u65 Z441 65),Z3632,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1148,Z4942,Z1148,Z1148⟩,⟨Z1832,Z6518,Z1832,Z1832⟩,⟨(R u113 Z2513 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u103 Z2832 103),Z7798,(R u65 Z29 65)⟩,⟨Z589,Z3886,Z589,Z589⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨(R u103 Z2020 103),Z6856,(R u103 Z2020 103),(R u103 Z2020 103)⟩⟩,⟨⟨Z166,(R (R u124 Z3100 124) u128 128),Z166,Z166⟩,⟨Z895,(R Z4403 u48 48),Z895,Z895⟩,⟨Z1453,Z5666,Z1453,Z1453⟩,⟨Z2188,Z7085,Z2188,Z2188⟩⟩,⟨⟨Z314,Z3463,Z314,Z314⟩,⟨Z1028,(R Z4794 u48 48),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6222,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2324 109),Z7372,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z486,Z3672,Z486,Z486⟩,⟨Z1182,Z4979,Z1182,Z1182⟩,⟨Z1852,Z6666,Z1852,Z1852⟩,⟨(R u49 Z2531 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2916 u61 61),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z615,(R Z4079 u32 32),Z615,Z615⟩,⟨Z1370,(R Z5367 u32 32),Z1370,Z1370⟩,⟨(R u103 Z2060 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩⟩,⟨⟨Z191,Z3321,Z191,Z191⟩,⟨Z931,(R Z4496 u48 48),Z931,Z931⟩,⟨(R u93 Z1486 93),(R Z5774 u48 48),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2230,(R (R Z7193 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨(R u103 Z344 103),Z3527,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1056 29),(R Z4850 u32 32),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1761,(R (R Z6309 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7407 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z509,Z3726,Z509,Z509⟩,⟨Z1230,Z5014,Z1230,Z1230⟩,⟨Z1868,Z6769,Z1868,Z1868⟩,⟨(R u49 Z2578 49),Z7525,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z2976 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z696,Z4163,Z696,Z696⟩,⟨Z1400,Z5467,Z1400,Z1400⟩,⟨(R u109 Z2128 109),Z6960,(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z263,Z3375,Z263,Z263⟩,⟨Z979,(R Z4572 u48 48),Z979,Z979⟩,⟨(R u93 Z1531 93),Z6022,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2267 u48 48) u60 60),Z7240,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩⟩,⟨⟨Z385,Z3574,Z385,Z385⟩,⟨Z1122,(R Z4910 u32 32),Z1122,Z1122⟩,⟨(R u103 Z1810 103),Z6362,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z544,Z3793,Z544,Z544⟩,⟨(R u29 Z1260 29),Z5092,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1946,(R (R Z6790 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u113 Z2617 113),Z7589,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z2747 56),Z7735,(R u1 Z12 1)⟩,⟨Z568,Z3855,Z568,Z568⟩,⟨Z1328,(R Z5203 u48 48),Z1328,Z1328⟩,⟨Z1975,Z6833,Z1975,Z1975⟩⟩,⟨⟨Z148,(R Z3051 u127 127),Z148,Z148⟩,⟨(R Z774 u80 80),Z4275,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1441,(R (R Z5603 u32 32) u48 48),Z1441,Z1441⟩,⟨Z2175,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2175,Z2175⟩⟩,⟨⟨Z294,Z3432,Z294,Z294⟩,⟨Z1016,Z4745,Z1016,Z1016⟩,⟨Z1643,Z6154,Z1643,Z1643⟩,⟨(R u45 Z2303 45),Z7309,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z455,Z3639,Z455,Z455⟩,⟨Z1167,Z4953,Z1167,Z1167⟩,⟨Z1836,Z6546,Z1836,Z1836⟩,⟨(R u113 Z2517 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u56 Z2843 56),Z7818,(R u65 Z34 65)⟩,⟨Z594,Z4012,Z594,Z594⟩,⟨Z1353,(R Z5322 u48 48),Z1353,Z1353⟩,⟨(R u103 Z2025 103),Z6869,(R u103 Z2025 103),(R u103 Z2025 103)⟩⟩,⟨⟨Z176,(R (R u124 Z3104 124) u128 128),Z176,Z176⟩,⟨Z906,Z4431,Z906,Z906⟩,⟨(R u124 Z1457 124),(R Z5693 u48 48),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2198,(R Z7095 u24 24),Z2198,Z2198⟩⟩,⟨⟨Z328,Z3488,Z328,Z328⟩,⟨Z1032,Z4820,Z1032,Z1032⟩,⟨Z1723,Z6254,Z1723,Z1723⟩,⟨(R u45 Z2334 45),Z7384,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z492,Z3679,Z492,Z492⟩,⟨Z1191,Z4984,Z1191,Z1191⟩,⟨Z1856,Z6743,Z1856,Z1856⟩,⟨(R u113 Z2550 113),Z7491,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2933 113),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4094,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1381,(R Z5377 u48 48),Z1381,Z1381⟩,⟨Z2067,(R (R Z6938 u16 16) u80 80),Z2067,Z2067⟩⟩,⟨⟨(R u1 Z195 1),Z3326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z936,(R Z4525 u32 32),Z936,Z936⟩,⟨(R u93 Z1491 93),Z5962,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2237,(R (R Z7197 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨Z353,Z3533,Z353,Z353⟩,⟨(R u93 Z1082 93),Z4862,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1773,(R (R Z6318 u16 16) u80 80),Z1773,Z1773⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7412 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z515,Z3733,Z515,Z515⟩,⟨Z1238,(R Z5024 u48 48),Z1238,Z1238⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6774,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2588 49),Z7546,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 (R u124 Z2985 124) 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z719 u80 80),(R Z4170 u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1406,Z5511,Z1406,Z1406⟩,⟨Z2150,(R Z6978 u24 24),Z2150,Z2150⟩⟩,⟨⟨Z270,Z3392,Z270,Z270⟩,⟨Z984,Z4649,Z984,Z984⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6054 u24 24),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2272,Z7267,Z2272,Z2272⟩⟩,⟨⟨Z392,Z3581,Z392,Z392⟩,⟨Z1133,(R Z4916 u48 48),Z1133,Z1133⟩,⟨Z1820,Z6386,Z1820,Z1820⟩,⟨(R u49 Z2492 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z548,Z3800,Z548,Z548⟩,⟨(R u93 Z1287 93),(R Z5097 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,Z6795,Z1950,Z1950⟩,⟨(R u124 Z2662 124),Z7619,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z2777 126),Z7743,(R u65 Z21 65)⟩,⟨Z575,Z3868,Z575,Z575⟩,⟨Z1333,(R Z5242 u48 48),Z1333,Z1333⟩,⟨(R u103 Z2008 103),Z6841,(R u103 Z2008 103),(R u103 Z2008 103)⟩⟩,⟨⟨Z158,(R u124 Z3086 124),Z158,Z158⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4295 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1445,(R Z5612 u48 48),Z1445,Z1445⟩,⟨Z2179,(R (R Z7075 u16 16) u80 80),Z2179,Z2179⟩⟩,⟨⟨Z298,Z3451,Z298,Z298⟩,⟨Z1020,Z4758,Z1020,Z1020⟩,⟨(R (R Z1656 u80 80) u128 128),Z6178,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2313 109),Z7318,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z471,Z3645,Z471,Z471⟩,⟨(R Z1172 u24 24),(R Z4961 u48 48),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1840,Z6574,Z1840,Z1840⟩,⟨Z2522,(R (R Z7466 u16 16) u80 80),Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 (R u56 Z2851 56) 64),Z7834,(R u1 Z38 1)⟩,⟨Z601,(R Z4032 u48 48),Z601,Z601⟩,⟨Z1357,Z5342,Z1357,Z1357⟩,⟨(R u103 Z2029 103),Z6903,(R u103 Z2029 103),(R u103 Z2029 103)⟩⟩,⟨⟨Z182,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z182,Z182⟩,⟨Z921,(R Z4452 u48 48),Z921,Z921⟩,⟨(R u29 Z1469 29),(R (R Z5712 u32 32) u48 48),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2211,Z7158,Z2211,Z2211⟩⟩,⟨⟨Z332,Z3496,Z332,Z332⟩,⟨Z1037,Z4831,Z1037,Z1037⟩,⟨Z1736,Z6282,Z1736,Z1736⟩,⟨(R u109 Z2357 109),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z499,Z3710,Z499,Z499⟩,⟨Z1195,Z4995,Z1195,Z1195⟩,⟨Z1860,Z6754,Z1860,Z1860⟩,⟨(R u113 Z2554 113),(R Z7501 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2946,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4104 u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1385,(R Z5426 u48 48),Z1385,Z1385⟩,⟨(R Z2082 u120 120),(R (R Z6943 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3335,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z960,(R (R Z4533 u32 32) u48 48),Z960,Z960⟩,⟨(R (R u93 Z1499 93) u125 125),Z5978,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2241,(R Z7203 u24 24),Z2241,Z2241⟩⟩,⟨⟨Z366,Z3540,Z366,Z366⟩,⟨Z1101,Z4883,Z1101,Z1101⟩,⟨Z1789,(R (R Z6330 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z524,Z3741,Z524,Z524⟩,⟨Z1248,Z5058,Z1248,Z1248⟩,⟨Z1924,(R (R Z6782 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z7555,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 Z2991 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z724,Z4207,Z724,Z724⟩,⟨Z1410,(R Z5527 u48 48),Z1410,Z1410⟩,⟨Z2157,Z6986,Z2157,Z2157⟩⟩,⟨⟨Z281,Z3397,Z281,Z281⟩,⟨Z989,(R Z4656 u48 48),Z989,Z989⟩,⟨(R u29 Z1565 29),Z6078,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 Z2278 124),(R (R Z7294 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3589,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1137,Z4927,Z1137,Z1137⟩,⟨Z1824,Z6422,Z1824,Z1824⟩,⟨(R u49 Z2505 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z555,Z3827,Z555,Z555⟩,⟨Z1304,Z5128,Z1304,Z1304⟩,⟨Z1957,(R Z6806 u24 24),Z1957,Z1957⟩,⟨(R Z2677 u120 120),(R Z7639 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2787,Z7770,(R u65 Z25 65)⟩,⟨Z585,Z3882,Z585,Z585⟩,⟨Z1343,(R Z5258 u32 32),Z1343,Z1343⟩,⟨(R u103 Z2012 103),Z6849,(R u103 Z2012 103),(R u103 Z2012 103)⟩⟩,⟨⟨Z162,(R u124 Z3093 124),Z162,Z162⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4351 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1449 124),(R Z5653 u32 32),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2184,(R (R Z7080 u16 16) u80 80),Z2184,Z2184⟩⟩,⟨⟨Z303,Z3456,Z303,Z303⟩,⟨Z1024,Z4778,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6194,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2318 109),Z7356,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z479,Z3652,Z479,Z479⟩,⟨Z1178,Z4970,Z1178,Z1178⟩,⟨Z1848,Z6630,Z1848,Z1848⟩,⟨(R u49 Z2526 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 (R Z2863 u24 24) 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z611,Z4070,Z611,Z611⟩,⟨Z1362,Z5353,Z1362,Z1362⟩,⟨(R u56 Z2049 56),Z6911,(R u56 Z2049 56),(R u56 Z2049 56)⟩⟩,⟨⟨Z187,Z3317,Z187,Z187⟩,⟨Z926,Z4492,Z926,Z926⟩,⟨(R u29 Z1477 29),(R (R Z5733 u32 32) u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2219,(R (R Z7189 u16 16) u80 80),Z2219,Z2219⟩⟩,⟨⟨Z340,Z3503,Z340,Z340⟩,⟨Z1042,Z4840,Z1042,Z1042⟩,⟨Z1755,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1755,Z1755⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7403 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,⟨Z1199,(R Z5003 u32 32),Z1199,Z1199⟩,⟨Z1864,Z6759,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z7516,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2970 u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z692 u16 16),Z4150,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1391,(R Z5454 u32 32),Z1391,Z1391⟩,⟨(R u109 Z2115 109),Z6949,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨Z247,Z3355,Z247,Z247⟩,⟨Z969,Z4555,Z969,Z969⟩,⟨(R u93 Z1527 93),Z6002,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2251,(R Z7215 u24 24),Z2251,Z2251⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3566,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1117 u24 24),Z4905,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1798 103),(R (R Z6342 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2472,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z539,Z3771,Z539,Z539⟩,⟨(R Z1252 u120 120),Z5088,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1936,(R (R Z6786 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z7580,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z3018 63),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z747 u16 16),Z4226,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1415,(R Z5546 u48 48),Z1415,Z1415⟩,⟨Z2161,Z7017,Z2161,Z2161⟩⟩,⟨⟨Z285,Z3408,Z285,Z285⟩,⟨Z997,Z4734,Z997,Z997⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6102,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u124 Z2284 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3595,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1144,(R Z4932 u48 48),Z1144,Z1144⟩,⟨Z1828,(R Z6477 u24 24),Z1828,Z1828⟩,⟨(R u113 Z2509 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z559,Z3837,Z559,Z559⟩,⟨Z1315,(R (R Z5143 u32 32) u48 48),Z1315,Z1315⟩,⟨Z1966,Z6813,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z7674 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2734,Z7707,(R u1 Z5 1)⟩,⟨Z564,Z3848,Z564,Z564⟩,⟨Z1323,(R Z5173 u48 48),Z1323,Z1323⟩,⟨Z1971,Z6829,Z1971,Z1971⟩⟩,⟨⟨Z141,(R u124 Z3034 124),Z141,Z141⟩,⟨(R Z771 u80 80),(R Z4235 u48 48),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5593 u48 48),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨Z2170,(R Z7056 u24 24),Z2170,Z2170⟩⟩,⟨⟨Z290,Z3424,Z290,Z290⟩,⟨Z1005,Z4741,Z1005,Z1005⟩,⟨(R u93 Z1591 93),Z6130,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2297 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3633,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1160,Z4943,Z1160,Z1160⟩,⟨Z1833,Z6534,Z1833,Z1833⟩,⟨(R u113 Z2514 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2835 u120 120) u127 127),Z7803,(R u65 Z30 65)⟩,⟨(R Z590 u16 16),Z3998,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1349,(R Z5280 u48 48),Z1349,Z1349⟩,⟨(R u103 Z2021 103),Z6857,(R u103 Z2021 103),(R u103 Z2021 103)⟩⟩,⟨⟨Z167,(R (R u124 Z3101 124) u128 128),Z167,Z167⟩,⟨Z900,(R Z4404 u48 48),Z900,Z900⟩,⟨(R u124 Z1454 124),(R Z5667 u48 48),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2189,Z7086,Z2189,Z2189⟩⟩,⟨⟨Z317,Z3464,Z317,Z317⟩,⟨Z1029,Z4803,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6226,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2326 109),Z7373,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z488,Z3674,Z488,Z488⟩,⟨Z1183,(R Z4980 u32 32),Z1183,Z1183⟩,⟨Z1853,Z6694,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2921 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z616 u80 80),Z4082,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1375,(R (R Z5368 u32 32) u48 48),Z1375,Z1375⟩,⟨(R u103 Z2061 103),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩⟩,⟨⟨Z192,Z3323,Z192,Z192⟩,⟨Z932,(R Z4515 u32 32),Z932,Z932⟩,⟨(R u93 Z1487 93),(R Z5797 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2231,(R (R Z7194 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨(R u103 Z345 103),Z3528,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1070 93),(R Z4853 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,(R (R Z6310 u16 16) u80 80),Z1762,Z1762⟩,⟨Z2382,(R (R Z7408 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z510,Z3729,Z510,Z510⟩,⟨Z1232,Z5015,Z1232,Z1232⟩,⟨Z1869,Z6770,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z7527,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z2978 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z714,Z4165,Z714,Z714⟩,⟨Z1401,(R Z5476 u48 48),Z1401,Z1401⟩,⟨Z2133,(R Z6971 u24 24),Z2133,Z2133⟩⟩,⟨⟨Z264,Z3382,Z264,Z264⟩,⟨Z980,Z4599,Z980,Z980⟩,⟨(R u93 Z1532 93),Z6034,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2268 u48 48) u60 60),Z7257,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩⟩,⟨⟨Z386,Z3575,Z386,Z386⟩,⟨Z1125,Z4911,Z1125,Z1125⟩,⟨Z1815,Z6366,Z1815,Z1815⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7434 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z545,Z3794,Z545,Z545⟩,⟨(R u29 Z1261 29),Z5093,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1947,(R (R Z6791 u16 16) u80 80),Z1947,Z1947⟩,⟨Z2628,Z7607,Z2628,Z2628⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z2750 56),Z7736,(R u1 Z18 1)⟩,⟨Z569,Z3856,Z569,Z569⟩,⟨Z1329,(R Z5217 u48 48),Z1329,Z1329⟩,⟨(R u103 Z2004 103),Z6834,(R u103 Z2004 103),(R u103 Z2004 103)⟩⟩,⟨⟨Z150,(R u124 Z3080 124),Z150,Z150⟩,⟨Z776,Z4276,Z776,Z776⟩,⟨Z1442,Z5608,Z1442,Z1442⟩,⟨Z2176,(R (R Z7072 u16 16) u80 80),Z2176,Z2176⟩⟩,⟨⟨Z295,Z3433,Z295,Z295⟩,⟨Z1017,(R Z4746 u48 48),Z1017,Z1017⟩,⟨(R Z1653 u80 80),Z6158,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2306 45),Z7310,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,⟨(R Z1169 u24 24),(R Z4955 u32 32),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1837,Z6554,Z1837,Z1837⟩,⟨(R u113 Z2518 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u56 Z2845 56) 64),Z7823,Z35⟩,⟨Z595,Z4022,Z595,Z595⟩,⟨Z1354,Z5334,Z1354,Z1354⟩,⟨(R u103 Z2026 103),Z6874,(R u103 Z2026 103),(R u103 Z2026 103)⟩⟩,⟨⟨Z178,(R (R u126 (R Z3205 u125 125) 126) u128 128),Z178,Z178⟩,⟨Z907,Z4447,Z907,Z907⟩,⟨(R u124 Z1458 124),(R Z5708 u32 32),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2199,(R Z7116 u24 24),Z2199,Z2199⟩⟩,⟨⟨Z329,Z3489,Z329,Z329⟩,⟨Z1033,(R Z4821 u48 48),Z1033,Z1033⟩,⟨Z1729,Z6266,Z1729,Z1729⟩,⟨(R u45 Z2336 45),Z7386,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z496,Z3691,Z496,Z496⟩,⟨Z1192,Z4985,Z1192,Z1192⟩,⟨Z1857,(R (R Z6749 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2551 113),Z7495,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2934 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4095,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1382,(R Z5385 u48 48),Z1382,Z1382⟩,⟨Z2069,(R (R Z6940 u16 16) u80 80),Z2069,Z2069⟩⟩,⟨⟨(R u1 Z207 1),Z3327,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z941,(R Z4526 u32 32),Z941,Z941⟩,⟨(R u93 Z1493 93),Z5966,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2238,(R (R Z7198 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z354,Z3534,Z354,Z354⟩,⟨(R u93 Z1083 93),(R Z4863 u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1774,(R (R Z6321 u16 16) u80 80),Z1774,Z1774⟩,⟨(R u109 Z2409 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z518,Z3735,Z518,Z518⟩,⟨Z1239,Z5036,Z1239,Z1239⟩,⟨(R u109 Z1905 109),(R (R Z6779 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),Z7547,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z2987 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z720 u80 80),(R Z4171 u48 48),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1407,(R Z5516 u48 48),Z1407,Z1407⟩,⟨Z2151,(R Z6979 u24 24),Z2151,Z2151⟩⟩,⟨⟨Z275,Z3393,Z275,Z275⟩,⟨Z985,Z4650,Z985,Z985⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6058,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u124 Z2274 124),Z7273,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z395,Z3582,Z395,Z395⟩,⟨Z1134,Z4921,Z1134,Z1134⟩,⟨Z1821,Z6406,Z1821,Z1821⟩,⟨(R u49 Z2494 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z550,Z3801,Z550,Z550⟩,⟨(R u93 Z1292 93),(R Z5110 u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z6800,Z1951,Z1951⟩,⟨(R u124 Z2663 124),(R Z7634 u24 24),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z2778 126),Z7749,(R u65 Z22 65)⟩,⟨Z579,Z3875,Z579,Z579⟩,⟨Z1335,(R Z5247 u32 32),Z1335,Z1335⟩,⟨(R u103 Z2009 103),Z6842,(R u103 Z2009 103),(R u103 Z2009 103)⟩⟩,⟨⟨Z159,(R u124 Z3087 124),Z159,Z159⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4296 u48 48),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 Z1446 124),(R Z5620 u48 48),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2180,(R (R Z7076 u16 16) u80 80),Z2180,Z2180⟩⟩,⟨⟨Z299,Z3452,Z299,Z299⟩,⟨Z1021,Z4761,Z1021,Z1021⟩,⟨(R (R Z1657 u80 80) u128 128),Z6182,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2314 109),Z7344,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z472,Z3647,Z472,Z472⟩,⟨(R Z1173 u24 24),Z4966,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1845,Z6578,Z1845,Z1845⟩,⟨(R u49 Z2523 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z2852 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z605,Z4050,Z605,Z605⟩,⟨Z1358,Z5345,Z1358,Z1358⟩,⟨Z2030,Z6904,Z2030,Z2030⟩⟩,⟨⟨Z184,(R u126 (R Z3209 u125 125) 126),Z184,Z184⟩,⟨Z922,(R Z4471 u32 32),Z922,Z922⟩,⟨(R u29 Z1470 29),(R Z5719 u32 32),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2212,(R (R Z7173 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z334,Z3498,Z334,Z334⟩,⟨Z1039,Z4832,Z1039,Z1039⟩,⟨Z1737,Z6286,Z1737,Z1737⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7400 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z500,Z3712,Z500,Z500⟩,⟨Z1196,Z4996,Z1196,Z1196⟩,⟨Z1861,Z6755,Z1861,Z1861⟩,⟨(R u113 Z2555 113),(R Z7502 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2967 u60 60) u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4123,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1386,(R Z5438 u48 48),Z1386,Z1386⟩,⟨Z2083,(R (R Z6944 u16 16) u80 80),Z2083,Z2083⟩⟩,⟨⟨(R u65 Z232 65),Z3337,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z962,(R (R Z4534 u32 32) u48 48),Z962,Z962⟩,⟨(R u29 Z1505 29),Z5986,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2242,Z7204,Z2242,Z2242⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3542,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1102,(R Z4884 u48 48),Z1102,Z1102⟩,⟨(R Z1791 u39 39),(R (R Z6334 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 Z2421 109),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z531,Z3756,Z531,Z531⟩,⟨(R Z1249 u120 120),(R Z5068 u48 48),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1930,(R (R Z6783 u16 16) u80 80),Z1930,Z1930⟩,⟨(R u113 Z2603 113),(R Z7567 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2999,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z741,(R Z4211 u32 32),Z741,Z741⟩,⟨Z1411,(R Z5532 u32 32),Z1411,Z1411⟩,⟨Z2158,Z6987,Z2158,Z2158⟩⟩,⟨⟨Z282,Z3399,Z282,Z282⟩,⟨Z991,(R Z4675 u48 48),Z991,Z991⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6086,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u124 Z2280 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R Z403 u80 80),Z3591,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1140,Z4928,Z1140,Z1140⟩,⟨Z1825,Z6426,Z1825,Z1825⟩,⟨(R u113 Z2506 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z556,Z3829,Z556,Z556⟩,⟨Z1307,(R Z5133 u48 48),Z1307,Z1307⟩,⟨Z1961,Z6807,Z1961,Z1961⟩,⟨Z2681,(R Z7644 u24 24),Z2681,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R u56 Z2792 56) 63),Z7771,(R u65 Z26 65)⟩,⟨(R Z586 u16 16),Z3883,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1344,(R Z5262 u32 32),Z1344,Z1344⟩,⟨(R u103 Z2013 103),Z6850,(R u103 Z2013 103),(R u103 Z2013 103)⟩⟩,⟨⟨Z163,(R u124 Z3094 124),Z163,Z163⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4352 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1450,(R Z5657 u32 32),Z1450,Z1450⟩,⟨Z2185,Z7082,Z2185,Z2185⟩⟩,⟨⟨Z305,Z3458,Z305,Z305⟩,⟨Z1025,(R Z4779 u48 48),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6206,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2319 109),Z7357,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z482,Z3653,Z482,Z482⟩,⟨Z1179,Z4972,Z1179,Z1179⟩,⟨Z1849,Z6638,Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2893,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z612 u80 80),Z4071,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1365,Z5357,Z1365,Z1365⟩,⟨(R (R Z2052 u39 39) u48 48),Z6913,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩⟩,⟨⟨Z188,Z3318,Z188,Z188⟩,⟨Z927,(R Z4493 u48 48),Z927,Z927⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5738 u32 32) u48 48),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2220,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2220,Z2220⟩⟩,⟨⟨(R u103 Z341 103),Z3505,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1044 29),Z4843,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1756,Z1756⟩,⟨(R u109 Z2362 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z506,Z3719,Z506,Z506⟩,⟨Z1200,(R Z5005 u32 32),Z1200,Z1200⟩,⟨Z1865,Z6761,Z1865,Z1865⟩,⟨Z2575,Z7518,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2971 u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z693 u16 16),Z4151,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1394,(R Z5458 u32 32),Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z6953,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z255,Z3357,Z255,Z255⟩,⟨Z970,Z4556,Z970,Z970⟩,⟨(R u93 Z1528 93),Z6006,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2257,Z7223,Z2257,Z2257⟩⟩,⟨⟨Z380,Z3568,Z380,Z380⟩,⟨(R Z1118 u24 24),Z4906,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1799,Z6350,Z1799,Z1799⟩,⟨(R Z2482 u128 128),(R (R (R Z7427 u16 16) u24 24) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z541,Z3773,Z541,Z541⟩,⟨(R Z1253 u120 120),Z5089,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1937,(R (R Z6787 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z7582,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3023 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z748 u16 16),Z4227,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1416,(R Z5554 u48 48),Z1416,Z1416⟩,⟨Z2162,Z7019,Z2162,Z2162⟩⟩,⟨⟨Z286,Z3412,Z286,Z286⟩,⟨Z998,Z4736,Z998,Z998⟩,⟨(R u93 Z1580 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u124 Z2285 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z429,Z3596,Z429,Z429⟩,⟨Z1145,Z4938,Z1145,Z1145⟩,⟨Z1829,Z6494,Z1829,Z1829⟩,⟨(R u113 Z2510 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z560,Z3841,Z560,Z560⟩,⟨Z1316,Z5148,Z1316,Z1316⟩,⟨Z1967,Z6814,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z7689,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z2737 56),Z7733,(R u1 Z10 1)⟩,⟨Z565,Z3849,Z565,Z565⟩,⟨Z1325,(R Z5178 u48 48),Z1325,Z1325⟩,⟨Z1972,Z6830,Z1972,Z1972⟩⟩,⟨⟨Z146,(R u124 Z3035 124),Z146,Z146⟩,⟨(R Z772 u80 80),(R Z4236 u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5598 u32 32),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2171,(R (R Z7068 u16 16) u80 80),Z2171,Z2171⟩⟩,⟨⟨Z291,Z3427,Z291,Z291⟩,⟨Z1009,Z4742,Z1009,Z1009⟩,⟨(R u93 Z1593 93),Z6142,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2298 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3635,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1165,(R Z4947 u48 48),Z1165,Z1165⟩,⟨Z1834,Z6541,Z1834,Z1834⟩,⟨(R u113 Z2515 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z2841 56),Z7808,(R u65 Z31 65)⟩,⟨(R Z591 u16 16),(R Z4007 u32 32),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1350,Z5292,Z1350,Z1350⟩,⟨(R u103 Z2022 103),Z6858,(R u103 Z2022 103),(R u103 Z2022 103)⟩⟩,⟨⟨Z172,(R u124 Z3102 124),Z172,Z172⟩,⟨Z901,(R Z4427 u32 32),Z901,Z901⟩,⟨(R u124 Z1455 124),(R Z5675 u48 48),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2191,Z7089,Z2191,Z2191⟩⟩,⟨⟨(R Z323 u39 39),Z3465,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1030,Z4807,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6234 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7375,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z489,Z3675,Z489,Z489⟩,⟨Z1184,Z4981,Z1184,Z1184⟩,⟨Z1854,Z6714,Z1854,Z1854⟩,⟨Z2548,(R Z7489 u24 24),Z2548,Z2548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2927 113),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z617 u80 80),Z4083,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1376,Z5373,Z1376,Z1376⟩,⟨(R u103 Z2063 103),(R (R Z6935 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩⟩,⟨⟨Z193,Z3324,Z193,Z193⟩,⟨Z933,(R Z4516 u32 32),Z933,Z933⟩,⟨(R u93 Z1489 93),Z5954,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,(R (R Z7195 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨(R u103 Z346 103),Z3530,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1076 93),(R (R Z4854 u32 32) u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R (R Z6313 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7409 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z511,Z3730,Z511,Z511⟩,⟨Z1233,(R Z5016 u48 48),Z1233,Z1233⟩,⟨Z1870,Z6771,Z1870,Z1870⟩,⟨(R u49 Z2586 49),Z7529,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u126 (R u124 Z2983 124) 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z715,Z4167,Z715,Z715⟩,⟨Z1403,(R Z5489 u48 48),Z1403,Z1403⟩,⟨Z2136,(R Z6976 u24 24),Z2136,Z2136⟩⟩,⟨⟨Z267,Z3384,Z267,Z267⟩,⟨Z981,(R Z4603 u48 48),Z981,Z981⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6042 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2269,Z7259,Z2269,Z2269⟩⟩,⟨⟨Z389,Z3577,Z389,Z389⟩,⟨Z1131,Z4912,Z1131,Z1131⟩,⟨Z1818,Z6374,Z1818,Z1818⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7435 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z546,Z3797,Z546,Z546⟩,⟨(R u93 Z1281 93),Z5095,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z6793,Z1948,Z1948⟩,⟨(R u56 Z2647 56),Z7613,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z2768 126),Z7741,(R u65 Z19 65)⟩,⟨Z573,Z3861,Z573,Z573⟩,⟨Z1330,(R Z5230 u48 48),Z1330,Z1330⟩,⟨(R u103 Z2006 103),Z6839,(R u103 Z2006 103),(R u103 Z2006 103)⟩⟩,⟨⟨Z152,(R u124 Z3081 124),Z152,Z152⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4293 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1443 124),Z5610,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2177,(R (R Z7073 u16 16) u80 80),Z2177,Z2177⟩⟩,⟨⟨Z296,Z3434,Z296,Z296⟩,⟨Z1018,Z4753,Z1018,Z1018⟩,⟨(R Z1654 u128 128),Z6170,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2310 45),Z7314,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z466,Z3642,Z466,Z466⟩,⟨(R Z1170 u24 24),Z4957,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1838,Z6558,Z1838,Z1838⟩,⟨(R u113 Z2519 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z2846 56),Z7824,(R u1 Z36 1)⟩,⟨Z599,(R Z4030 u48 48),Z599,Z599⟩,⟨Z1355,(R Z5335 u48 48),Z1355,Z1355⟩,⟨(R u103 Z2027 103),Z6875,(R u103 Z2027 103),(R u103 Z2027 103)⟩⟩,⟨⟨Z180,(R (R u126 (R Z3206 u125 125) 126) u128 128),Z180,Z180⟩,⟨Z908,(R Z4450 u48 48),Z908,Z908⟩,⟨(R u124 Z1459 124),(R Z5710 u32 32),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2209,Z7147,Z2209,Z2209⟩⟩,⟨⟨(R u103 Z330 103),Z3493,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1034,Z4828,Z1034,Z1034⟩,⟨Z1734,Z6270,Z1734,Z1734⟩,⟨(R u45 Z2338 45),Z7392,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z497,Z3707,Z497,Z497⟩,⟨Z1193,(R Z4986 u48 48),Z1193,Z1193⟩,⟨Z1858,Z6750,Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z7496,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2939 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4099,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1383,(R Z5398 u48 48),Z1383,Z1383⟩,⟨Z2071,(R (R Z6941 u16 16) u80 80),Z2071,Z2071⟩⟩,⟨⟨(R u65 Z221 65),Z3328,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z957,(R Z4527 u32 32),Z957,Z957⟩,⟨(R u93 Z1494 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2239,(R (R Z7199 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z357,Z3536,Z357,Z357⟩,⟨Z1091,Z4869,Z1091,Z1091⟩,⟨(R Z1787 u39 39),(R (R Z6322 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z519,Z3737,Z519,Z519⟩,⟨Z1241,(R Z5037 u48 48),Z1241,Z1241⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2590 49),Z7552,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 Z2989 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z721 u80 80),(R Z4172 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1408,Z5522,Z1408,Z1408⟩,⟨Z2152,Z6984,Z2152,Z2152⟩⟩,⟨⟨Z276,Z3394,Z276,Z276⟩,⟨Z986,Z4651,Z986,Z986⟩,⟨Z1553,Z6062,Z1553,Z1553⟩,⟨Z2275,Z7278,Z2275,Z2275⟩⟩,⟨⟨Z398,Z3585,Z398,Z398⟩,⟨Z1135,Z4924,Z1135,Z1135⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,⟨(R u49 Z2496 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z551,Z3823,Z551,Z551⟩,⟨(R u93 Z1293 93),Z5117,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,Z6801,Z1954,Z1954⟩,⟨(R u124 Z2669 124),(R Z7635 u24 24),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z2780 126),Z7754,(R u65 Z23 65)⟩,⟨Z580,Z3880,Z580,Z580⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨(R u103 Z2010 103),Z6843,(R u103 Z2010 103),(R u103 Z2010 103)⟩⟩,⟨⟨Z160,(R u124 Z3088 124),Z160,Z160⟩,⟨(R u113 (R u65 Z866 65) 113),Z4345,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1447,(R Z5633 u48 48),Z1447,Z1447⟩,⟨Z2182,(R (R Z7077 u16 16) u80 80),Z2182,Z2182⟩⟩,⟨⟨Z300,Z3454,Z300,Z300⟩,⟨Z1022,Z4762,Z1022,Z1022⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6186 u24 24),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2315 109),Z7345,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z475,Z3649,Z475,Z475⟩,⟨Z1175,(R Z4968 u32 32),Z1175,Z1175⟩,⟨Z1846,Z6586,Z1846,Z1846⟩,⟨(R u49 Z2524 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u56 Z2854 56) 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z606,Z4051,Z606,Z606⟩,⟨Z1359,(R Z5347 u48 48),Z1359,Z1359⟩,⟨(R u56 Z2042 56),(R Z6905 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩⟩,⟨⟨Z185,(R u64 (R u63 Z3216 63) 64),Z185,Z185⟩,⟨Z923,Z4475,Z923,Z923⟩,⟨(R u29 Z1473 29),(R (R Z5720 u32 32) u48 48),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,Z7180,Z2215,Z2215⟩⟩,⟨⟨(R u103 Z335 103),Z3500,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1040,(R Z4833 u48 48),Z1040,Z1040⟩,⟨Z1749,(R (R Z6294 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u109 Z2359 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z501,Z3715,Z501,Z501⟩,⟨Z1197,(R Z4997 u48 48),Z1197,Z1197⟩,⟨Z1862,Z6756,Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z7506 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z2968 u60 60) u62 62),Z87,Z87⟩,⟨(R u109 (R u93 Z664 93) 109),Z4138,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1388,Z5444,Z1388,Z1388⟩,⟨(R u45 Z2084 45),(R Z6947 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3351,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z967,(R (R Z4535 u32 32) u48 48),Z967,Z967⟩,⟨(R u29 Z1506 29),Z5990,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2244,Z7212,Z2244,Z2244⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3563,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1114,(R Z4889 u48 48),Z1114,Z1114⟩,⟨(R u103 Z1796 103),(R (R Z6338 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z533,Z3763,Z533,Z533⟩,⟨(R Z1250 u120 120),Z5073,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1931,(R (R Z6784 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u113 Z2604 113),(R Z7572 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z3011 63),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z745 u16 16),Z4215,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1412,(R Z5536 u32 32),Z1412,Z1412⟩,⟨Z2159,Z6988,Z2159,Z2159⟩⟩,⟨⟨Z283,Z3401,Z283,Z283⟩,⟨Z992,(R Z4676 u48 48),Z992,Z992⟩,⟨(R u29 Z1567 29),Z6090,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2281,(R (R Z7296 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨(R Z404 u80 80),Z3593,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1142,Z4930,Z1142,Z1142⟩,⟨Z1826,(R Z6458 u24 24),Z1826,Z1826⟩,⟨(R u113 Z2507 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z557,Z3830,Z557,Z557⟩,⟨Z1309,(R Z5138 u32 32),Z1309,Z1309⟩,⟨Z1962,Z6808,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7646 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 (R u56 Z2796 56) 63),Z7777,(R u65 Z27 65)⟩,⟨(R Z587 u16 16),Z3884,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1345,(R (R Z5263 u32 32) u48 48),Z1345,Z1345⟩,⟨(R u103 Z2015 103),Z6851,(R u103 Z2015 103),(R u103 Z2015 103)⟩⟩,⟨⟨Z164,(R u124 Z3098 124),Z164,Z164⟩,⟨Z883,(R Z4401 u48 48),Z883,Z883⟩,⟨Z1451,(R (R Z5658 u32 32) u48 48),Z1451,Z1451⟩,⟨Z2186,(R Z7083 u24 24),Z2186,Z2186⟩⟩,⟨⟨Z306,Z3460,Z306,Z306⟩,⟨Z1026,Z4789,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6210,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2321 109),Z7358,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z483,Z3656,Z483,Z483⟩,⟨Z1180,Z4973,Z1180,Z1180⟩,⟨Z1850,Z6642,Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2895 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z613 u80 80),Z4075,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1368,(R Z5358 u48 48),Z1368,Z1368⟩,⟨(R u103 Z2057 103),Z6918,(R u103 Z2057 103),(R u103 Z2057 103)⟩⟩,⟨⟨Z189,Z3319,Z189,Z189⟩,⟨Z928,(R Z4494 u48 48),Z928,Z928⟩,⟨(R u93 Z1484 93),Z5754,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2223,(R (R Z7191 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨(R u103 Z342 103),Z3506,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1050 29),(R Z4844 u48 48),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1759,(R (R Z6305 u16 16) u80 80),Z1759,Z1759⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7405 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z507,Z3721,Z507,Z507⟩,⟨Z1228,(R Z5006 u32 32),Z1228,Z1228⟩,⟨Z1866,(R (R Z6764 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z7522,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2972 u60 60) u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z694 u16 16),Z4152,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1395,(R (R Z5459 u32 32) u48 48),Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z6954,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z261,Z3359,Z261,Z261⟩,⟨Z971,Z4562,Z971,Z971⟩,⟨(R u93 Z1529 93),Z6014,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z7227 u24 24),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩⟩,⟨⟨Z382,Z3569,Z382,Z382⟩,⟨(R Z1119 u24 24),Z4907,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1808 103),(R Z6353 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2483 u80 80),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z542,Z3774,Z542,Z542⟩,⟨Z1254,Z5090,Z1254,Z1254⟩,⟨Z1943,(R (R Z6788 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z7583,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u124 Z3028 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z750,Z4229,Z750,Z750⟩,⟨Z1421,(R Z5567 u48 48),Z1421,Z1421⟩,⟨Z2164,(R (R Z7038 u16 16) u80 80),Z2164,Z2164⟩⟩,⟨⟨Z287,Z3413,Z287,Z287⟩,⟨Z999,Z4738,Z999,Z999⟩,⟨(R u93 Z1581 93),Z6114,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u124 Z2287 124),(R (R Z7300 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1146,Z4939,Z1146,Z1146⟩,⟨Z1830,Z6506,Z1830,Z1830⟩,⟨(R u113 Z2511 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z561,Z3842,Z561,Z561⟩,⟨Z1318,Z5150,Z1318,Z1318⟩,⟨Z1968,(R Z6818 u24 24),Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z7691,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2744,Z7734,(R u1 Z11 1)⟩,⟨Z567,Z3854,Z567,Z567⟩,⟨Z1327,Z5202,Z1327,Z1327⟩,⟨Z1974,Z6831,Z1974,Z1974⟩⟩,⟨⟨Z147,Z3045,Z147,Z147⟩,⟨(R Z773 u80 80),Z4274,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1440,(R Z5602 u32 32),Z1440,Z1440⟩,⟨Z2173,(R (R Z7069 u16 16) u80 80),Z2173,Z2173⟩⟩,⟨⟨Z293,Z3430,Z293,Z293⟩,⟨(R Z1015 u24 24),Z4744,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1637,Z6146,Z1637,Z1637⟩,⟨(R u45 Z2299 45),Z7307,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z452 65),Z3637,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1166,Z4952,Z1166,Z1166⟩,⟨Z1835,Z6542,Z1835,Z1835⟩,⟨(R u113 Z2516 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u56 Z2842 56) 64),Z7809,(R u65 Z32 65)⟩,⟨Z593,Z4010,Z593,Z593⟩,⟨Z1352,(R Z5293 u48 48),Z1352,Z1352⟩,⟨(R u103 Z2024 103),Z6864,(R u103 Z2024 103),(R u103 Z2024 103)⟩⟩,⟨⟨Z175,(R (R u124 Z3103 124) u128 128),Z175,Z175⟩,⟨Z904,Z4430,Z904,Z904⟩,⟨Z1456,(R Z5688 u48 48),Z1456,Z1456⟩,⟨Z2197,Z7091,Z2197,Z2197⟩⟩,⟨⟨(R Z326 u39 39),Z3467,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1031,(R Z4808 u48 48),Z1031,Z1031⟩,⟨Z1712,Z6238,Z1712,Z1712⟩,⟨Z2329,Z7383,Z2329,Z2329⟩⟩,⟨⟨Z491,Z3677,Z491,Z491⟩,⟨Z1186,Z4982,Z1186,Z1186⟩,⟨Z1855,(R (R Z6716 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u113 Z2549 113),Z7490,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2928 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z618,Z4087,Z618,Z618⟩,⟨Z1380,Z5376,Z1380,Z1380⟩,⟨(R u103 Z2065 103),(R (R Z6936 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩⟩,⟨⟨Z194,Z3325,Z194,Z194⟩,⟨Z934,(R Z4519 u32 32),Z934,Z934⟩,⟨(R u93 Z1490 93),Z5958,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2236,(R (R Z7196 u16 16) u80 80),Z2236,Z2236⟩⟩,⟨⟨Z347,Z3531,Z347,Z347⟩,⟨(R u93 Z1077 93),Z4859,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,(R (R Z6314 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u45 Z2395 45),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z512,Z3732,Z512,Z512⟩,⟨Z1235,Z5022,Z1235,Z1235⟩,⟨Z1871,Z6773,Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z7532,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 (R u124 Z2984 124) 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z718 u80 80),(R Z4169 u48 48),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1404,(R Z5494 u48 48),Z1404,Z1404⟩,⟨Z2144,(R Z6977 u24 24),Z2144,Z2144⟩⟩,⟨⟨Z269,Z3385,Z269,Z269⟩,⟨Z983,(R Z4604 u48 48),Z983,Z983⟩,⟨(R u93 Z1534 93),Z6046,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 Z2271 124),Z7266,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z391,Z3578,Z391,Z391⟩,⟨Z1132,Z4914,Z1132,Z1132⟩,⟨Z1819,Z6378,Z1819,Z1819⟩,⟨(R u49 Z2490 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z547,Z3799,Z547,Z547⟩,⟨(R u93 Z1286 93),Z5096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1949,(R Z6794 u24 24),Z1949,Z1949⟩,⟨(R Z2652 u60 60),Z7618,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z2769 126),Z7742,(R u65 Z20 65)⟩,⟨Z574,Z3866,Z574,Z574⟩,⟨Z1332,Z5237,Z1332,Z1332⟩,⟨(R u103 Z2007 103),Z6840,(R u103 Z2007 103),(R u103 Z2007 103)⟩⟩,⟨⟨Z156,(R u124 Z3082 124),Z156,Z156⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4294 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1444,Z5611,Z1444,Z1444⟩,⟨Z2178,(R (R Z7074 u16 16) u80 80),Z2178,Z2178⟩⟩,⟨⟨Z297,Z3439,Z297,Z297⟩,⟨Z1019,Z4755,Z1019,Z1019⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6174 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7316,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z469,Z3644,Z469,Z469⟩,⟨(R Z1171 u24 24),Z4959,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1839,Z6562,Z1839,Z1839⟩,⟨(R u113 Z2521 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u56 Z2848 56) 64),Z7833,(R u1 Z37 1)⟩,⟨Z600,(R Z4031 u48 48),Z600,Z600⟩,⟨Z1356,(R Z5341 u32 32),Z1356,Z1356⟩,⟨(R u103 Z2028 103),(R (R Z6902 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩⟩,⟨⟨Z181,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z181,Z181⟩,⟨Z920,(R Z4451 u48 48),Z920,Z920⟩,⟨Z1460,(R Z5711 u32 32),Z1460,Z1460⟩,⟨Z2210,Z7153,Z2210,Z2210⟩⟩,⟨⟨Z331,Z3495,Z331,Z331⟩,⟨Z1036,Z4829,Z1036,Z1036⟩,⟨Z1735,Z6278,Z1735,Z1735⟩,⟨(R u109 Z2356 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z498,Z3708,Z498,Z498⟩,⟨Z1194,(R Z4991 u32 32),Z1194,Z1194⟩,⟨Z1859,Z6753,Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z7497,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2942 u125 125),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4103 u48 48),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1384,(R Z5403 u48 48),Z1384,Z1384⟩,⟨Z2074,(R (R Z6942 u16 16) u80 80),Z2074,Z2074⟩⟩,⟨⟨(R u65 Z226 65),Z3333,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z959,(R Z4531 u32 32),Z959,Z959⟩,⟨(R u93 Z1496 93),Z5974,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2240,(R (R Z7200 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z360,Z3538,Z360,Z360⟩,⟨Z1095,(R Z4871 u48 48),Z1095,Z1095⟩,⟨(R Z1788 u39 39),(R (R Z6326 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 Z2412 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z522,Z3738,Z522,Z522⟩,⟨Z1244,(R Z5042 u48 48),Z1244,Z1244⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2591 49),Z7553,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 Z2990 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z722,Z4203,Z722,Z722⟩,⟨Z1409,Z5526,Z1409,Z1409⟩,⟨Z2156,Z6985,Z2156,Z2156⟩⟩,⟨⟨Z277,Z3395,Z277,Z277⟩,⟨Z988,(R Z4655 u48 48),Z988,Z988⟩,⟨(R u29 Z1564 29),Z6074,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2276 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z400 u80 80),Z3587,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1136,(R Z4926 u32 32),Z1136,Z1136⟩,⟨Z1823,Z6414,Z1823,Z1823⟩,⟨(R u49 Z2497 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z554,Z3826,Z554,Z554⟩,⟨(R u93 Z1299 93),(R Z5122 u48 48),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,Z6802,Z1956,Z1956⟩,⟨(R u124 Z2674 124),(R Z7637 u24 24),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2783 u120 120),Z7769,(R u65 Z24 65)⟩,⟨Z581,Z3881,Z581,Z581⟩,⟨Z1342,(R Z5253 u48 48),Z1342,Z1342⟩,⟨(R u103 Z2011 103),Z6848,(R u103 Z2011 103),(R u103 Z2011 103)⟩⟩,⟨⟨Z161,(R u124 Z3092 124),Z161,Z161⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4350 u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1448 124),(R Z5638 u48 48),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2183,(R (R Z7078 u16 16) u80 80),Z2183,Z2183⟩⟩,⟨⟨Z302,Z3455,Z302,Z302⟩,⟨Z1023,(R Z4763 u48 48),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6190,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2317 109),Z7354,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z478,Z3651,Z478,Z478⟩,⟨Z1177,Z4969,Z1177,Z1177⟩,⟨Z1847,Z6606,Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R u56 Z2857 56) 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z607,Z4055,Z607,Z607⟩,⟨Z1360,(R Z5352 u32 32),Z1360,Z1360⟩,⟨(R u56 Z2046 56),Z6906,(R u56 Z2046 56),(R u56 Z2046 56)⟩⟩,⟨⟨Z186,(R u63 (R Z3237 u61 61) 63),Z186,Z186⟩,⟨Z924,Z4490,Z924,Z924⟩,⟨(R u29 Z1474 29),(R Z5732 u32 32),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2217,(R (R Z7188 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨(R u103 Z336 103),Z3501,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1041,Z4839,Z1041,Z1041⟩,⟨Z1750,(R (R Z6298 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u109 Z2360 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z503,Z3716,Z503,Z503⟩,⟨Z1198,(R Z5002 u32 32),Z1198,Z1198⟩,⟨Z1863,Z6758,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z7508 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z2969 u60 60) u62 62),Z88,Z88⟩,⟨Z671,(R Z4147 u32 32),Z671,Z671⟩,⟨Z1389,(R Z5449 u48 48),Z1389,Z1389⟩,⟨(R u109 Z2110 109),Z6948,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z244,Z3352,Z244,Z244⟩,⟨Z968,(R (R Z4536 u32 32) u48 48),Z968,Z968⟩,⟨(R u29 Z1508 29),Z5994,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2246,Z7213,Z2246,Z2246⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3564,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1116 u24 24),Z4904,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1797 103),(R (R Z6341 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2466,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z536,Z3765,Z536,Z536⟩,⟨(R Z1251 u120 120),(R Z5083 u48 48),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1934,(R (R Z6785 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u113 Z2605 113),(R Z7574 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z3016 63),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z746 u16 16),Z4219,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1413,(R (R Z5537 u32 32) u48 48),Z1413,Z1413⟩,⟨Z2160,Z6990,Z2160,Z2160⟩⟩,⟨⟨Z284,Z3405,Z284,Z284⟩,⟨Z993,Z4733,Z993,Z993⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6094,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2283,(R (R Z7297 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z406,Z3594,Z406,Z406⟩,⟨Z1143,Z4931,Z1143,Z1143⟩,⟨Z1827,(R Z6466 u24 24),Z1827,Z1827⟩,⟨(R u113 Z2508 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z558,Z3833,Z558,Z558⟩,⟨Z1310,(R Z5142 u32 32),Z1310,Z1310⟩,⟨Z1963,Z6812,Z1963,Z1963⟩,⟨(R Z2705 u61 61),(R Z7650 u24 24),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u103 Z2829 103),Z7782,(R u65 Z28 65)⟩,⟨(R Z588 u16 16),Z3885,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1347,Z5270,Z1347,Z1347⟩,⟨(R u103 Z2016 103),Z6853,(R u103 Z2016 103),(R u103 Z2016 103)⟩⟩,⟨⟨Z165,(R (R u124 Z3099 124) u128 128),Z165,Z165⟩,⟨Z894,(R Z4402 u48 48),Z894,Z894⟩,⟨(R u124 Z1452 124),Z5663,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2187,Z7084,Z2187,Z2187⟩⟩,⟨⟨Z308,Z3462,Z308,Z308⟩,⟨Z1027,Z4793,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6218,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2322 109),Z7371,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z485,Z3671,Z485,Z485⟩,⟨Z1181,(R Z4974 u48 48),Z1181,Z1181⟩,⟨Z1851,Z6658,Z1851,Z1851⟩,⟨(R u49 Z2530 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u49 Z2902 49),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z614 u80 80),(R Z4077 u32 32),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1369,(R Z5363 u32 32),Z1369,Z1369⟩,⟨(R u103 Z2058 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩⟩,⟨⟨Z190,Z3320,Z190,Z190⟩,⟨Z930,(R Z4495 u48 48),Z930,Z930⟩,⟨(R u93 Z1485 93),Z5768,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2224,(R (R Z7192 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z343,Z3510,Z343,Z343⟩,⟨(R u29 Z1051 29),(R Z4849 u32 32),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1760,(R (R Z6306 u16 16) u80 80),Z1760,Z1760⟩,⟨(R u109 Z2364 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z508,Z3722,Z508,Z508⟩,⟨Z1229,(R (R Z5007 u32 32) u48 48),Z1229,Z1229⟩,⟨Z1867,(R Z6767 u24 24),Z1867,Z1867⟩,⟨(R u49 Z2577 49),Z7524,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 (R u124 Z2973 124) 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z695 u16 16),Z4155,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1396,Z5464,Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z6955,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z262,Z3373,Z262,Z262⟩,⟨Z972,Z4563,Z972,Z972⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6018,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2266 u60 60),(R Z7234 u24 24),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z383,Z3572,Z383,Z383⟩,⟨(R Z1121 u24 24),Z4908,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1809 103),Z6358,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (R Z7431 u16 16) u24 24) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z543,Z3778,Z543,Z543⟩,⟨(R u29 Z1255 29),(R Z5091 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,(R (R Z6789 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u113 Z2616 113),Z7584,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 Z3029 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z767,Z4231,Z767,Z767⟩,⟨Z1427,(R Z5572 u48 48),Z1427,Z1427⟩,⟨Z2165,(R (R Z7053 u16 16) u80 80),Z2165,Z2165⟩⟩,⟨⟨Z288,Z3417,Z288,Z288⟩,⟨Z1003,Z4739,Z1003,Z1003⟩,⟨(R u93 Z1582 93),(R Z6122 u24 24),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u124 Z2288 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3620,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1147,(R Z4941 u32 32),Z1147,Z1147⟩,⟨Z1831,Z6510,Z1831,Z1831⟩,⟨(R u113 Z2512 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z562,Z3843,Z562,Z562⟩,⟨Z1321,(R Z5152 u48 48),Z1321,Z1321⟩,⟨Z1969,(R Z6823 u24 24),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z7692,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31930 ok31930)
