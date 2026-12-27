import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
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
private def s25960 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 8707655931444491223180) (lf 963856090218020892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 936833944174329870) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 1044949469739221014) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 86869472206878) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 138004682096696) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513849524) (lf 1107993268392067128) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 954863184614424630) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 127550328324104) (lf 8389369933) (lf 8389369933)) (lf 3293443)) (node (node (lf 6912663591) (lf 7896071233846752313360) (lf 6912663591) (lf 6912663591)) (node (lf 1630403) (lf 1135024762164019286) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845)) (lf 3178821))) (node (node (node (lf 1335443) (lf 878307490117713936) (lf 1335443) (lf 1335443)) (node (lf 105015240155303) (lf 810734802398773278) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415695) (lf 792723704772952100) (lf 14027415695) (lf 14027415695)) (node (lf 62129856946257) (lf 9076590807967389319204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 25840603766799) (lf 1080971124496269356) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 8264961095818015064110) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 1130517868967493702) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805122822326) (lf 9076861041537218084932) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1302559) (lf 1135019269370642508) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 918839885153534016) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 96760781733896) (lf 778327) (lf 778327)) (lf 3457297)) (node (node (lf 7046832167) (lf 8265105194513416765456) (lf 7046832167) (lf 7046832167)) (node (lf 8412670170696942895236) (lf 96767425511432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 7674728317161321299980) (lf 16577781959) (lf 16577781959)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 774708756574732316) (lf 13221798021) (lf 13221798021)) (node (lf 26941189365777) (lf 9298113863140357341214) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978770662473870) (lf 1130517866820010022) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192074449) (lf 8707655927592038826022) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361898509) (lf 819754099167117364) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 1008901982096457774) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101239497) (lf 1130534363923857512) (lf 15101239497) (lf 15101239497)) (lf 14020088509751603462204)) (node (node (lf 1843357) (lf 131954482544752) (lf 1843357) (lf 1843357)) (node (lf 16980091061) (lf 8265060189303468556360) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 936856480001851400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 138005084798984) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 747675607227482126) (lf 7449960491) (lf 7449960491)) (lf 3408225))) (node (node (node (lf 9740205138888510980100) (lf 89620667629596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446929) (lf 810742498980167724) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206733) (lf 1130531061630828592) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 1071953475719856176) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559503) (lf 954868685058244672) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737953558581) (lf 8265060178308352278580) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 1062926485121237000) (lf 1827019) (lf 1827019)) (lf 925761)) (node (node (lf 3557138469) (lf 8264916043329066860560) (lf 3557138469) (lf 3557138469)) (node (lf 12953575583) (lf 8855446073854818779212) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 6124958620587021942796) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 90671650296583557193433100) (lf 7896071240443822080028) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747652) (lf 1130511268005314572) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 91263223513108) (lf 139104127639725) (lf 139104127639725)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1080949680529866780) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 1130533258372415502) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995246) (lf 7674593222366639472676) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112711552835717) (lf 878297596391964716) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 8265096202707324796972) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 891820488761327684) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 1098992666072973368) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302683) (lf 1008916280780783688) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 9298167919530025418806) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 891802890870751240) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 127005875298439) (lf 9298023783451228373008) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 1135039055815180400) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 8707610877302113878028) (lf 7986864231) (lf 7986864231)) (lf 3293509))) (node (node (node (lf 872488965) (lf 918841536031588368) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 819742001653530654) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 891802896575283236) (lf 16040730767) (lf 16040730767)) (node (lf 7584211025) (lf 7674728330355460833316) (lf 7584211025) (lf 7584211025))) (node (node (lf 9961448974183116652550) (lf 1135001675037114412) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593222676) (lf 864786794020339758) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12617996332616565440534) (lf 1130533262130511942) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147497) (lf 9076734941847163109446) (lf 8121147497) (lf 8121147497))) (node (node (lf 12819095695) (lf 1080987066810892384) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 954868682172563520) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 1044931877552914440) (lf 1827031) (lf 1827031)) (lf 3277079)) (node (node (lf 3825606693) (lf 9298167898639304491024) (lf 3825606693) (lf 3825606693)) (node (lf 12027736542807803314182) (lf 107762541953032) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121098345) (lf 8781587004781436207116) (lf 8121098345) (lf 8121098345)) (lf 3424597))) (node (node (node (lf 1543577607) (lf 864780749122306076) (lf 1543577607) (lf 1543577607)) (node (lf 7583703087) (lf 8855446048566051340318) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 1130533259983028262) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 936839987327336486) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175837705) (lf 1008905279020490804) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 1135002771931463726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159665344712) (lf 1071986464089030764) (lf 123159665344712) (lf 123159665344712)) (lf 1139548160517701820)) (node (node (lf 1843393) (lf 138546787582019) (lf 1843393) (lf 1843393)) (node (lf 4362592311) (lf 963880279473832008) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 936857579513495560) (lf 1876163) (lf 1876163)) (lf 3457321)) (node (node (lf 11745468587) (lf 8264925057125391384604) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1130481581190922252) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 7231916388498450808846) (lf 1941613) (lf 1941613)) (lf 3195235))) (node (node (node (lf 13624270987) (lf 1135014318951071772) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607919) (lf 7527136367765052981292) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948553) (lf 1130534360165761072) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 7674728336952530599984) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248256140) (lf 963875879145463872) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 66524816023607) (lf 8855446060660679245876) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056403) (lf 747675606019325960) (lf 2056403) (lf 2056403)) (lf 8389533793)) (node (node (lf 55528894341157) (lf 7379481334988652527632) (lf 55528894341157) (lf 55528894341157)) (node (lf 864796144030826654) (lf 9298239989218691383372) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693637) (lf 9002650696090946486284) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 90673421238057828838834188) (lf 8265042150715703230492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12175328511995280900106) (lf 1130517865075179532) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104396091597) (lf 1044949469739221012) (lf 139104396091597) (lf 139104396091597)) (lf 3211639)))) (node (node (node (node (lf 1597573) (lf 878287698908119056) (lf 1597573) (lf 1597573)) (node (lf 61026049810447) (lf 7527046288075924013086) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 16844783636) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 792723698129174564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046280383705464964) (lf 900827139401121836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 1008900882584829996) (lf 1482805) (lf 1482805)) (node (lf 12544200348022960848916) (lf 1044942876092203076) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986798647) (lf 8560181070686570725444) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537050976269) (lf 1135017070347386952) (lf 33537050976269) (lf 33537050976269)) (node (lf 2056383) (lf 7896107289032050409536) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1098968476816801800) (lf 14832803997) (lf 14832803997)) (lf 3195149)) (node (node (lf 1035927981061849222) (lf 900799098364952592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 137998238859272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 9002803818478277361676) (lf 6912794663) (lf 6912794663)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 1080953530431176720) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 864777997927317534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 1130500274633703462) (lf 14966907023) (lf 14966907023)) (node (lf 7584194641) (lf 8707800041680603316260) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745222795) (lf 1008901980485435427) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574692) (lf 9298059828740921819182) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16577650887) (lf 1044949473161969744) (lf 16577650887) (lf 16577650887)) (node (lf 8121131065) (lf 8707908152260916215888) (lf 8121131065) (lf 8121131065))) (node (node (lf 15100797085) (lf 123153356161091) (lf 15100797085) (lf 15100797085)) (node (lf 8389107757) (lf 963875881427320896) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 108856349229064) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925)) (node (node (lf 7046897701) (lf 6346391615862070296604) (lf 7046897701) (lf 7046897701)) (node (lf 15503794375) (lf 114359611817992) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461640) (lf 9076861010750892507148) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424599))) (node (node (node (lf 4764917767) (lf 918823944650850332) (lf 4764917767) (lf 4764917767)) (node (lf 4362477613) (lf 9298239963929923944478) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 138000520904752) (lf 53331750363153) (lf 53331750363153)) (node (lf 1085498367919587504) (lf 1107976775717552166) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10035244958226898321416) (lf 864791194952532022) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135801968418983) (lf 7822284277342989189172) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 1130538762238869612) (lf 680011) (lf 680011)) (lf 1024121)) (node (node (lf 319523) (lf 702640714760290320) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 1080973869785677896) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1044949469739221000) (lf 1892547) (lf 1892547)) (lf 3440941)) (node (node (lf 8633859947400709554314) (lf 7527091322972686172188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 1130494775330652172) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429613) (lf 936826793187803150) (lf 68726792429613) (lf 68726792429613)) (lf 3211625))) (node (node (node (lf 24740957888523) (lf 810737553727979550) (lf 24740957888523) (lf 24740957888523)) (node (lf 132503030833297) (lf 8855301941074556616748) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 108862053597240) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 8707800048277673082928) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190509587) (lf 1008911876090257472) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120639541) (lf 1135006070466347060) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956932425629850) (lf 1044913185854963720) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8121098305)) (node (node (lf 1026919682631049378) (lf 7822230214356251344912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575601) (lf 1008922872817385556) (lf 12953575601) (lf 12953575601)) (node (lf 16443580645) (lf 936825693675880460) (lf 16443580645) (lf 16443580645)) (lf 3473723)) (node (node (lf 95119232770189) (lf 8265060165114212745244) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1130533258238197772) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 91263223513110) (lf 139104127590573) (lf 139104127590573)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 783715955024183312) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 783713204634501150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 138004279394326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080995317913796782) (lf 8560081973902582349860) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 1008900885470511148) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 1135001672419835948) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 1071964473856475204) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928259798) (lf 8707800059272789360708) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10478164998020038606860) (lf 1008918479804039244) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1400987) (lf 9298059838636526469184) (lf 1400987) (lf 1400987)) (node (lf 9298167940976408625308) (lf 1044926379994693640) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3244303)) (node (node (lf 2617548809) (lf 9298077826646756917264) (lf 2617548809) (lf 2617548809)) (node (lf 112713432342661) (lf 16844505096) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1044912086343680012) (lf 15638257831) (lf 15638257831)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 79172890812432) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 8265060166213724373022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 882796796832153638) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7583965233) (lf 9076861023945032040484) (lf 7583965233) (lf 7583965233))) (node (node (lf 6420178585566483398790) (lf 1080971124630487086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 8265105211006091182126) (lf 1499191) (lf 1499191)) (node (lf 14430150857) (lf 1107999867945271376) (lf 14430150857) (lf 14430150857)) (node (lf 2056435) (lf 9076861048134287851600) (lf 2056435) (lf 2056435))) (node (node (lf 12953313425) (lf 1135030259721961539) (lf 12953313425) (lf 12953313425)) (node (lf 12953559197) (lf 9298167925027583557696) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 130849266139144) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 7046832137) (lf 711654511084814364) (lf 7046832137) (lf 7046832137)) (node (lf 8486466154191170060422) (lf 129752774836232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582792) (lf 738668407972724750) (lf 131957033582792) (lf 131957033582792)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 1008892084880957468) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 8264925065921484406828) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226405969936) (lf 1130512369932877872) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085497268139327664) (lf 882802288551723056) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9731956877) (lf 900825489529700416) (lf 9731956877) (lf 9731956877)) (node (lf 135252682399922) (lf 9298023803242437673012) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810635) (lf 792710503452475400) (lf 1810635) (lf 1810635)) (lf 991345)) (node (node (lf 1368227) (lf 6420241635954756255760) (lf 1368227) (lf 1368227)) (node (lf 516143) (lf 954875279242330188) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1099005860212703240) (lf 1925283) (lf 1925283)) (lf 3408175)) (node (node (lf 59926672416805) (lf 9297978754052024352796) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 76969572261900) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091627) (lf 9076734911060837531662) (lf 139104396091627) (lf 139104396091627)) (lf 3309933))) (node (node (node (lf 42333143965709) (lf 900827138461597726) (lf 42333143965709) (lf 42333143965709)) (node (lf 8855301943827497320592) (lf 8855337969871575646252) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 138004279394360) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104664461493) (lf 9076861030542101807152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47830836371475) (lf 105561169854499) (lf 47830836371475) (lf 47830836371475)) (node (lf 516147) (lf 7896125297933001785398) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 127550328307720) (lf 8389402717) (lf 8389402717)) (lf 3195139)) (node (node (lf 1368103) (lf 7527091316375616405520) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 8855446079352376918102) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 738667308461096972) (lf 15906676933) (lf 15906676933)) (lf 3408193)) (node (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1130494775464869902) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 936856480001851414) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391869))))) (node (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 8707709976289488486540) (lf 8855446047466539712540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 1044920335231418382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 1108015258624950294) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787525) (lf 1134996726899245086) (lf 112709673787525) (lf 112709673787525)) (node (lf 3557187603) (lf 8855355984270085161004) (lf 3557187603) (lf 3557187603)) (node (lf 16309215443) (lf 134148203675675) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 936857579513495608) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 237595) (lf 1135014321366990912) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 8265105215404137693238) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 747687700647411720) (lf 6241755165) (lf 6241755165)) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 8265006115321614434320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1080987063925211232) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 6494001588452941152268) (lf 7449944167) (lf 7449944167)) (lf 3195205))) (node (node (node (lf 1597587) (lf 900799095143424016) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 9297969747952281223198) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 1130500274499485732) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946225) (lf 936838887815708708) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 25840603750411) (lf 94568939716652) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 819750797746552878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1044943975603830854) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 8560226107782356140102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 34636696838159) (lf 1008922877850550356) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575925) (lf 9298077853035035983936) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 882802288551657480) (lf 6376054815) (lf 6376054815)) (lf 3490065)) (node (node (lf 3825524745) (lf 963849493148254224) (lf 3825524745) (lf 3825524745)) (node (lf 8412670172895966150788) (lf 138000520839176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 9076680866765797359628) (lf 16577781927) (lf 16577781927)) (lf 3244369))) (node (node (node (lf 107763146522757) (lf 878296495806578716) (lf 107763146522757) (lf 107763146522757)) (node (lf 62125695688749) (lf 8265105202209998159902) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 1044926383417786406) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 9002803832771928522790) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 26939175854089) (lf 864790095440904244) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508503) (lf 9298167915131978907694) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843413) (lf 1130537662458789992) (lf 1843413) (lf 1843413)) (lf 1139548161054703836)) (node (node (lf 15100780689) (lf 1135039058432458864) (lf 15100780689) (lf 15100780689)) (node (lf 16980091053) (lf 8855355999663247949896) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 1044942872669356040) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 3154485291) (lf 8264916049926136627228) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 135250333057032) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 7674593210272011567118) (lf 16040960235) (lf 16040960235)) (lf 3473761))) (node (node (node (lf 1006739467) (lf 85769960579100) (lf 1006739467) (lf 1006739467)) (node (lf 106114751783085) (lf 7527091331768779194412) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948557) (lf 1062946279485440048) (lf 16174948557) (lf 16174948557)) (node (lf 16443662547) (lf 1098975073886732336) (lf 16443662547) (lf 16443662547))) (node (node (lf 11879456909) (lf 954868679756505152) (lf 11879456909) (lf 11879456909)) (node (lf 3825655861) (lf 918833288083767348) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 1098955282677071880) (lf 2056415) (lf 2056415)) (lf 794689)) (node (node (lf 6778363941) (lf 8855211853688846254096) (lf 6778363941) (lf 6778363941)) (node (lf 12819292335) (lf 1008918474770874444) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 6493893502061884063756) (lf 7315726437) (lf 7315726437)) (lf 3473717)) (node (node (lf 90673421238059478307651620) (lf 8265006121918684200988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 891797947766325260) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1044931877552914452) (lf 139104396091621) (lf 139104396091621)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 9298239962830412316700) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 1071941932995690510) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194347) (lf 8560036937906308562980) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552966797) (lf 810742501865848876) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 8265105209906579554348) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 1130512371275055172) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 1107999865461932088) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269907) (lf 1080973874818842696) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 1080963974181027894) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 936838887815544840) (lf 16980386013) (lf 16980386013)) (lf 3211529)) (node (node (lf 819750800901554310) (lf 7527172381168909221904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 55531042086981) (lf 85221546491912) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 792710503989641228) (lf 7449927751) (lf 7449927751)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 1008895936393117712) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 7379562407478526738462) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 1044925283906158628) (lf 16040681671) (lf 16040681671)) (node (lf 7584210993) (lf 7674737337554715590692) (lf 7584210993) (lf 7584210993))) (node (node (lf 9731956871) (lf 1135014320024813612) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573477) (lf 8265042160611307880494) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856248672278) (lf 1071965573368102982) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147449) (lf 9003056051943247773766) (lf 8121147449) (lf 8121147449))) (node (node (lf 14966579343) (lf 1080987063388209219) (lf 14966579343) (lf 14966579343)) (node (lf 4094074909) (lf 9298113881832055013440) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1071953475719790600) (lf 14967038111) (lf 14967038111)) (lf 3326231)) (node (node (lf 3288637449) (lf 1080943083460100112) (lf 3288637449) (lf 3288637449)) (node (lf 98531217821732469624815622) (lf 138001863180296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032777) (lf 9002947933666353479692) (lf 8121032777) (lf 8121032777)) (lf 3539285))) (node (node (node (lf 4764803079) (lf 864776894858919964) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622097) (lf 1008893186003435550) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 1071947981182058534) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057660081) (lf 1044926379994841126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44531361882121) (lf 1008913530995081268) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 7527091336166825705524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 1130534364192292972) (lf 778333) (lf 778333)) (lf 9335178535360133824700)) (node (node (lf 15101075601) (lf 138551552344184) (lf 15101075601) (lf 15101075601)) (node (lf 4362592303) (lf 8855446071655795523656) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 1044943972181000200) (lf 1876131) (lf 1876131)) (lf 3326251)) (node (node (lf 15772000427) (lf 783712105122873372) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 738675560435449868) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 7674638246268285353998) (lf 68726792478765) (lf 68726792478765)) (lf 3309923))) (node (node (node (lf 7453250302387237781643) (lf 774708756708950046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849681) (lf 7822284272944942678060) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027399313) (lf 1098975076504469552) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 8560172052492199690288) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 963877535526600768) (lf 1543675923) (lf 1543675923)) (node (lf 8120639543) (lf 1008905280631341108) (lf 8120639543) (lf 8120639543)) (node (lf 1728667) (lf 792711602964119560) (lf 1728667) (lf 1728667)) (lf 8389533761)) (node (node (lf 99517413499013) (lf 8264925050528321617936) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 1135019264605880396) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 738667307118788620) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 90673421238059478307602444) (lf 900805695434719260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679563) (lf 1044920335097200652) (lf 1679563) (lf 1679563)) (node (lf 139104396091565) (lf 792723697592205334) (lf 139104396091565) (lf 139104396091565)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 711647908310794256) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 8264916051025648255006) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 127553751547924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 7231916400593078714404) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046286980976582794) (lf 918828887084204067) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638579237) (lf 9298167914032467279916) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879316) (lf 1130531062973005892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 9002902928456405270596) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237020685) (lf 954875284275494988) (lf 51129237020685) (lf 51129237020685)) (node (lf 1466539) (lf 8265042170506912530496) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 792724797103849480) (lf 16980353229) (lf 16980353229)) (lf 3244301)) (node (node (lf 8486322024707295297670) (lf 8265060158517142978576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 10402037768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 882782497342423052) (lf 16040927463) (lf 16040927463)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 1080971122617221136) (lf 2483134469) (lf 2483134469)) (node (lf 8781442908838841073806) (lf 8265042151815214858270) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 91263223513115) (lf 16040648847) (lf 16040648847)) (node (lf 7584194609) (lf 8781587017975575740452) (lf 7584194609) (lf 7584194609))) (node (node (lf 96217938911367) (lf 1008901984982138926) (lf 96217938911367) (lf 96217938911367)) (node (lf 134153036538034) (lf 8265060175009817395246) (lf 134153036538034) (lf 134153036538034)) (node (lf 135804116164807) (lf 1130531063778312272) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 9003056057440805912656) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302673) (lf 123158389522528) (lf 1302673) (lf 1302673)) (node (lf 8389107741) (lf 9298122889031309770816) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 114354578456584) (lf 1843423) (lf 1843423)) (lf 3473693)) (node (node (lf 7046733833) (lf 6641539521041959993372) (lf 7046733833) (lf 7046733833)) (node (lf 15503909063) (lf 138002668584968) (lf 15503909063) (lf 15503909063)) (node (lf 131957033582820) (lf 792711602964168718) (lf 131957033582820) (lf 131957033582820)) (lf 3539287))) (node (node (node (lf 4765048839) (lf 918841536836894748) (lf 4765048839) (lf 4765048839)) (node (lf 3288702993) (lf 1134993975838441502) (lf 3288702993) (lf 3288702993)) (node (lf 62127843385361) (lf 882802294390292528) (lf 62127843385361) (lf 62127843385361)) (node (lf 8892402629997261095088) (lf 8560226090190170095654) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10035389090457605750796) (lf 1008906383028650038) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802505322663) (lf 8265006135112823734324) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955020955674) (lf 639588113840177160) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 1024113)) (node (node (lf 352291) (lf 6641539514444890226704) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 9298239987019668127816) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1062963868517138440) (lf 1892515) (lf 1892515)) (lf 3457325)) (node (node (lf 1417261) (lf 7896026204447548293148) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 792710503452598284) (lf 14027399367) (lf 14027399367)) (node (lf 59930162339885) (lf 1044913185855307790) (lf 59930162339885) (lf 59930162339885)) (lf 3309929))) (node (node (node (lf 42333143932939) (lf 819744752982736926) (lf 42333143932939) (lf 42333143932939)) (node (lf 132504104607889) (lf 864785694508711980) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353741) (lf 138001997414456) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104664576213) (lf 9002947953457562779696) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 1008913531800387648) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705081) (lf 7896071254737473241142) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 1098956382188716040) (lf 1810525) (lf 1810525)) (lf 7584096321)) (node (node (lf 1026915284114751620) (lf 8264952072126085890064) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559217) (lf 9298167936022699835476) (lf 12953559217) (lf 12953559217)) (node (lf 15638241477) (lf 1098955282677137420) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 130303739125925) (lf 8855355975473992138780) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 1071941932861472780) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 96760781733910) (lf 139104127393965) (lf 139104127393965)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 810737552788455440) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 7527082316872943042590) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 129752774836246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 8707655926492527198244) (lf 1974385) (lf 1974385))) (node (node (lf 17043571204107) (lf 1008900880973979692) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864357) (lf 8264952088618760306734) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832804037) (lf 1130534361507938372) (lf 14832804037) (lf 14832804037)) (node (lf 135805928259766) (lf 9002947964452679057476) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 85837127663780156267462668) (lf 1080976073842098252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 7822338327135587500096) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1062940778772611080) (lf 6510338135) (lf 6510338135)) (lf 3326223)) (node (node (lf 7046750245) (lf 8265096187314162008080) (lf 7046750245) (lf 7046750245)) (node (lf 8412670172896167502018) (lf 90170355646472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 1062926485121597452) (lf 16577847527) (lf 16577847527)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 107212048367632) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 918821193455861790) (lf 1450033) (lf 1450033)) (node (lf 1071971074081079438) (lf 1130511269750145062) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192107241) (lf 792724797640802342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 95668451344430) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 8855401021365870575662) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761493) (lf 1062977065811017832) (lf 1761493) (lf 1761493)) (node (lf 2056427) (lf 9076861061328427384936) (lf 2056427) (lf 2056427))) (node (node (lf 15100797073) (lf 1135030264486920288) (lf 15100797073) (lf 15100797073)) (node (lf 16980123837) (lf 1080969471739166784) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 134148203675656) (lf 942181) (lf 942181)) (lf 3408159)) (node (node (lf 7046897673) (lf 6715389547731715719196) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 138004547862536) (lf 1646665) (lf 1646665)) (node (lf 131957033566408) (lf 7674584203072756809742) (lf 131957033566408) (lf 131957033566408)) (lf 3539291))) (node (node (node (lf 108862792384647) (lf 1008913529384468508) (lf 108862792384647) (lf 108862792384647)) (node (lf 62125695672337) (lf 783720901215895596) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473473078722576) (lf 936845489918836784) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1990771) (lf 936845484885475376) (lf 1990771) (lf 1990771))) (node (node (lf 97316511015053) (lf 900827140743299136) (lf 97316511015053) (lf 97316511015053)) (node (lf 135252212596902) (lf 7527172400960118521908) (lf 135252212596902) (lf 135252212596902)) (node (lf 2056413) (lf 76969572139016) (lf 2056413) (lf 2056413)) (lf 991329)) (node (node (lf 1400995) (lf 7084324422609508073488) (lf 1400995) (lf 1400995)) (node (lf 516127) (lf 8265105227498765598796) (lf 516127) (lf 516127)) (node (lf 1990851) (lf 1108013059601661960) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 59926672416781) (lf 7379562406379015110684) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 85221546852364) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057873101) (lf 9076861011850404134926) (lf 132507057873101) (lf 132507057873101)) (lf 3162479))) (node (node (node (lf 42334217707533) (lf 1008893184392585246) (lf 42334217707533) (lf 42334217707533)) (node (lf 1080969475564880016) (lf 900814491527741484) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8855446076609772716176) (lf 129752774836280) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 139104664330421) (lf 891820483057057848) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 105564055994432) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 8265060179407863906358) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 107756703105032) (lf 6510321693) (lf 6510321693)) (lf 3219847)) (node (node (lf 3691372583) (lf 8264961079325340647440) (lf 3691372583) (lf 3691372583)) (node (lf 614467) (lf 1008923972329013334) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 7231862344203410636812) (lf 15906676901) (lf 15906676901)) (lf 3440961)) (node (node (lf 130303739076749) (lf 8855392004271011168284) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 792718756098211854) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368015970476) (lf 1044942872669356054) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 8707709974640019669132) (lf 1008892086491807772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 1130531059349127182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960495) (lf 6494001601647080685604) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552868493) (lf 1135014319085289502) (lf 112711552868493) (lf 112711552868493)) (node (lf 7717953587) (lf 918828890037256236) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 138005084799032) (lf 14430134419) (lf 14430134419)) (node (lf 1135041811574325428) (lf 1044943972181000248) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253979) (lf 918844280247222307) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 8855446061760190873654) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 792723697592205320) (lf 8389369885) (lf 8389369885)) (lf 3482023)) (node (node (lf 100617059360903) (lf 8855301925681393827856) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 9298240000213807661152) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 747674507715854348) (lf 7047274567) (lf 7047274567)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 900827137522073616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221927) (lf 7896026205547059920926) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 90170355810340) (lf 14027382927) (lf 14027382927)) (node (lf 7584211049) (lf 1044925280483213348) (lf 7584211049) (lf 7584211049))) (node (node (lf 25840603750407) (lf 94566053601324) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 8265006131814288850990) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1130531063107223622) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 8707800060372300988486) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399830) (lf 116556286296131) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 8265096213702441074752) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 891809487940616200) (lf 778271) (lf 778271)) (lf 3178773)) (node (node (lf 7046897703) (lf 8855446040869469945872) (lf 7046897703) (lf 7046897703)) (node (lf 1630279) (lf 10402332680) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 8560226075896518934540) (lf 15503777959) (lf 15503777959)) (lf 3375445))) (node (node (node (lf 1105927) (lf 783712100156727324) (lf 1105927) (lf 1105927)) (node (lf 4362477615) (lf 8855401012569777553438) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 1130531060959739942) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 9076590809066900946982) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361898505) (lf 1008905279020367907) (lf 44531361898505) (lf 44531361898505)) (node (lf 30239992635415) (lf 1080959576134516782) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745097) (lf 1108013062084804712) (lf 1745097) (lf 1745097)) (lf 1139548161054703804)) (node (node (lf 1581201) (lf 1135039060579942512) (lf 1581201) (lf 1581201)) (node (lf 16980091037) (lf 918844283200045128) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1098986069003108360) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 7181033515) (lf 774704905868115996) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 138005219033096) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 8560036925811680657422) (lf 15906726091) (lf 15906726091)) (lf 3514795))) (node (node (node (lf 9597722763) (lf 107212853674012) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849709) (lf 8264961094718503436332) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432081) (lf 1130533260654116912) (lf 14027432081) (lf 14027432081)) (node (lf 16443662515) (lf 1107982273275691056) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559501) (lf 954870336271843392) (lf 114910844559501) (lf 114910844559501)) (node (lf 66524279136309) (lf 8265096207105371308084) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826971) (lf 1107962482066030600) (lf 1826971) (lf 1826971)) (lf 8389599329)) (node (node (lf 6778429477) (lf 774698308798349328) (lf 6778429477) (lf 6778429477)) (node (lf 12819292319) (lf 9298167931624653324364) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 639588116658765836) (lf 7852597349) (lf 7852597349)) (lf 3506485)) (node (node (lf 90673421184014633310388236) (lf 864776898415689756) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7181279307) (lf 1130512367516958732) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823949) (lf 936857579513495572) (lf 132507057823949) (lf 132507057823949)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 1134992876326813724) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 1130534357884059662) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090799) (lf 8707610890496253411364) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6346382602072256233604) (lf 864785697394393132) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 963864886311043116) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 936856485035114564) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 1108015258624950328) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269899) (lf 109959216431171) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 1135007169977974838) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1044925280483049480) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 1035927981531652258) (lf 8265042144118633463824) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734412128261) (lf 137998104625160) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 7674638245168773726220) (lf 7449927719) (lf 7449927719)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 1008885487811190800) (lf 2483101701) (lf 2483101701)) (node (lf 131404458745999) (lf 7896071241543333707806) (lf 131404458745999) (lf 131404458745999)) (node (lf 13624729743) (lf 1062939682415673380) (lf 13624729743) (lf 13624729743)) (node (lf 7584194665) (lf 8560181053094384680996) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745239183) (lf 864786796906020910) (lf 11745239183) (lf 11745239183)) (node (lf 134702859460773) (lf 8855337970971087274030) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134471) (lf 1130534361642156102) (lf 14430134471) (lf 14430134471)) (node (lf 66528440295481) (lf 9076843028238220197958) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 999903581552459918) (lf 1080987068958376032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 8265105220901695832128) (lf 8389107765) (lf 8389107765)) (node (lf 1826975) (lf 1098975073886666760) (lf 1826975) (lf 1826975)) (lf 3375389)) (node (node (lf 7046832165) (lf 9298239956233342550032) (lf 7046832165) (lf 7046832165)) (node (lf 12027736550504384708614) (lf 108862053597192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751488355205487820872) (lf 9076734909961325903884) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359063))) (node (node (node (lf 1543626759) (lf 878307490923020316) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446959) (lf 9298167906335885885470) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418129) (lf 96760781733915) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 1062940778772758566) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 44533509398541) (lf 98966986227764) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 8264961099116549947444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 1130537662727225452) (lf 761931) (lf 761931)) (lf 974959)) (node (node (lf 1008911880251736208) (lf 6715317483540607893520) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4362592287) (lf 1008916275747618888) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1098987168514752520) (lf 1925351) (lf 1925351)) (lf 3375405)) (node (node (lf 11745452171) (lf 8264952078723155656732) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 1130493675819008012) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 8560081961807954444302) (lf 68727060930605) (lf 68727060930605)) (lf 3342691))) (node (node (node (lf 1155085) (lf 783713199668355102) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 7896071249239915102252) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079633) (lf 107762541953080) (lf 16175079633) (lf 16175079633)) (node (lf 68727597867061) (lf 7674737344151785357360) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 115460667555987) (lf 1008911876090232867) (lf 115460667555987) (lf 115460667555987)) (node (lf 4362543157) (lf 9298167918430513791028) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 78069083783176) (lf 2056395) (lf 2056395)) (lf 8389402689)) (node (node (lf 125906229502117) (lf 8855220860888101011472) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362543153) (lf 963886876543598676) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 792710503452540940) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 97318390292645) (lf 7822338307344378200092) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 1130531059214909452) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 936838887815544854) (lf 132507057627309) (lf 132507057627309)) (lf 3309943)))) (node (node (node (node (lf 1204359) (lf 774708755769425936) (lf 1204359) (lf 1204359)) (node (lf 91276186993368266130636814) (lf 774706005379743774) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 96767425511446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 7305703376888051138596) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980775231620) (lf 918828892922937388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 1080958476622889004) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509764628) (lf 1062957274601717828) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 113038991888536552793096246) (lf 9076689904751377694788) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478020865789331144716) (lf 1008918477656555596) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466523) (lf 8855337980866691924032) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 91263223513096) (lf 14832738461) (lf 14832738461)) (lf 3162383)) (node (node (lf 3288653861) (lf 8855355968876922372112) (lf 3288653861) (lf 3288653861)) (node (lf 97926681115943859833552900) (lf 16844488712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 891789696731381772) (lf 16577798375) (lf 16577798375)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 79172890550288) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651726) (lf 900806794946347038) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845455) (lf 91269867438118) (lf 16040845455) (lf 16040845455)) (node (lf 62129722499121) (lf 9002947946860493013028) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222791) (lf 1008901980485607470) (lf 11745222791) (lf 11745222791)) (node (lf 134152566751396) (lf 918829989548884014) (lf 134152566751396) (lf 134152566751396)) (node (lf 1108007568553951430) (lf 1062963871671484496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121032761) (lf 9076843033735778336848) (lf 8121032761) (lf 8121032761))) (node (node (lf 1581215) (lf 1135030259721961507) (lf 1581215) (lf 1581215)) (node (lf 12953559221) (lf 8855446067257749012544) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 127550328602632) (lf 1843421) (lf 1843421)) (lf 3490077)) (node (node (lf 3825606665) (lf 7526983236581629083676) (lf 3825606665) (lf 3825606665)) (node (lf 14430036103) (lf 127553751547912) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461640) (lf 6125057700878335901710) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359067))) (node (node (node (lf 11208351879) (lf 1008892084880695324) (lf 11208351879) (lf 11208351879)) (node (lf 7583703085) (lf 7084333445201925619756) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192721) (lf 1130511270421233712) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919390896) (lf 8707800042780114944038) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10035389090457605750792) (lf 1008913531129298998) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 104465887019174) (lf 8855301945472603127860) (lf 104465887019174) (lf 104465887019174)) (node (lf 1827037) (lf 738667307118723080) (lf 1827037) (lf 1827037)) (lf 1024097)) (node (node (lf 417827) (lf 8264852992934283558928) (lf 417827) (lf 417827)) (node (lf 516151) (lf 1135017065582624840) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1098992666072973320) (lf 1990891) (lf 1990891)) (lf 3506477)) (node (node (lf 59926403964965) (lf 8264961085922410414108) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 792718755963994124) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 1107963581578018830) (lf 68726792233005) (lf 68726792233005)) (lf 3178861))) (node (node (node (lf 24740152582149) (lf 864777994370547742) (lf 24740152582149) (lf 24740152582149)) (node (lf 864788446912544912) (lf 7527172396562072010796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132505178579089) (lf 138002668585016) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104664576181) (lf 8781695110963702595632) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182836931262867980292) (lf 1080969474624847936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 499763) (lf 8265006136212335362102) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 108856348934152) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 1026919682161262724) (lf 810727105817378832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624304816) (lf 1080980466855444564) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241445) (lf 6125057699778824273932) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 97318390243469) (lf 918820093944234012) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 1130534357749841932) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 1107982273275625494) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 819734300642795536) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 7822230222052832739358) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 138004682096662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 8781442902787499622436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 25839664226315) (lf 1008913530458210348) (lf 25839664226315) (lf 25839664226315)) (node (lf 64325255864341) (lf 810743598491795502) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 1130537660042870852) (lf 16443416773) (lf 16443416773)) (node (lf 135805928128694) (lf 9076734940747651481668) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12684861581) (lf 112158239719491) (lf 12684861581) (lf 12684861581)) (node (lf 2056347) (lf 7896125303430559924288) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 1098969576328445960) (lf 794719) (lf 794719)) (lf 3375377)) (node (node (lf 3825606695) (lf 954842293893496848) (lf 3825606695) (lf 3825606695)) (node (lf 7822338331541218279556) (lf 91269867290632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 1071933684510556172) (lf 16040911047) (lf 16040911047)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 1134996725959720976) (lf 11074117765) (lf 11074117765)) (node (lf 3288719405) (lf 8265096195010743402526) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065159822) (lf 1130512369261789222) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192107217) (lf 7674638259462424887334) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9346855575561) (lf 1135002774548742190) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796951) (lf 963865985822670894) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843415) (lf 1130533264412213352) (lf 1843415) (lf 1843415)) (node (lf 2072701) (lf 9076870070726705397868) (lf 2072701) (lf 2072701))) (node (node (lf 1286289) (lf 131952335061104) (lf 1286289) (lf 1286289)) (node (lf 12685058221) (lf 9298239982621621616704) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 135247849521160) (lf 827459) (lf 827459)) (lf 3440927)) (node (node (lf 10920724719606016802824) (lf 7084324429206577840156) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 44535120453701) (lf 130852286480392) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 8560027918612425900046) (lf 7449976939) (lf 7449976939)) (lf 3318163))) (node (node (node (lf 1140924423) (lf 1080953531236483100) (lf 1140924423) (lf 1140924423)) (node (lf 4362477585) (lf 7084360466799689891884) (lf 4362477585) (lf 4362477585)) (node (lf 101553901350691461164236816) (lf 1130517867491098672) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986913395) (lf 1044931877552980016) (lf 7986913395) (lf 7986913395))) (node (node (lf 11879456911) (lf 918839888039215168) (lf 11879456911) (lf 11879456911)) (node (lf 135252682399910) (lf 8265042163909842763828) (lf 135252682399910) (lf 135252682399910)) (node (lf 1810587) (lf 936825693675814920) (lf 1810587) (lf 1810587)) (lf 991297)) (node (node (lf 1466531) (lf 7379472327789397770256) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 8855401037858544992332) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1108015258624950280) (lf 1990819) (lf 1990819)) (lf 3506479)) (node (node (lf 59927477723173) (lf 7527136358968959959068) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638012101) (lf 137998104985612) (lf 15638012101) (lf 15638012101)) (node (lf 132507057873069) (lf 792723697592205332) (lf 132507057873069) (lf 132507057873069)) (lf 3211631))) (node (node (node (lf 42334217805837) (lf 1008913529518686238) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564863632) (lf 7822338316140471222316) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5839167571) (lf 138004547862584) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980628) (lf 936856480001851448) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256777031044682629126) (lf 105561169879104) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 417835) (lf 918834387595395126) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 108856348950536) (lf 6241820749) (lf 6241820749)) (lf 3227907)) (node (node (lf 3154436103) (lf 819734305072136208) (lf 3154436103) (lf 3154436103)) (node (lf 680003) (lf 9298167937122211463254) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 7305649320498383061004) (lf 16443547845) (lf 16443547845)) (lf 3473729)) (node (node (lf 6936768500368374268044) (lf 8265105201110486532124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1130500273023090702) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 936857579513495574) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3441021))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 9298167905236374257692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 1062934733740933134) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 747687701855387684) (lf 7449927727) (lf 7449927727))) (node (node (lf 112710479093893) (lf 783720904101576748) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282405043) (lf 9298077842039919706156) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 138005219033144) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1044949469739221048) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 918844288233209928) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 1008906380142968886) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 90163711868936) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 127005875364007) (lf 864770301345923088) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1135030259722158176) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 7674593209172499939340) (lf 7047274535) (lf 7047274535)) (lf 3260741))) (node (node (node (lf 1089541) (lf 918823943845543952) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 8264961087021922041886) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845521) (lf 882795697320525860) (lf 16040845521) (lf 16040845521)) (node (lf 62129856913457) (lf 1062939679261130788) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961376916589078724614) (lf 107213927415852) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93091568025196665124454420) (lf 8855301942174068244526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672326) (lf 1062958374113345606) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393785) (lf 9002947965552190685254) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960982613777399822) (lf 1008923977362178134) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 8855392024062220468288) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 936845484885409800) (lf 1843423) (lf 1843423)) (lf 3277077)) (node (node (lf 7046750217) (lf 1008885489422041104) (lf 7046750217) (lf 7046750217)) (node (lf 12027664485213765386246) (lf 16844783624) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 8707800028486463782924) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 1006706695) (lf 810737553593761820) (lf 1006706695) (lf 1006706695)) (node (lf 3288719377) (lf 963857189729648670) (lf 3288719377) (lf 3288719377)) (node (lf 44535388905489) (lf 1062940781927301158) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856721) (lf 891803990382542886) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44533509398543) (lf 1008905283517022260) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424633159703) (lf 9298239972726016966702) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843401) (lf 1130538761970434152) (lf 1843401) (lf 1843401)) (lf 1139548161054572732)) (node (node (lf 1843345) (lf 138549404860536) (lf 1843345) (lf 1843345)) (node (lf 1564735) (lf 954873080219074632) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1107993268392067080) (lf 1990885) (lf 1990885)) (lf 3424553)) (node (node (lf 90068884478223274941366282) (lf 7822203199355556839452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 698136016963354636) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 792711603501269006) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162467))) (node (node (node (lf 11476787339) (lf 1134996726765027356) (lf 11476787339) (lf 11476787339)) (node (lf 106114751783057) (lf 7379562415175108132908) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101206729) (lf 1071953478740197424) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 7305793455477668479024) (lf 16577880275) (lf 16577880275))) (node (node (lf 14027202705) (lf 963875884313002048) (lf 14027202705) (lf 14027202705)) (node (lf 4362543159) (lf 963869284357554228) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 738668406630367240) (lf 1728715) (lf 1728715)) (lf 8389599297)) (node (node (lf 29140078338053) (lf 7084333429808762830864) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 1080976068808933452) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 7674485122781442850828) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 90673421238059478307651596) (lf 7527172387765978988572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167996939) (lf 936833944040112140) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823917) (lf 1044943972181000212) (lf 132507057823917) (lf 132507057823917)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 734172510832263184) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 6641602572536254922782) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 96767425511444) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 9002758795676143108132) (lf 16175194343) (lf 16175194343))) (node (node (lf 7526974222789667537028) (lf 878307491996762156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 8855446056262632734764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879364) (lf 1130517868833275972) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986896951) (lf 7674737355146901635140) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286173) (lf 109964249989192) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 7822320312737077985344) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1062939679260966920) (lf 16980353237) (lf 16980353237)) (lf 3178765)) (node (node (lf 1035923583015338118) (lf 8855337954478412857360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 85221680726024) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 8560081960708442816524) (lf 7986798663) (lf 7986798663)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 1008913528579162128) (lf 4630585349) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 8265006123018195828766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681615) (lf 792724804284579878) (lf 16040681615) (lf 16040681615)) (node (lf 62129722695761) (lf 8560226089090658467876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938911371) (lf 900827139535339566) (lf 96217938911371) (lf 96217938911371)) (node (lf 103366241173668) (lf 900815591039369262) (lf 103366241173668) (lf 103366241173668)) (node (lf 14967038151) (lf 1130538759688732742) (lf 14967038151) (lf 14967038151)) (node (lf 8121131113) (lf 9076861042636729712710) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302685) (lf 123156242038880) (lf 1302685) (lf 1302685)) (node (lf 4094009373) (lf 8855401031261475225664) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 107756703383560) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 3825508361) (lf 1134986279257047056) (lf 3825508361) (lf 3825508361)) (node (lf 14430052551) (lf 138001997414408) (lf 14430052551) (lf 14430052551)) (node (lf 132506789404873) (lf 9003056020057410568204) (lf 132506789404873) (lf 132506789404873)) (lf 3408215))) (node (node (node (lf 4764852231) (lf 900827138327379996) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688721) (lf 1080950780041494558) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192777) (lf 96767425577008) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587536) (lf 1071947978161717286) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44533509398537) (lf 107214464286772) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730988573316399126) (lf 819754096281436212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778315) (lf 1108015261108060268) (lf 778315) (lf 778315)) (lf 1720439936224313406)) (node (node (lf 303139) (lf 8264843985735028801552) (lf 303139) (lf 303139)) (node (lf 532543) (lf 9298167929425630068808) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1107994367903711240) (lf 1990887) (lf 1990887)) (lf 3391789)) (node (node (lf 15772016811) (lf 810733702887145500) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 747682759690207244) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 8707655914397899292686) (lf 62129722466349) (lf 62129722466349)) (lf 3178857))) (node (node (node (lf 24740152582155) (lf 783715955963707422) (lf 24740152582155) (lf 24740152582155)) (node (lf 132504104607917) (lf 8265006130714777223212) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206673) (lf 138001863180344) (lf 15101206673) (lf 15101206673)) (node (lf 66528305913909) (lf 8560181059691454447664) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004465171) (lf 1008911880586788928) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524816023605) (lf 1080962874669400116) (lf 66524816023605) (lf 66524816023605)) (node (lf 1663131) (lf 936826793187459080) (lf 1663131) (lf 1663131)) (lf 8121098337)) (node (node (lf 810742502000967812) (lf 783705508053106704) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 8855446078252865290324) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 76969572204556) (lf 15906709733) (lf 15906709733)) (lf 3440955)) (node (node (lf 130304007577771) (lf 7896125283639350624284) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663115) (lf 1062934733606715404) (lf 1663115) (lf 1663115)) (node (lf 139104127590605) (lf 792724797103849494) (lf 139104127590605) (lf 139104127590605)) (lf 3342711)))) (node (node (node (node (lf 1335431) (lf 878296495001272336) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 8264925058224903012382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 16844783638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 7674638258362913259556) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980976582788) (lf 918841537910636588) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 29140480991253) (lf 9298239971626505338924) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916741) (lf 1130533261996294212) (lf 14295916741) (lf 14295916741)) (node (lf 135805189939383) (lf 8560226106682844512324) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606868) (lf 1008918473160097859) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056371) (lf 900825486644019264) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 936839987327189000) (lf 16980353181) (lf 16980353181)) (lf 3211535)) (node (node (lf 3825524773) (lf 918813496874467344) (lf 3825524773) (lf 3825524773)) (node (lf 117111747322053) (lf 10402054152) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 936825693676175372) (lf 15638257863) (lf 15638257863)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 89619862323216) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 7822338308443889827870) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159878) (lf 137999849816102) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584161841) (lf 9076734923155465437220) (lf 7584161841) (lf 7584161841))) (node (node (lf 11745353871) (lf 1008913530592428078) (lf 11745353871) (lf 11745353871)) (node (lf 134153036538020) (lf 8265096203806836424750) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101255893) (lf 1071971070926241872) (lf 15101255893) (lf 15101255893)) (node (lf 2072827) (lf 8781713142954398154832) (lf 2072827) (lf 2072827))) (node (node (lf 1843359) (lf 1135030262339436640) (lf 1843359) (lf 1843359)) (node (lf 12953559213) (lf 1008911877701107776) (lf 12953559213) (lf 12953559213)) (node (lf 1843409) (lf 129749620293640) (lf 1843409) (lf 1843409)) (lf 3522845)) (node (node (lf 7046897713) (lf 8264852999531353325596) (lf 7046897713) (lf 7046897713)) (node (lf 15503777927) (lf 138004279394312) (lf 15503777927) (lf 15503777927)) (node (lf 128108541542600) (lf 6493992582353198022670) (lf 128108541542600) (lf 128108541542600)) (lf 3391835))) (node (node (node (lf 13355835527) (lf 1008895937198424092) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605713) (lf 7527055302971760164908) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473473078755400) (lf 891809493645049904) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1085498367650955440) (lf 9076861025044543668262) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10035389090457605734408) (lf 100066497855542) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1107989974220161190) (lf 864790092555223092) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810643) (lf 747674506507681800) (lf 1810643) (lf 1810643)) (lf 1024065)) (node (node (lf 1351843) (lf 711647914015047696) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 8265096220299510841420) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1107999865461932040) (lf 1925315) (lf 1925315)) (lf 3359023)) (node (node (lf 26941055082509) (lf 819740902141902876) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 1130500272888872972) (lf 15638012103) (lf 15638012103)) (node (lf 110016382146554406048989228) (lf 9002947934765865107470) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244397))) (node (node (node (lf 24740957921293) (lf 878307491057238046) (lf 24740957921293) (lf 24740957921293)) (node (lf 1080961229026328720) (lf 8265042159511796252716) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178546321) (lf 127553751547960) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104664461525) (lf 9003056039848619868208) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981059645083369476) (lf 1080971125838446656) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 864791192066850870) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 114354578161672) (lf 6510321741) (lf 6510321741)) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 9297969740255699828752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 1135023662652391508) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 6493992581253686394892) (lf 16443613413) (lf 16443613413)) (lf 3375425)) (node (node (lf 130304007577765) (lf 9298077833243826683932) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 747682759824424974) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 891820483057057814) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 864780748316999696) (lf 1597579) (lf 1597579)) (node (lf 131403519221931) (lf 8264952079822667284510) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027415751) (lf 747687708499165220) (lf 14027415751) (lf 14027415751)) (node (lf 7584211053) (lf 9002803831672416895012) (lf 7584211053) (lf 7584211053))) (node (node (lf 25839664226311) (lf 1080958479508570156) (lf 25839664226311) (lf 25839664226311)) (node (lf 64324987297813) (lf 7896026214343152943150) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 1130538759554515012) (lf 134705007206597) (lf 134705007206597)) (node (lf 1112522164304265398) (lf 9076843027138708570180) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651873420) (lf 112163273244748) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 8265060184905422045248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1107976775717404680) (lf 6510338079) (lf 6510338079)) (lf 3408145)) (node (node (lf 3288653833) (lf 9298113855443775946768) (lf 3288653833) (lf 3288653833)) (node (lf 8412634141899923931268) (lf 137999849668616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1107962482066391052) (lf 16040911015) (lf 16040911015)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 1135014318145765392) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 954849990474891294) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065127054) (lf 936839992360697894) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192107185) (lf 8560081975002093977638) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26939175854093) (lf 1135014320159031342) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772698647) (lf 8855446057362144362542) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761481) (lf 1071984265065775208) (lf 1761481) (lf 1761481)) (lf 8389566573)) (node (node (lf 1581213) (lf 131949449314371) (lf 1581213) (lf 1581213)) (node (lf 12685058205) (lf 1135012667536113728) (lf 12685058205) (lf 12685058205)) (node (lf 843811) (lf 891820483057057800) (lf 843811) (lf 843811)) (lf 3473695)) (node (node (lf 10920940896786848186376) (lf 7527046286976412385308) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57729259987013) (lf 138004682096648) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 6494001589552452780046) (lf 7315742795) (lf 7315742795)) (lf 3375457))) (node (node (node (lf 4899086345) (lf 1080971123422527516) (lf 4899086345) (lf 4899086345)) (node (lf 7583703057) (lf 8264952087519248678956) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1044931880975925296) (lf 14027432137) (lf 14027432137)) (node (lf 13651122103080490516530) (lf 1062946276330897456) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 14026940559) (lf 918841539252813888) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974220161190) (lf 900818889574252596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827027) (lf 1044912086343319560) (lf 1827027) (lf 1827027)) (lf 925793)) (node (node (lf 1351717) (lf 7527046280379342618640) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 963882478497087564) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 6051171644292049518604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391797)) (node (node (lf 59926403915789) (lf 7822284264148849655836) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077641) (lf 882790748511567884) (lf 15638077641) (lf 15638077641)) (node (lf 139104127639757) (lf 936838887815544852) (lf 139104127639757) (lf 139104127639757)) (lf 3285391))) (node (node (node (lf 81000834017446539126980612) (lf 1080971123556745246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 7896125292435443646508) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 130852286480440) (lf 5704933395) (lf 5704933395)) (node (lf 1135041812513980596) (lf 1044942872669356088) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777044238822162438) (lf 107215269593152) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11584834534455200006170) (lf 8265096208204882935862) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820701) (lf 114354578178056) (lf 6241820701) (lf 6241820701)) (lf 3260675)) (node (node (lf 6912598055) (lf 7379562399781945344016) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 1080981566367072342) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8560027917512914272268) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 8707709976289488486564) (lf 8855401011470265925660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 85221681070094) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007367613317292) (lf 1044943972181000214) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p25960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdba1c9c377072516261a0831e887f1614791443181620092169c4a709a61ec43f887b8856f10c427840039dc6342c71782b700b2388c2cb800307760e041dc84a31e0a38dc6f682c300923d2c70b82d31e7e1c6c2dc8f371c6638a43248e3506ee38c432e86a7000b1624002443b8876138421f472b81521c563f987148d2b076c2b483fd0bad0ade6858e2b1ea638bc2cc8003077616dc2b98e290782342a07fc8070ed60bfa002c5bd0d2a1fa43f787f50eea1f243958541000a03fa001c003056e0164771cf531a1538262cb8f4c856f000c15b8e2e9bbf15342d947ed8cc21a6202ec05d07511f7e2b785c30c7617e2393c5391e450ade6858e2b1bda382471183dd097e131471487ed1e86388c1bc80450b32377c07587271c6e129416182b68e4f377c7118f251dc61e1c71a87df053a12343934f259bbe3b8c71a856b091a0e4a771c5710cc21a0c33e869f050e0d041574e099a16388c3f68e230b323cdc71a8ddf056a0a743588ade8007000c685482382b23b8a3c1c33703f90e861bf83a08ac33c8c02ec0a90e321e42029c7830fea014c79240039c5e017400142d38b2e1584169871b10451fb60d18e088a7b0dfc01f8f5a8a7714f429d8539094a0b7416187950fda1a52411c8231c613d461048608904715a471447e187d610f22ebc5bd0bad01767a9805d1e96385c79f8e330fc23c1441147e19e7e38cc2cc8159031e08247158f511eae162c3f08e309ebf088c7814f5d8aa2154c0124f5b88220e7a7a6c5731e993d6629484f09e0b0e042ca83d71e093d5e79f8e330753162c79140039c5e000c7a985610b3216cc2db8e23036a385c32483d7075238c27aac665063d0b4e32485b285a30b44169831e800738bc0018f551ea11fb63de87ec9ea315bc2d986491c2e3d2e0da8e22832305640c848238d9a38da3e3c70b00c11c6e2cb83d10ae616da001cf510b2e0e0471883d7077216dc2dc8f370962152c2b98e351bda38dc714865d00920ddc001818f1c12067c70b86431e95000e30d82090c2638cc2de85890c121f743f187f50eea1f2438d85410006208c05487c69eab16647a9ce090346388a3f0c5bd0fc13d4671883a91c453c963c78f249e83012c7a08060875338ac0258379034606d47048e1702b216640c78f3f041238cc2de858b07521f863ca87bd0fc2187c3044f4f8b8617e27a6c3d10b613d2e3668e329b7736ec2fa4f498e461cea7a3c1cf063d3c6e78d87829e8b0db44c34f438056377a7a0c70d0eea1e5c7924f3f844a3c0a79ccf390b593cf600480190afa12741d04f3b8aaa186279ccf231e2a1f3a6ddc5550cf90e9e1bc83a68f8f02b46dd42b785ba0adc07f479386fe1f1a07ec379075603f415bc2b70f250b762c784a507550b6e16d830b05b93cde2b885b68e5319f414585fe8e331fac38c42b78fbe1ca215ac2b706060ad2771c0591dc51a160ab803d02dd1a061f584388bff1a142a386808bf717fc2a285fa8fff1ffc3a9c7e50ea52cae336866f16553cd62c0817680cb01940464f3380f6369a798c5430a8a1862797c07b13e13cb603280b88d430194048469d8d3a153c350450786fe141c28483a28ed31fc43b44f2b80ca023a794c10d020e023a793c0170abd3c962c88f2386f20ea2790c37900a60eaa78fc287063d3c760ac859f0abd267e293843892ef03340678ce492e3267c4bb866b12e1267e336866f133d3c6e3fa870a9e333c543cf478d8f1a1fcc38447a98fe21ea278bc5930b650e461bb83909e2b1fcc3c64f1389ba13bc20a4f0f8d723c3a788c3770ace0f241c84f0f8cc613c204bc67b0d8d024e049800b012d1c0e22580d2899b14341cb8414880b19dc339855e880310042668404895712ac381873c9e1b1b4c3688b829e173c2c59a86d316713c2e37086d717091b2628986c88df71adc36386c90cc215dc2af46f9800e1bec37c4f098ae60e6a783c5750b693c1625883b8893f126424f84f09e0705642cc818e8453019c11480b89e033b044fa807b138912b625684f0981b0dfc6064eff86fe055c0208024855b0aac156831e981b0e8c22f83a08fb71fcc3ed4c0b981a302c2784efd8b0201041cf47898f7a1e22110c6610d3d01ae086806a843b088410e831e9df714241f5846108292a5e36f86d5152d3bde2128ef69df30d7c7784ef7884608d20c9c15903253bd605b82349de705642d281929de30cdc1ba4eef8f0a1c4e3f587128e4f1c9c07b4eed8fbe1c9a3ebc7eb0fad3bae7758b850bda2a4a775c5e90be62a3a774c50b06823b9e35b86c89dcb1fd43c14ee38b4a06423d6c8070f593b8639187c08e9f1fec3a747038e061ec276fc33714f13b763b087f10e611ff63c187f50fa116ee3b087f10ff916e62dc85430b753b6e2cd869a85bf0b7c18982389db3056c0ae831e94f30724101495d92ba263c12b8a789daf1adc1a185f30d951c16382872101a51cbe3bc87238ff61cba383c7070e453b563bc875f8ff61d7a769c383070a13c2768c47d09253b3e23e84aa9d9b0a1c765c1c9067a0c7a764c1030a0a045a4aec25904c225723e3c57d07411bde37b87c70a811d6e3f2875a8eaf201c3ab47f98ff61fe239cc8070e711d063e28740900b201c4024ec78e0e1cd2762c0d31d871cbc3fd871e9d833b04542807912c93b0603b807d132d3afe2e3831909e1) (q (ReplayFast.packedGroup 6 0x1eae39b87aa9ef707f42bd81749ef31b445a64f778766157a7bac17b05953dce18582b29ee317ac773474b850205ec3a5875b042d3dbe2cd86989edb0c4c0ff4f4d861a07fa267c4cf080539e603e8e789d7b0d7c11a4ebb850203fa73cc3891d5e39e42004eb99cf20ffa757c32909fa01f4746c0f3023539e63ce87329caf15fc0b84e398aee19fc2aa85f49c0715d40b84ddb82e205bc2a18009031d1c0e03d80a10482049c3818d5d8e421cfa2c4c6830cfa0a1c2c447fb80aa3d32395c44d0e550f5632085b4855b12343fd40678016019c156817481f303e41ea8d5d0f7701543dd4db181fe1d340f340f981f2357672b8f791ab9333e01e81728e57014c1c8442d8b0210b238ac00902e91c2e332828e8e1300240b944af807e0e721d3c58100820e8a07cc0f9199e39e207cc3d51bb6357407c86431f0103e61ea82250b3e063c02c80091aba3e0475783791c06357402384af1d1a06bc71c8f6f1b6200a403180bd014f018438587091e2a1c5479183a7014e14fc07c44af9aba0eec1e0872b0b6912b62aa85450d05038611180e0885b01041d0440b895e12b21edc57307b600fc20542b7885a0ada750c3c11e4533461ed85b48fd30a1c16c40e181c209da395c5731d410f566ae83d50fd23aec668872b1b6200f47ba4cd1801200340058d5d199e39e475e8ea1079633443268eb89d7b357477f8f7499a30eec6ae83c11d5e165c2da8e8d0aea06bc71c4ccf999e3572395cd5d0e5639e4667c1b51d191cae3f48ebb004e00246ae8f7b1aba38c47818ddb0412011c03180bd00c21cac38447e99efe35721eacebd1aba3dc46d883d51f021fa471c83bb1aba33446678e8d036a068c73c8e571ec61b1c02c864d1d5e0f1475c47e99ee635721eacd5d00523db47578f771bb6011c05e80610e161c2438887151f02357405e8063008e0f5471c81991cae01643f48f0287ab165c6ae802919a2333c2ba817303a601fc1f883d11d420fe475c83d50b6a193473c819f1cae01647b143d187a20e7a7bbcd5d1f063ddc75d4f8380ae35740d381b91cae39e41118f7d8b4a063a7b6cd5d1eda376c7be8f819d763dfe0dd8e8c9efb35747bbcf771cf238c47bdce571ef3068c7464f779aba3344667819f0356395c71c80551ec53db601480bd1ed91e363c68f229ee335747b88f759c723dce0d78e8c9edb011c7b64f719d1a3dbe6ae81b5037639e475d81f51eb13db61d4878d8f1a01827b5c57f02e93da6143836305b13d9e19e8a789eb315d40b9448189023d627b2c50d1a153d8e2cc85750322063c0ba87c502e53d862c081749ebf0c341014f5b8b0205ca7abc1f502e5107629487e0882f105c26c841c9ea71f9c1f584d5086d3d36115859f03251eee11587ba9e970d741ba4f3f806a0fe479f4f438ea61d2a79fc4590f421e7c7728f150e4d3cd614382ae9e4b168c0c74f1789ca13bc21c4f118a5a04b2784c3f30ee13c1e3fe85ac9ddf15a4031803503b601fc77783909dfb164c2b7863b0b653bce3f284589dc7190c78b4ed787d6104a766c63108b13afe28584869c6f158c31785ac81f303e437c48078c723c6422c44e7806a139a3fdc56b07251fd6296836502591bf637e80a881db0a2407647f18fe208e23f9c5950fd91fc618982d48fd7056401247cb8f96389470381a11c211bf638c86fc8fcf0fac20a47e58f321e1216fc36305bd1c9e39383908f9b16741dc44e787f23c4226fc4df09ce10e23e5c7cb1c32067470547cb834a06dc70247bd844a1eee2cf818e8eff13543bf47b78a4e1a023dac5a507711e8e2cb83b88eff136421c40fd80a203f229dc0510a751dd635d8ebe88170dfc20546958c461a5216ec37905b9025e35b8096822f040c08b4127820a049a08cc1030231046e081811a822b040c08a438f86ee0e3a1cac377072904960828124830705440c143ab86f20eaa1d6c37907591d0e3bf87428e6f1dfc39b41c78eea071a386c7750e191c063de87008f2b1ef43ca479d8fca1e723a4c7e50e911c863f287208ec31fc43b047478fe21d1a3b7c7fb0edd1bfe3fd86fe8f371fec3cd465f900e197a3b8c8070ee11d9e40387668f331fac3d147118fea1c421f4c7f307d11bd63f986f48cbf1f9c32f45418f9a15023b9c7cb0a81134e3dd84d28ee31ed4269476f8f6e134a1f4c79907d10bfe3b982fe8edb1dbc17f474b8ee20bfa37fc76d05fd071e3a581c6800f1bfc00346fd8dfa001a37ac6f5000d1c0638080068753013c1d44e3582ae3cd2364c6b70d9138ce1bf8f088d8f1664783422980aa08a2076c10b01d907460ad81d0831f05640c7418d82b2063208fc107023d05de0ab817682eb055c0ba417182ae05c20b9c15702e5062e0ac818a873b0dfc1ce43a386fe0e8a2e3c6bb0b8d1b1635b86c68d871adc36244878d6e1b0a1dcc38107710a3e0ae828e870b0e14243416f82ae05ba096c10902591b2e35b86ca873f0dfc1cf439b86fe0e6a718c0551ebd38be02c8ef29c570dfc77e4e298a263b5a205c40b073d081e0128551031d08061008305040d388e26c843c9c2f184c3294ded8c26195a29ec5790a791f161b18ecc8e6b1cd417f87c50ee51d163ba87449a170fac20c47ef89ce12d2001c0031a1606ec71147e9841202a23e4c52d0f730fac21b47b18f821e9e3fd87a68ed704840a646a78e5e) (ReplayFast.packedGroup 6 0x80c10586231716076c01384ef0202041c26e810908862fdc1c383770ad20ff420d8893137e284429b842915022e3c28f84fb0a62018c05f87bf00fe1c3c38984230f0a2eb41ca8a7d0dea11fc3b885bf07d12fde105865b17e529f60278429171d1fae2b885b08fb33bcc1c8465b8cb61f560da8bda8cb7188c105865b0faa1f643f581b90852300a3f5c1b90fd632440208889835630aa3f5c0c907821a523ecc4230372328a3eac4ef09ba106432d81db060e0c6410187d90faa18d432c8a828fb30fec3eac1b91961196e0d5865a8f130f7c2d8465b8cb61bde0da86f68eeb123453e46f7833e30d232dc1b50c46032432d8c248d2b0ff4777465b8f76164c085810d1dfe15d45ff8c6d07fa3bbc1dd85b68c47188c0da8bdb18fe1374277820b09ca13ac3ba8319061e1fac1188623035606e40da8bf7083608d4013800f00220c1c10180c90cb61a541fe88888d2b076c056895e8cb7196c64885690d2a0ff41e087d90f120e4232dc58b06f2076c2de8599184a31b42ba85690d2a0ff42af87d51126196c37b4bf780823092311c20b0c460e1c5f9cbf30fb706a45d246239716076c183831904060c3c3f58235177a188c2de820909de137420d8ba90d2a0ff43ea87db015a257c304858b06320c3c5c58bad019a3bdc5d84bf3975201045cd48a197be0f045ef8be3079610945f34889991210947ed47eb8fd622244504a57984e0f0461448a197363f640dc818f0b3230aa444c7eb1fb206ac0d6818f0b322ed23f5c7eb177a067c0dc8c4b1e0632fa3f5c4dd09de04340858eff0836082c01383070632080c3f58b8b033e2f3c0c7859903722faa3f5c62303b61fac1fe85690d2a295c54187d9041a091c3c4895f072222245ce83cb08e230fa444c18f0b3211c432947eb9752067c61c818f0b3206e4648424989620b62105c3070632080c7ef8249060e0c64101810b061e13740868fd318162fdc105823102b2009477388ab0da2229a105cbf71fba042c086888917e6082c664820d188e081e0ac8206841722247ee84ef0216139408683fb07fa082c4508cb7086e08341c087eb187d082e277810b09ca04341058159004a0e0422048a18216043408480b908e211ac45080250a96227c1cf8c9891430dfc4508c998c4632625f9c889021604340848bef17e6188c106820f179e2f1c0ac80b9004a0dfc45084711fb52fde5fb8fd117dd302e7e98249060e0c6410184ef02160c3c26e810d0832106c1bf802502b208c4668820b11122fdc7eb8bee97ef075c0ed8c2c84172fdc107820b18952fde27784e509ba13ac5fb820d18153346086810919a13f4e12483070632080c277810b061e1374086810918c62f546338c211fc2077c20c841b06fe00940ac8231185e22241098bfb19a3119405c4249860e0c6410184ef02161374086824918c62f547e98c211fc2106420d837f004a056461785530a96066c62f864119a13f8661081df021604347ee83fd18a60dfc0128fd582b230bc0cc8ba09fa70c1c18c82031fbd0926183831904060c3c7e98fd51fca08bc1244fd7979e2f1c5e5820b03b22222124cfd309de042c26e810d1fc6076c44482491fbe3f5c7f38025113e190420c8fe09fcf13bc27283811142190421c4fdf821604347ef4fe59faa0c1c18c82031fa613bc26e842908323f847f1cbcf032a06845e58f5917d53f86085810d03b63f747ed83fb1dfe30fc0ca80029fbf05cc0ab854900493f76085810d112a225c0124fdb9fb60fec1fb8bde9fb72f9c1fe8c8c9fb33f640ca81ab17393f6660f819f17353f5e7eb81ad0342307a7ebcc2b032a310a7eac3070632080c7e9810b021a311c7ea802502ae3f5a7eac3070632080c7e98c471faa3f5e0ca8c2c9fab15240b94fd3821604340ac80250a923f4c7ea817318593f560d58bb89fa71374277837f08363f4c0ec88971fae3f540d68bea9fab1374277837f0836076444b8fd717be0fdc7ea8be69faf07641bf83fd07f632340d68c911fab190431988a09fa715241bf8fd303b6225c1fe8173184d3f4e0b98bca9113042c0868889110e00927e8c1d91795025e2878341012d179603e81188bb7176c2f2855e8ef71da43bd4fcf839a08d27e6c37f0706104a7e5c5e30bb2157a7e4c6750cf2157a7e3c54f0a861a0a7e2c4fb1d2d07ae129805f01ad021e2be83a1010e047a0f2c1eb05ee07923f7c5290fde11023f0c4630fc13a5e19780770231354674b8d5107823a8a7a7c63d1e9d3f0e1de83cb1a613f061a286c49f2f145c7cb4fbd864a08fc7de42378a520ed42204233846e0c341194fbf815a184c13582349f7b070c0f34fbb8b923b9a7dcc5e908253ede7318e571c2125a64b4898f04ce2ab24b4c27304d225a27dac5a303193ece33882a49f630ed43404faf86763b9a7d6c05503153eae411843a9f531d841514fa78652058417882a880d70fbc0354fa58af605ca79dc54f1e753e8e33383849f4315ec0b845bb8b760a8a7cfc2fd05453e763aa8ec702353e6e2bf857b0d953e662ea85010d813e5e1a28ee69f2b1d843a84f9388e2184c056843c876f0edc21d4f9182f21a1c16d4f8f8e021dca2eec5e70bba157a7c1c3431f053e3614382b287e70fcc2474f8b8af20e827c4c50b0d893e1e07d868d1d9d3e163b4873c9f07142c7b84f818b3e06327bfc1991c7d))) (q (q (ReplayFast.packedGroup 6 0xe9404c84ef09ca10e42218001172e0de45c5806301be011429b8b9301d600c437e8101020e04240a98155108a22c443681110226147c298812301fe1efa02dc3a50132016c00040e98ade16d206fc0df01d202fc0618b8a81d3037c00080e917162f1c02a819f179d03a606f80c9171e037c06480cd0e1e2ec206fcbd501be2fec05e8ba081bf2e84065870f18b501fe313890a80930e0421b402d8c2608c2000c0df00022ec4275804909de139421b8439033e1eec61f4001804e012431180df09d60e3c2b784ef0632042c18384e5021a00041f8807f0eea00b421b84390c761f7c0fe8eff14fa1eec07483f9033e30e2074cbe31e822f3a016c10b021a00b477f80e880ff00041f880490c46037c275838f004e13bc18c810b060e13940868b8b07f22ea477f81fd07b1000601380490c46037c275838f09de042c26e810d0bf62e2c5d680cd03ae2e6c77f84151752196c3ef81d30c720ef401a84591e7e1e84000871100fd075e2fd84eb01be13bc2728437060e0c640af81fd171601240eb80270c46037c275838f0ade042c086863b0b261f7c789837f0b6a0e6431580248bf7009c024862301be13ac1c7856f0632042c183810d0bf60eec1e283cb19123bfc0fe86f71956170c31d8593091a17da37bc4ef09ca180421b45fb80921f5402481ab0bf518ae31c889e8bf7012460a804909d617ec0da8c708bf7037c0248775100e037c0248775036a012c086810b1dfe00a463687c71dca1c9a1ecc7df086d0e3e277810b020e13740868beb176a32c465180290eea0f141bc804b07b217ec0eb8c2b1dfe10541f08c9113ce24140388c130f8e3b9437c80f1071d17ee5f58bb51962328c3ba83d900960f1401484ef0216041c26e810d035630ac0ab8eff082a0f8464889e714ea241c012816b18262b6c07980611e360e3a1ecc10b021a0fe41ec8c9089d701243118bf309d6208c18783151e0a0b62275c4eb173a26fc02444eb8dee012206fc0490c46037c5da84eb06321e241878425046a067c7be8c4289d7188c06f8bb500922fac3c4810b021a0f6465f8ca30b162ed4064802919220f04025878c87b33bfc444425987b21e2a06fc0df0f1213bc27284eb0487165c22040e9805200bc5ef40df821a0c1c18c80e903fa009c3238789061e042406f80b917ee08c2074c0270c8e15bc3c4804906320c3c31585fb08be03a43898cd1046216642da40e98f12009c074862b0bf6117c323804906320c3c1218231046a096406f84250d8e11844ae88a114ae075c4b0895b0de6258a4aec95d12fd090e183830f06ea090a12cc307061e0dd2126c1b51869090e2fd80270c8e01242328259049a256c1218984849b08fc126896284b3256412c896c8bf7009c323830709ba17ec60786c484b309644b34c27835630560da8c24981f0f7c01386470ade17e42a687ea81d3191c2b784090bf215340744bcb973a26fe0ce8ba48c5701243c48027177a191c2b78319061e16cc118856f0c8e16cc5ce820d174a0c1c18783750c560db455345b38b3216ca3c4c789137e303a246c30709ba1232016c02d00522f2a4dfc0270ade3d3c22f80270c7a15bc4df4c0f8c4601245f9cc0b17691e2631180490f122fcc605c1b518ed2fce183831903fa009c31e85c30b262fcc5fbc3df0d8d2fce18c830f0c3210a411747898c46009c183831903fa2ed42c9857b0c7a1e2253ec3bb14fa0f044df8ca294fb0eec64889bf8b2616d21f4c42312be0f341e383e892bf2eb41df8ba89127224c1e683cf1919224e5d883c91751188e02481b90c451e2e24e839a8f0f15542fe4775819e03245f34713818603245e3470f860e041c187810901be14dc1ba814c8cb713bc27284368c4701240db8ba48b7f06b45cd43e9884632221c3c5c31e3901260248c5f174206ec627420b8af20f64204839e80932f5401384ef021613740868049070e00941bf838118a6315c1058c5b082a0ef45d080cb009616fc31d83e918cd16fe5ea837f18a60fe4183830f1236247c378837511bd082e024820b09d703d4013448d8fd61b121c3c1571faa3082105c10b021a3d72024cba10092314c5ea80270416316c06583cb070e0f5c62b804b07d23bf463343e98c523cfa1c3cba1004e082c2b785b709de13942c98597086d082e2b7864707be16d46278599034630ba07ac56f0c8e1e22074c3dd060e137432384090fd61b142fd4027841603a40138c53009301046108ba1035e313a013c0e917aa318c10583070632080c27784dd070e15a41fe841b07d2077c6108c0f17420e1c013810709ba13ac07a85bf07221e2c38681710afe31ac250848d13da01dc02445bf879a380c62f40f597420c1c18a80f5079a0f0462f8c570b2e16fc15940f58522303c5d0802707221e1c3c58eed0e1a012403b80f501d63052024c061009230521f4c4dd09de0e1c20d80e917aa318c1fe85690416009c183831904062e841f48c4f0376068c62f8c2f0b3216fc53a83910f161c341eb83df18ae316c02580cb00c116fe1dd8f3687d3303c1c384dd09d631ac250877481d303a41f48bb888ff026478b43e981d20e560da8c7a81d30c1c18c82030416188c32d8b8b03b6009c27784dd072a10645d883fb019a257c0748bf303b60fec06686350ad20fa41dd87d887d329d421983bd17590e5632d83070632) (ReplayFast.packedGroup 6 0x28452549698a8e150c34f45118a22047a024c3830091082e1058e5492c700fc1d146678cce157a4afcb610116280a444c5d5111125762918126920b0d3409348b1807a3d5a450c0fb0a460492449c5051d2d222603d81e690db182c307855e908b0cfc08f481d8a5210f2409c33d04ca05b4395c1c903fd043630686110abd019e08680668e070d5c381445388a61caa403c3bd1e7d0fa61f48892810f15f404347fd8a363b3a3f2c04b1d41071e19f82b282a7054c0e3478b865e1792388c5270f151bf6199871081cb142437e406381ca018a156c03905591f7e1988f9885bb014416e47278a5a1c9a014c38100511f6e0208f5a8fab145c7e047b580b21ed23e3c0411c691e867cf81e08bcb140c2f2478d8a061a9c2f2478b87d6118421e4789864a095c1b7408787361454043477589fe3a5a313c5030c4d1c9e1b380b7025912ce2d084b3077112ae25581248e33049c6ae80d48e2f0d9416a47118a0a0462387c5ed04051bf61f5846108311be622680d2899f034c38e871f0e721e6c26781268def12f458845f38be61b2232dc7390f7e14c2315c4631a15189e03c81188c4b0aec10a440f880e103c27844818a1a0fac24046238b2a16da2dfc5bf0c4606e40d38dbe8c4737340cf8dc48b7f33a467581a119e11396123835904311036258869c873315dc6dd424d88be1a0207ac5ed011d03a600c8f26808f19842af40338ace0e42018c027008e03a4019803117422ed406c85be81d300cc07481bb0372313a074cc0b18bd00ce01980d9006203a42cc80f5049a30ba07ac19f0346313a074c56f09de139477e85b701ea0f5c21b40d9807a188a019c0d900662e8206cc0d9184e308206cc1af0356313a023c047004d018e0fc840d0125011e27784dd008e018c2bd839503ee00f4020841501d203841cc80d881d319246ef847e81c3196c5da8b9d034a2e9206cc4ef008e018c1ca800909ca0362031c04709de139402e839901c22e94315806317690386023805d073213bc27280e100c61bf2070c04700ba0e6427784e50c4e018e07483d7087101763888b9b173a065c5d2404781ce192c023805d0e262ed202ec047020e2e94325862b034a1ad41ca81f7007a2e740048b8b0f7a2ef43128a95135601dc50440478c961c3c1ca81f7007a00240208277041209f4389865b01c21ef437b8c7718da2f6c63f8bff079a02f4031804700ba31c431283d312d11bde0dd8beb180632fc05e8063008e1bdc1dd83d300ba328a37bc4ef09ca1bdc220465b8cb61be2389c3df0b711c3e38783df01d21c4638881af0346307a388cc3503323092387c6270dfb31dc0d98c248c4f06ec31346f998ee069c61a46f7861e0c540dd81a3188609262d2882300b209241dc469599460f04648465b8376068c621462b836206ec5cd4627976a06bc61540e98c92166407446238af607ec0b945fb81e6216a23fc6490ade17e21cac1f71f49009e0138cb5072a11fc1ef8cba88ff2ee40dd8c7a872b11fc6318395177111fe5dc8c7b08fe311c0138cb5037606bc65d8c2d0c9a1b1a12cc57d04b113ae18c8307020e04340478093007a07fa1e8c49d0d0500a6085810d02b2016401240278052009c27284ef088610e2014cbb9004e00a4616844309de13940d5819918c6311c02c80d98f7a10f2013c029185a009c5f7810d0212036463180db07a2015c05c822309d6311a1e8c02717de036463180db005230b422185fb177201541e845fb89de139408681090172089c21b40d98052009c5f7844306320c1c11d81ff01b21586277810709ba0434049808d007e104a053c099087100a65dc8029188e009c5f784430ac207d40cf8c628053110c27784e5005201540534561807a13bc08384dd021a02547ad84128053009c5f7803d02ae110c277810b09ca043401283810872009c5f7810d007a110c26e84ef02163bfc20980d91e51009e221806d0052301c2b08c4700aa0e64013456188fe2ee229fc4c5074d0e6611180550f7a0e62275c19917710f460cc8c4680532ee404c844309de01b427284eb00520004053c059087100a604c844309de139421e84eb00520304031806d07a20894023814f194e306c1bc80a689d7311c23fc1a318f50f4622184ef09ba10641e283cf0796329c65d8c950ae60f4400480270c8638221ecc525024d0eb63f28390873313bc272814f086d0e3e2d687fd09cd082e0cd800283af05544c181858dba269a0aac6e30db6261a0a7c0591ef9048e3bc836e82233b044a841018202044405e80c1176104465c580c517cd04065c78bc701963002054c10700b704240a64031800200c45c78055173a26fc5d04031974200040188bad00b22f2a018cba100660e9404c84ef09ca10e402d8ba10062083c5de820902222ed42cf83a51716037c0808ba912be02a434a8bb90b861862088c00100120c641838f591dfa080a080cba10002002418c83070416080c7ad80338fb62e6a018c00101be2e2c02d8b97020206140888045006600c2054cba90c7a19045dc8bb512be1a52019cb9706f2018c0228319061e3efc235846501521c5c09180330df203ac5c94033806600d45cd8e2b1751048e1d2853f029e15845cd8e2b0d8e044e4af8bb480630de40318109172603ac01880a90e2e1c6437c87910a7e204c40e80fb075904461d2847e8203)) (q (ReplayFast.packedGroup 6 0x3ec7be409b9e2e3c6c779836106ba0d1c186856d067a026c5508a2713ce1cec391813f0e1f275419986fd0e1e2f52788c5ed0b83118c32a409b9e2e3bcc1b08f1b01363c441ae856d02a60b163688ac0830317745ce855e82a7091c79f8dbe81373c6c7798361068e0c342b6833d02f6060450b813f0a4a041430d81d313922f3c199872d1d8e1ce440283d9024a026c16382c50d9e0bfc2e0860902a61f8a788cf1b1e2e3c44123817b0ada1b44779836101323c5c78d835d068e04fc52583d90e761cfc391875b042a086c17b86010d9a3914614805f18a61a745a6846307d63c4a788c0991de60d841a3830d0ada0cf450b83d90e761c8c09f8bcf93920ccc37e8bcf0e1f01b4387475d8eba1d044f34ef390263bcc7774dcd84ca3c2a581cb070d122c0a6a4c3bf1a9130a6123817b1a25062640186c081eb03d40fe4047954a23bc479833d0176091c7888287184a28bc0a680a1020e071c61482af02da37340c4804705b137360c785991f3e019c6e64c25984a3f4e1438fd1831e168c16c4f11954a091c0c68fad0b3237340508f11145d3f0671d82eb166d3ef671d8e3f0376344a779cef3067a0dd26e5cceb1ac6032c6e54fab9f3e2e9c0db8bb69f4b135426c84409b9b33ac6e68dc69f3f2e8c62881bb18c13e6655082eb1cca1a347bec7ef15713d766758cd90182349a7adcceb180237360dd8dcc9eaf344c6df80bd1b053d3e7a78c5080cf019c05c4f4f9862068c5d14f419b7e33ac0d18dc69e7f02844b68a2702f60bac71d4f13875e14a421b4cf1867a3c4a673cce719da06c46784f278b4601540c74ef39de63c6e1378f179e1a15b2789c31f03da0aba77fc38509e13bf637e8ec301a13bd63698b049de7204c777c56d1d9f1b4459b4c2d8a0a0ccc2e485ed0d8230b458f4c2580aa3c42406cfad1e2115b64098b39067a15b45268c25050e0d741ba823b04c609bc5618b8506ae14944f3860d0c061d040bc880d05ae3b0634386ce98c70a1c16a4c258ada29344098b39067a2c24612837506be2b0c62b80a1048e30041758b86984b15b45268b0906a6204c59c823b04c609bc5618c5717372e14306c0a113ce180c612873e8bcf026430982348adb204c09a8b3888a7179c3068611021a1ae45cd403b8ada00ec229481386d62fca165c26503920b2a2f3c5e710250b2e1b38c62825b0b2c17e8215013204b2165c2cb0d9a04b404c821a996f279c5264c5798ae2c225f9ccb717e63b0412b86dd1b763e5c2f58a909d832fcc65b83410a2e047c036812f0dba36ec3ea8f970cea19e42e485eb152224cc4978a4b1d820434548832500da0d3c767878917be036479a4ecf8b921ddc3bc87390e9e0f640f281e70132057c0e082af06160a1c11a82390c963eaa760c34f158238d47de8ea18ea61cfa57fca1313ce2962245caff15f6289c27e848b07ea14942694cab868232aa72ac0d10346085271acac113ce292a0f8c10703e20c7a5f9c25d17e538263138e9715012fce5f98dba98d702641ec4bf398862fca631c6131de930ae1a08c5e97e730ac65b86dd140a0d0462f809718d6318c39687330ea62fca625ca81151229dc03c8c4a97e7040c1a0834f01762b045488ec1038607845f980fe99a309fc1574a3d94261dd451e4c6b864e0c944e14c2b84ba32dc35b8cd1185632dc1a08cd1050e0acc33c86750d6e02ec6354ddf9e92279a6ddc6dd0dc22e0a668ccb706820d3c5ef86dd0be628145b1832718ed33263438cbf8c021b3a65dc2e706dd32de36b8cb58dba2e1a658c5c90d8530e6399875318720792655c517056a047c0fd86ca876f185c01280b5076d329e2268b5a99470abc18f815f0382078264cc30b055d32560e78b9c9923111c0f544cf889a13f42674c8d85ee0852644c5eb1f2d30ae05d8c2a98ff1dd45024c7b9da61bea63bc6a70c4d31c6547877516dd31b602f80d098d70534084871706ca0c7c16c85a3039603a40c74c6786de1e2419389c298c70c9c4df86270eea2a0262fc5e90d91316e193862698af05ec5614c53940a189c5b14c4f875e10ea625c44707121002623c43b104608e2621c0bb185d1f8629686130fc130fe0f08c3982be0ad260dcc1b13f91f8605b87e0985f1c9c0a64c2d90023b1c3134c2b81521f12614c6bb03960c7a613c6d11521279e29289e6984b1d6c10d4c21936e02844e447058e0a1cfa60fc5c90d81306e4498a8a982b284c44989b69827296444989c897c72f8c53241bf80be16ac0df4c0f81760532605c357024d10c60978a2e816b02d42184c0782160a2476540b3842a0bf416740af816602ba601c16b056930066e38fad1c752ffe10a817905a92fee39d874f0dfe2fde0f08bf384fe057c157495d81420d5c4ae4bef9f7a2fae3a9873297c7224c4ea4bdf85e60b9c5834bd593aa189c57d4bcf9392189c5594bcb82d63caa5dece5f0d7e398a0f8c33d03e20aba5dcc67d05652ed62e3855e97630d2c1a68a16975b01b437e4ba982f60b9c71d46eb8dd62e92057c0af00492e96494892d0abd2e86280850513e12e761f685c697370cf47658ed90516157a5cbc23114fa08d25c9c313051208e402b80248ac31374277856108312e3e125825714b12b6e01e8f5894eb0d2c53a4a7d80aa064253ac3491541295e145831e93cf028409349bf93f2189c5ab496d9582) (ReplayFast.packedGroup 6 0x31b206ac17b1b8a10dc22180d500be3de26e2c529059d2ed6189815d08d213145da87290aee193a60dca9300ee281a167c35113ce0b3c39d86930e46306a5dac6490c8615c42d78bb49a07345468181b11a3133a65098077136d0b3e1a889e70e761cf43918769183603ec1674c0783f2011c19a8c07095632ac668818d0b32150c673805f055e0a2c33e84c5169a1b445a74cd182f633446744db5826a07e419a8f351b69176e231843d0c1e157c2ed857d082536d619a81f9180e02ec023806d03e212ac6558351193203446e2800b001202e46da4dc580da011c0f884ab19560d4464c80d10176019404680131b6b062c668c17b1b8206bc6da4c998e3a1ce465b871f0e461c7439c89e7182912ae55083550955301e6108103008e07ec65580a106a229345098c150666070c3968cd101fd20360fc8335193112ae5618a1718260b167a483d883f70b1456141f9826a07e42bf804702e6002c004803d09560aac7e88c6283f302ec2bf804702e6002c00480b9007a1f6c0af8669031602ec0fd827703e220340fc85c91b8520366018cab02f63704406864d180d370e56189c914b2304c6b1c0771ac31ccc69ec75303c933c60658cec99572c245f18a27191b1cb4621c359184b1ce44f34c0782f637140dd8ce8980730840508a4d182a284c1998bcf8e6601dc0e1875303c120366b08dc3019633a2255c0bb06ba0d840c580b906e207ee0f88f5703f6272452c80771b16068c66c41fb83e23d5c0bd81fa88a701dc6b141fb944e02847a041f995862964609873710061f7c5e78ab283e3091c1298a5882a71a3423e8523095502be79680091e55026e411844080b7016c70c8f7f1a51016e64681a703663812023c04702a6026c35b80bb17e602bc02d828703f6053408487171d96309202dc09b008e016c0fc8153188503f62d48b3680b7054c04d8047067a02ec13d85eb1f2e1b0c0a98bf3013619ec59286790cea02ec023827b015e053402d89e308a60c4c0908af5166e0bac552817b11de23cc345880d03e239446f08e4f03021a742d0859501e2181c2518e471c9637c42d580fc88a7026c35b8cf0815f02ec18581fb029a0d941b380ae83f70cf428b8f1b023d02be05d827b0bd60cf436180bb04f617ac7cb86750cf22cdc57a82eb154a05ec05d827b061a23bc479814d02521a2c0f88181015e017c58984691e2d07c67c08edb1ca102be69e8fb51a29011e0a98bf311de23cc023809b0d6e07ec60381c901762cdc0f88cab1806053402d80af046a114c2d441f182a62fcc04d804703f62cdc35b8f4d0a2e3bcc0f84f4d82a6072404d86b7067a02ec02d8ecb055607fc779c5eb0b531b6459a41fb808e054c04d833d01760c2c1b381fa83e30cf42d481f11d030c4c15581fe8b530cf408f40478b52054c6e78bf3154a011c6318af502f63f0273ac62700f20bdc72a45a98616054c04d833d017616a41b281fb829a145c08f82af03f63e5a730c0bd1a41373e12e8247154916a61868dcf013605b40a98bf3154a2bd459a85c702f62cdc2d482eb1cba16cc71d4dcf81360cf42f98153017617ac7cb81ff040605ac5f9808f154a2bd459b8013048e05ec175818b1c7537261af83749b673d341ba4c8d9a0a066c6894153867a054c5edc35f0b13098c1ba41f9867a145c7cb81f9023d0e9e2cf861882a704d40a9416d867a19e42f886c282a7054c137860d074e054c1378371027e3234050835701360cf42f989e70e761cfc39187210eb634ac6d986d9050e026c19e85f3012e08ec35b8a0316c201e431380d105ee085415782b3034605b40f681f50cea2f6c2c44db39706314c30182f709c934ae58286d9160d323655f86d915810e9e1d3815304de183652486d914950e9e0a9809b067a17cc1a9826f047604fc1d380a113ce05ec39d873f0c1a1c8c3ad8a0316c2323431343a7957e1b64740415381360cf41d38a1702a629243018d2b1e96289a695ca17048e0ae40bd848b1c760bac525448b831a3e042cc8d2b1cc206ec73a4153867a02ec2f58c5f06ea3e5c186835d03fe080c513816b011e054c009818a874f3bcc1d385c701360cf409f85f306ea0d1c1ae8aa115f62c144ea80a113ce01e42268704874f041404d833d017617ac04b8c5f06ea3e5c186834706ba07fc1018aa102d60e9c05089e7048e3cac6d987431b9e122c6e44ef385723bcc04d81791c5e06347c08fb51f5a16647b985c71eb602847cc8ac09ee717ac3284ef38136054c2e38e8105d638ec0bd8e8b8db22afa740c5c706a62e0c560817b0c1937567b983748b8f091c12f8abe82a704fc15c833d017617ac04b86c91dce0dd436184d509b20c3433a867903fe080c0ab816b074e023c795801f02a62b0455b8ab305d6090c76d868b1cca375474080c707123a2c2348aaa848719442e382430abd054e15c817b02a515b619986268137026c409856d1de60d7c7674eef836a06e40cf8e4a8137204c04d8eee9efb0ccc7644f1b83ea0aba78bc3b108752f3e231841692bf1b4c4af409b9e2e3bcc1ae809b1c5e05e478d856d067a06347c08fb51f5a062c2cc801300120d741b08f7d068e0c345e74f7d9542289c0508fd4979f04fc32885ed0cae02ec0478bcf1efa3f561238f5a9efb3084050824708d228e4519807900be33625e7ca17179e14943968739024a)))) (q (q (ReplayFast.packedGroup 6 0x4c0e68fcf045f08bc2cf81909b4f2a4403b8a0498e331c45014c3f987e270c03c8a80999f1b5c4f14243984e01dc1218c1a996b309461c4c6d9eba372c05e80c51b1930fe03b8f2e987332d459c4c258dae3b3a5ffc6d715e92fee36b8a6e971f1214278421986b2086452548458eae2ffa409c2b308623c3c33e43ed887a10ec1f68f768f37245448c80248ebb10c466782ae8c4b145c4224431855e15fc15940678eba204c5f98813166e16a44098aa5008e29bc0338f970b92189419f8c5f163e01ec21881c306b202844f3873b0e7e1d3c390875b184a07923aec75d025e019a268c3ed0bf90ffe3cd87a707fe134424745db87d6118c21e860b0bb51d76023881300ce2e3c1ac8bfb0eba30e45f98a2e987304140e18bf3038e2ce413f833117ef1d044f34b8f90262fda312cb8f0c4a2a923aec8130cd21d725fdca6f0dae2a4a3aec067067e011c5f98b39154a29bc198862503860d640348b1f0a2a04bc08f8a2f00da04145fd89e6843302843ae821891131b645484813827e019a3a0c74105fd133e03d85d503c9096e28a862a80cf096c636825b1026019c1a086c50a2627c44448a03008e270c03d86c30b92025c4fc89c904820d642678135136d2226409806706821b0c023825b13861b1428989f100f602ec049885b10ae222431f864b05660a2c1438fcb13aa30e4502868b05d6367a61cc4d909aa168421b48899026019c1a08dd48c4b092c1208a6e84b7189412d88130682019c04b86c30d8a17242898e511b4d18965fb825b808e222412d862510260d0403380970d861b142e485131ca22a3c5408079008e025c5448359099e04d450944cf8142133a12dc04714b2222455f825b00ee204c1a08067012e1b0c55b85c918721dd2444c8130682019c04b86c318be17244448c3f1ca30cbc03b8241038626fc625cbeb03cd30fe444806710260d0436284d909aa1b0c2f185d90b92317c04b804706b230fc39d813515fd30fe0238899113a1e6c62582b308d20a2c2af886d076210da444c8130682317c04b804714b201dc4df872d0e661ce43a9813500ce204c1a086c50d8617240238a59116e22cc26c84d50bc6285c292835b024e026461f82b102be22240f24c3f86160a2c1ba886d0c9610f2409c813187e31b2096c3590eae1d9c0964c3f902627241ac8335140e011c4e183310386019c09a89b7020a279c39d86ff04fe0aca409c813187d391e2e48e3f88c63d926f8c0771bc3070c0f04ddf86a21d5c3b3852d0259371668584131b6b00fc0324c3f80ce011c6da8b39154a29bc198889300ee09040e187330ea630fa6dac33503f604d403383591b6a0acc13f8cb783860cbc08180ff0dfe1cb439d8893196d36d60238c27984e2a4a444c23b1ba9019e033888918db2fcc4f140fd9b7603f25fbcbf315492226444806718da369c0e1824100ee0cbc33d834102062fcc59283590eea1cb439980ff0ea62fda6d3c04719d729bc64cc6dd152131b65528c078dba2b02444c0670fbd1ffe55286d715851f7e5f98ecf167118362e78da685ef1b64501421997060d64301821884871b44502406986621f7c3ff888880cf04d403482f7048619e433a867b066a011c1ac80670c1a1c244f3873b0e461dd46388c038db22dc2384ca030db22812033c3590386090435b80bb18be024c6018c07136e30844f889e700f61cfc390875b01a208540d181991aca35e43848066980f317c1ac81c304821adc1978077137e1cb439987390eae1c843a981e703c2172477384d509b2137476c89e710fa28e46488a33180e309610a819901a1301e04c886d08d210f2601c0bb012609041ae8c07140a27544f8807b1805301e1ae80bb01260d640e1824102060cbc03b8403180e26fc3968757042a309451382bb01fd26fe1978775137d301e050896d05d6289a121c2f70cf219d433d8ab715823a2c4e487750e5a1ce450b835b0a4a0f6404c87330f3a1c843d684ff00ee2b0445b88b3066a011c05d886d18be024c559824319222aac234843b029e0ebc6318ab91f0e2a82121c52515820c341ae8aa11f0e2ae41218c0385d6100e1b88d8a848714a462f8ab3116e22cc43680990476031c20185c91dce136412144038802100c1c483e3155611a440e42f7808e2a4417b86d9151d0bde02389c3066a02ec62f8093008e0cd462f8a8114b2284c1ab89e70e761c8c31382f70e7e1d6c3908079008e29645098357014207c410a8e7502f205ec6c58a6506e2318a5dac6d3140520363698a8e8c4b093c1208a8e884310844f344ab97d60782210c73b0e7e1bfc3ad8624859f02846018241142507e60d88e3e83131cdc0c440698176011c0348277066a20341ba4069826a07e419a8f3500d1086e6758dc7035e36da06acddf112501a60fc8335055e0a2c0ae8047180e02642558cab03e20d440bd8fad017620346da8375059e02e400f806901aa10cc10d40d584fe32ac1a8809919322ed4636817b013210846f08f7900be335c6818ce90b6e165c06a44218132110c21280d301aa33a2167c17b04fe05741a88c990132006402b821b1b8a10846f0867d09761314636817b0da20b3c5254de18aee15c4327421b8c02191431f864310da086c681857d0eb2017c1f084170e4627a45a0856d169d371613f835119322ed463680d50da2292a636cb4f1836) (q (ReplayFast.packedGroup 6 0x37041b7809f013a18543bb87790e961d9c3af81c51eea0a94151868f0d2200dc07781651f1d187e02385b30b521ffc5ff832d0502187a312c18d0a9e150c33f461f82f602ec0a68129068e30cc6e085c38c2a170c727461584221db42e3c7690d9a3dd22e1c17b0c8a39240628d148b531b5c569444180ce3c2c3348dcf008e16cc3ff84411c76315c0bd8bfe88831ffc1ac818d1f5a3e042cc86510b92373c02387ff0b663c2c2f6844115da281c5848b3906560dbc2d487768b6716cc56682ed15e916ce17182e715a511065d08441065a1b043fb88011d8e2f542d4c17b05c60a046e38c4d1c76122c10880fe8883011c4e68ae100f20622033cbdb026a019a18ccedd0549019e033837504de0c621ecc04706ab1b4c57443199e1a086e561835906a9019e3348047061a0d1c1b083710436171c18585c906320fc41aa8ef500ce07f4036895f0313141419981890df9019e05d80d91ed6002c004818b01723d5c033817b05c62a6a1aac5c71586315c5cd8a4c8633011c71c830b840607fc01e8f6a85ef0284526421b808e086c2f6820303fe02247b5421b808e02ec0fd82470436002c004818b01723cfc7a0421b848e02ec7b581fd1e56023c009818b1e7e086a162c01d001e023a15dc03d055d0776581868b0d262dea0eacf490f1502d66cb8d33017a3742033cd8b1cc2371a031c441075e11ea023c06317e6011c3ef8341057618940ee8b370b52018c5f987df05761f54023812f0c4a0d047cb867511e623bc7e5867900ce0434517875d05122bd41a980bb008e1f7c1a08c5f03aa2c7c03688ef11e629bc03382c5013202d41ec803f0e7e08e43908c9116250b16189830b188e192c11742bb8176018c73a41d580260024048409b803e0044046406380c6075403387df06820d7c14386b706ea1724018809a843f14941ad812483bb0a1c3ae41d58fbe018c0338341050e0d7c35b83751f5e137404dc21d18c501961a0867b0a1e1b2a031c7df06823dfc09f806501361b2435e804710160aec02387df0d7a04d41a08f7f027e019404d86c9101617242f7806706be0dd404b8dcb03ba018c0ea81e50eaa3b1c63886d918fe2dc20eac199036636142d98d9880c71f7c04b804700c603646958355043e03140ea8708843f000c0cc81b31c9216cc74341d583aa1b6452482c518e1077602387df0d7a04d41a08f7f027e019404d85130d8a1b2440586750bbe17bc03380971f0e34ac175892f03ba017c22f8b4c83bb34ac1aa82eb126607542af805f0132185c78b8b4c83ab292c5b883d91e921dd204dc047187e02ec049806706be1f7c1a08375012e372c65f809b0b9207540ee85550b8507762fc847f0af636640d98d7883ab3e1c4df87330ea606bc0f2409b808e02ec0498c3f197e019c1af87df06820dd404b86b70d863ebc33a867909aa136426e809b1b3634ac1aa81d51d960c7c10e821f1b0a367430f86cd174a367c0d385951b3107560238c3f0176024c5ec827f055635e40ee81d501fe1cb463886d918a5026e0238c3f0176024c3ef80971b963e1c19789bf17161ccc3a9809b038206bc0f0409b8fbe0d0435b8ed90d86025c18f82ab0fbe19e433a80471b96019c17b8c9501360264058822301a6110c21b804917263f2402183b107350bde30b86151d162e9436c893280cb04fc7bf87df06821af402383190d92202c03282bb80ee0bdc6d340658576336c15d87df06820c6428986c50cea1b242f7806706be0dd409f81351efe011c031875d02ba0c4c3ef8097008e372c03380bb00ca02641138a3d1a7234cc3148a028577011c3ef86bd026a0c641a086c90a261b1440586750b9217bc033835f06ea025c7bf8dcb027e1adc7c38103065e28f404c8ca3057605741898b8b01ae110c1f58415188e0dfc7454b8b8e3e1c8c638877518050aee5c58d2b063e08741aa81c119ae0aec6d84ca3808e04d47bf8dcb0fbe025c09f8f87147a026418c83410d92144c36286750bde019c1af83750176018c3ae815d062601960328c4700223a2a51ec0d10e3a1c7c39c8723147a22261ad83d880cb01940468c47003e3a2a405c8891dd50c66023813f0176024c61f831919b5170e2a6869b1b3e1b342e18d9c8633011c7bf80bb027e024c61f8cbf0fbe0d0404b8dcb026a3e1c19789bf0e661c843a980d701a2110c04c83190d8a135426c877f056610f4411828b19ae3b6c69582c119c90c663ef80471b9630fc033835f06821adc40583130632328a405c7df0cf219d40238c3f1b96019c1af80d701a2110c04c8c470c2e18545d285f91ca23ebc48a880a9f0f27541758a049017135426c84f310161c8406b80d1088602643bf809b07023a2a65fc889151d202e40587330e7e3a5c4ea89b706aa14941ec812501320b0c65f809a9eff019c1af87df068209a41ba423988d216bc1d883e08137026c11c4f7997821afc5dd4e51889a01ec06b47df9ca21f7a7bbc5750ae20ad2728c0671ca209a47b2cf0d1ebb2e1c36c8b849eb70974797469f8aaa153434f4f4d84a62a427a3c25315253cbe1298a6e9e5b1b5c4774f1b8dae23ca728ce51196907360e6806a85933e141644ef38af617da765c6bb1e8d3a2e30a86170abd39d60a6872700cd394603383351b91295e35c8a569bab00f415a4dcb84a6097c547422f845e08d22cfc065011a) (ReplayFast.packedGroup 6 0x27e17e829303c1006e09a801a813b07fc033c03d0aea05d200dc01b1eba3c3400dc09d0036019c0238aed04d20d741ba833708060bc45c34067813a09a400d835d008e019c04f89cd06ea0cdc09489c2813f006c1ae809d04d20dd419b830500ce011c04f824302ca04ac06182108487224c613421184a6032450986fd1e922222033c0470422019a117c5e711110846134835d06ea0c1419b809f05e22a447a6816105ee17242ea812d16c507ee2e4812c82cb1cb439c85e7111233a450982531df9027e0238a5f143e224c1ad872d0e72027a04ec09d1eba027478640ef8aea080204ec047013a08ec13780ef15da2b0c5038a93065605840c4874d0eaa1ce47638e97099604d452682cf181503be04e826f026a08ec02380ef139a272442c8855138630844db8357020a070c0b0832d13ce1cec39f874f0dfe1d6c0f081e3050a0a0c272821500ea01bc2e885cb0c0e05f47c740ef847603bc19981fb02ca309a0f8c1af1b7905960b28892813b006c1ae8047013a07c41088aed1586281c549832b02c2070c0c4874d026a0dd452682cf06060d5c42242118422027402389cd03e2019c0954211826a027410881f1008e04ac0774211813a03bc1788ac103e20d641998505042230544498ec90dfa108470489e7053a01b4544873b0a1a1fe460f862a84231cb439987390ea62bfc0c4c1611be1027600d835d1de1019e4e682f11409006e05d8067003630ba020c0f31f65006e00d8047066e0dcc04e801b06e60cdc0238041139a27544e182e30253094c0b08e111cae3e845de404180360dcc19b8067060a0c04020812914ca094c0b0821105ee17242ea8afb025b184c2e0412980360dcc180830500ce0cdc020812905c60cdc023812b984e090c1ec41298036094c19b8c268083011c05d8a5f04a601dc449872d0e7201046c586850b3e3844004822f1a4206cc0cc8e5d1c76166453e4041808e297c1298acd008204d450f8353013f184c635823480cf32d400d8047066e0dcc033809d95da2c24171840280cf006c19b81f106e6011c03389cd139227544e1835105c6070c626812c80cf04d400d833703e2019c081837301de02740f8809f02520d440c4409f83e2011c095809f0c4a38ea210c32b09fe03cc08b440395da3d1c5498c1b07b305846c586851c210a961a988a080370a9405d814d0e4e006a152c01b038a3d7400d835f06ea098c11d81c504220a941ec42f780ee358444942a5901a05845da880d054a01dc44986bf1ac101060208211808e2b344ea8b0514ca2f8c2e681611ac5010602382e306a9006e00d8cb4806f01047b0401b808e006c5768ac3140e2c2414082e3048e0d44081832b006e08441378a93183605840e1821b9e860782108c135043500de62b8ac306ea30041b082f68037011c01b81f100362b345328aa117c627541968164803700dc00d81f100ce04d410842cd8e621d84150421181de04ac09483510cda0a046138cb7140904a60f886bf025104ae077828103e2320c0958351025a070c613418982f604b46008e3b0422122a094ca5902c2370a01bc037025209bc77a412995420dd4186834706c23bd451389e71e921c3a01bc403025200dc336842103121102092c0fb0a460b347c2812488830dd41b08ac102f625b46004421848e2b0201bc0471536091c0bd803715360dd460083610142287a201c01b025207ec1238e63031309bc7864129808e0b8c1758aea806f09bc1ec401b803600dc334804702522b345328b0917c62754196816104a601dc399873103121d4c3b085cd0f422c142d981c584d23722094c047006e395c00d8669038a3d6c2d9812915da2a4c59c828102c20ca41a4836f1daa0a8a094c0470b6619a42018ccf065a0a040948bfa8807011c2d441c58cd20d7c1ba823b04d2071414082e308062a4c60d8b8502c20ca415187630e421d4c0f286310c5a000c0f58e2507be2d3a201c66906be0dd41348bb5054b071419682e305022034094c1610252224a0e2c04715da27345748a5f00ee17340c4401b806e19a402380bb03e2006c13a85b30c4a38ec62b809f17c62bd43918a750ef2319a04fc04702f62a6c140812a803700dc0f8809f06e2019c09a801a82cb05845e7401b806e011c04e862501de0a0400d8a931586281c1ac8cb680370a040f88669008e04ac0bd8c37186a006c385831f038230cc1ac812d865a0a043b685c70e95006e0bd80bb0036003400a816f011a02e46c28cd1014233a2095c32d14b2304c0b081299f521cc2077c04715da273454d8a1f14be03561ac80d480cf04d4023809d00ce0b8c1a88a9a813f00dc0f8804706ea0d1c1b08625013a019c71d817b153629644e4816100ee38443428402813b32ac5504067808e0b8c4e68a9b143e297c081832f0142070c210403780ce00dc0e480470b6630945768a0716122ce4195825d06920dbc3bc87230c4e2d946e6830b0bda3c2a01bc04700ce18942208669006e011c2d980bb04f6373c0a6809d15da2b0c5038b0918ae2ce4195835906de377c3bb409d808e16cc3ff835917fe1b5c0bd80470b520a0419680bb029a278c616809d1b8204ac096872d0dfa3b242b6806d01e62c7c71f8b24813b05ec61985c2806f011c2d980bb04f6373c0a683470252187c576893512722b0c5038b0918ae2ce419581030502))) (q (q (ReplayFast.packedGroup 6 0x262e4c581af034638324c5ce2703323932227c44f08aa262a629c3371b65313607380e3082d311e7708530987f0cec3614c358676317a619c6db12a11dae297876a8bcb0cac08b405580aa3c0a0f8c1f10bc92fce5f983cd078e399a38ac18d0316150c38a417182de05c40048543032107361378f72816302c40e647a186521e823c6c32f0f1930b62d087ec984f0cbc08c4c25850e0acc610c30105b1307e69381991c792e6e2b98b9a9837138c21c4c15893a0aca605c0a1181502fe63680c3017e031c66e4c1389c613b421e4c03819e03346694c0180260024046495f8b4a157a208c41112bd2ffe69783bf1a612fee1e68e5897e739ac1e08e6e97c739fc1e08e848303157c0e58180940734a469183bf1a49128650184a097b3150c1dc4bd5832a06ac68b4b9382ae2e4a5e5c33d03fe2f2c1014bcf8a2e1b2a5d0cba11f3d2ef66ea8f2a970701545c14bb989c613b421b42bb811e05ac7b682ba80cb17ac0324bb5905211144124ba19f5606d40dc8c7892b329544ac4b9b807e0e825c9c15b03fd2c6e27b84f516352e2e36d8b16970b15ec2fe47298b9200c2242c57d0e5103b624280ec97073f4c7d64b6f9d8e1e2a5b0ce2b073615f415a465392c6194a59acd27034638f2582c5710aea0ac24f3c9e713212c0e2b983a095ff1a2c3498b3093db13ec27b84f513d9274e34589d295cb336c69080cd1a652a3e19e8e8094fb0cbc128878c94eb33746a983fd1a8124a61a08fc90d95204e26a892885170a2c4094a559dde29540d081b71a2929567778d19033a34d2524c51308250a2e144828a8f0f151c3c345e38bc617a41d1428b862e0a2c77f4a3d8a2a104a501ce2b056926c603c89b093cf11144cb4083810600924dfc54b0ab217f24dac4f909f613dc4fb400b8016002405c496d964229cc3c589e492cf1c8c3c540279fb6009a4b1c5790735257e2bc89628be701ec03b89b4836717cc4b3895f033606cc68149678be606ec0d28d0292bf341c0d38e068be7257c2f98197035e340a4afce251c16068c686495b8cc215f433e49599f7a256469481a51a4125660d381a31cb920761dc854f0709202e40e880b14aa094c4b3481d84ba207249ac54f0a8619f2494c4d9086d22861a88f74908b0acc330843188622ee240ec24504a22562406c51b094d202e123823d12b520062108f4905491d5e2ad85490d05085e29288050eae1b3c7c8821685a3051416847ff8fb63e8434284168883137422080308e13143c20286c48c2f061c30b8232863319bc18c42d18036269436c89a6859b0b343848aec859b19b4166422984520b42074c70b01d2157a3f8c47b0efd199e7b581750af61b0a272ce3b09ca384230fced30cce13c230ac2ed05e22cda2f9ce4b033234d2074c0e9003e02e20f8cce7037607c22f2cdb91ba606cc673428f851e0c7a272c1991a410d5672b8fa1090d0a4e6c18cd9034e363a092c3530249086e2878ee684330cac27f8e8c8253040c08289b681a7040c094821b0235006e023801b15d20864149835515da170409a813f008e287c57083370c3e034c5ed8a9a81a70d6c4f380a10bc9006e6dd84e501fa04fc10c83370db2097c00d85f30c2a28145b1832b0c4e113403c87330e42034c09a8dc912d9185610c8337003617cc36c8263140a2d8c560832b0c4e0d643968739026a38d22f2cd5d0c29177e1ac89e689cb2cd409f8219066e280c195801b0be62d84313872d0e72139409a8a4906b6292410c833713ce372455f44e594060cac10c8337003617cc5b086270e5a1ce41318abf06b2279c3ff42cd8cd62b92121ce571f421b0a10cc219027e03f210cc047043213947b280fd0676372c1668d2b05020b8c2f286d9140a369c548832b02c2090c2ef8b708bcb0cec5018a8f065601dc0b0824316de177e2878faf0d8a172433481e51f2a0a8a166c2cd0db228146d38a91065605842ef8c5316c61ccc2e78d3c8bbf1b64499892f06760d7c28986c90bbe17bc36285c903ca1d343aa87391d8e1dd45b884050ce6061c09a8a4b1112026474587f0859b0cec5018b83151e0cac03b82f102c20b345b085e50e661cc43a987610f4207943348cb0859b2a3c0b082f1140601dc195892d12520cec1af85130d92177c36285c90cd207943a887550ec23b1c1518c7104fe10140c382d484870cac07982cd0ee908666e580fd04861b645608a91038604d410c424381fa372c0238a0315d22a3c55f835904861ffe09a8a488fef0cec7a547df86760dd23b6c323064a297a3b1c1c306521bfa3a5c32d0d81018e294806310391cd62be86828e1f15ec2fa431986560c64210470b803a005c05c47098cde2dca37cc3511d751a46140873480830cac2108edd00811a3e2f5830b0d8518a61318ef88c4b1354711461f939a01e457044e589ca2baa30ac24f0df1179e1ec89e28b8f0a5c56945c38cb210a432845c1868617ca2d4c72f0841167e79689368a1b3c6c49d44e58db22ba218cc0f3063112662f4812c891717a424344418b923eba121c0770386090c39d89e68807165c2af43d98dba281217bc5130bd218aa167c5130bd20fac6e242978dba2baa14ac499090d0a4e56986e115d1086e14c8295043504a6194812884870cbc08187230e9e1bfc08a8211852e07820b2c6d316f104ae113827882531cb439980ff0ea6) (ReplayFast.packedGroup 6 0x246a21fc2dd192615d43dd8c3b116231540cf8baa883700cc1d5c3a509da306a1d4c3fb018211621c9c6bb0d6e15ec0fb85fc841b013c21f41c78f7610e2030c03519a500e62fa863b177100ce019803900c2083435b8ba10d5e334420d86bf0c5a11a45c440338a6e018401c8033041a071c63786af0aca16140228ba119a231f431685ad0fa23b946738c10838f1abc2b28585008a1adc0dd81a5036e2e845cf8581178a1afc3168b53169e16b432286e30f9e2efc58c8f15075209a47938b9080c300cc1068cc7192600e435c8311062e0e4c2a1857b0d321a6c65e84a318320b545db8ba100c2330432283a680c300bc028856b0cd2011418b858b07561e3c3cb8ee50e1a0e4403083f107fa02ec5f681f50d0a071c049439380660834663803918f219a435d86b906120c5c0ab82b302ea00442af8bb70b46340a01cc033041a00e463c8cc3198e0e4c62281a3176d0e4e35b857f0d7211aa01cc0390ace12e40db8c6e8073119c2bf85850066011435c86b70b1e321c6378c11007219f424483930f023c543198ce9182e128c02883aa8c6730dc0d38ba68b1f06ec0d28b9f0afe1ae435b8bc508d719f425d8ce888cf32140dd8bc088bb11742c287950fa61abc2d6403388ce00cc1068ba10c8a1b3466044678066083423381bb1742191460a44678d9a32043228ba085bb31bc0dd8baa80671b34106803319820b7463083a71a2a2eda16ec20d19260b7465e80450d761ae435b86330b1e31143dd8c0508ce242c5a98f1d0d7e15fc66144678d6e11ac2338bb7018626b436a89a48b1f083429dc19f176d0b7602286bb0d6e03642bd85f517da0fc401a853b05ba0e4229dc04518f21aac29d8c1885bb01143c08f1505ba3062019c6cd0b1e011435d86b70d5200cc64d85670e26332c06c857b19a217d45fa8c6907e200d431b8f0707211c4e2b386a90b1e011431685ad0f9e3c5416e8c1c80671aa42c7804508522ac43c787951dca1f4c01987130c6e16b42b18aac8e2710a455887950fa61aa42c7804509721c4c2d681a70c5a1602019c0450d761adc06c857b19a217d43ed83f10c6e2f5c0198c549563011421f804b009e2e42556cc09192e013c2b38f388fb7011435d86b701b215ec2fa8efb08be2d4c36a8b4a8e27011435d86b709721c4c62a8bfd009e10fc3c787951dca1f4c2d6862d18ca03642bd85f517ae0fc40194713808a33441d38bf91892013c3168f38874f1aec11283a68b032eec6688ba28973159c2b18d0c883731f40dd8bba85af0c5c159420d87be083416b864d0b710b5e16b85991e9e16640cf81b5186d0b5e2ba80450d761ae418483110d6e055c2af891106ea1b5c46d420d8aea0b5c5cc864719a2117c5d18575008a0c6c18886b707aa1b1c5df8b9f0462083455686d315610b5e3898575008a1aec35c86b702ae19045df86cd178a16542af82d70fe616dc25c867c85af1adc7bc83df122101161dd80450b0215d416b8e2b0c46327c3ed8adb07aa106c60ac6cd177d2e6635d86b70c8e17d220dc3bb05ae38ac3ed8581008a2b6c2ba83d50c46106c64f4adb95b60f141e08c8e95b72ecc1de8baa8fb70eec16b8e2b008a16042ba8623193e2ebc64583cb19420f54274c6cd1959106e1e086cd19350f562c983d485af160402283bb05ae10b42ba8623082614dc27184e9096a1322209c4ed09b6105406c841285af16042ba83bb0b7216dc2c9841b01b22b6c0fa82d707b6195216bc581077616e420d8adb03ea0c242ba85b70b2616542cc804506220c5c6588c9f05ae0dd425d8cbf18a1106e27684db17321f6c20a864708352e6618d84ed0612136c2f684190c9a080a2c0c581008a0eec1848317193a336401b4581808a0eec2c08037085a16041848317182916066558baf077e2eaa022cb99008a100c0ab8d0f192616044af8d159a2a3112695c95f1a53311468dc19f18c134560d18c789a1f01140dd81a718de055c2c0895f186d343664b8cd118a92e660ab8045175616044af8b9f08061a945db404582ae01144af8d0d079a2e7c352c1a5174d19765cf815183422e8a022cd0d07920f341dd8bb3000b15fc2bd856706ee0c4418b8425000a011402c8b99173e2eec5e08b910b0e108c5df85bd042605445e2854185aa1a8a0a8c1510cba0b1c2a08745030500162a183b90946108c212857f0af6159c1bb8bbb17822e445df84b117322f1402686a50cba00141618ba69a1b100c6868bb68807055c2ba84029a1b0eec124cc7906220c5c1248d0383463112351c6b90d45257e35d86b90702257a019c035006533a635c85a30d31339e1df82ac88071aec35c83810805339601e81f50d43036c3504cd18c96334266ccc150859334e1fe839099a31aec35b81f71de5333e2118bbe8d47168425886a299570f1c1e68c8a98a30c6c1888231062e0b546288c37182e31cc64082c7094a32aa65fc2c10d6e1aac57b8cb78dae2c3264fcbc5195e0f0464f4cb1973e30f41e08c3a9957083454f4ca38d6a1aa46434c9d994a324c1e08bb688bb159c2b28c9c875b0fdc2b483ad08b90c3e18a830f05a932563248d0a990707d456d4c7f8b223c82638c25106dd31ae180830318cf1ed416a45a98b520dba62bc1971a2d1c661ab80a10a3e1c624c7cc57131e11144ca4c5788a2112c5a1498b9316343c69b81971a35)) (q (ReplayFast.packedGroup 6 0xb94346812483e321f441785510a920064008801f04d209bc45b80b902ee16dc05081f08837387c707819f1a21104e0a2813f0bf60182201c01b105d0fee35b81070a2e3b4a1eac247117d0f4e143835d05a90eae427890700fa22421d4c45510510e9e00d8397828a20ba1c9c14500c10e464348f8310850e3e1c1837f1f710c7600c80111e52000216ec2631dbd0b5e43f80a111710ab646f838911c90a2e36f86e311ed09262ab85510a92156c1118ba50da624ea111c6df0daa2512106c9130cd6247a0e3c5091f990126293804883730f346a441a784ca3d9a0d0c335038903e62938ed2814f01e475c4061905e011c465405397e6280a022c67b1f1900e636a8b548067112c5b34005800a00e4019803709da0c7418484e309b61adc022839705150116002853f00730c24002842d093a0b5c01b4033800a12fc25d842c800b001422180330072053c02c80f90066100c5d0403980c200cc20180391a52069c0dc8c30807300e4019840300c200140228053192600bc2b483f707221e143cc8ecd0066100c03080050886104c06280cb180a33945f6405380c2069c0dd8c36807300cc2018061000a110c2098157007232f42bd83931a5500e603080050886104c01c81bb072631f201cc0390066100c030815718c231940d3857b12be30c201cc03308060e0403080050886104c35c81570372067c65e8c4505ba00e42d285dc806700cc0298ca5038e0182029c0610066322c01780050886104c02281570aea014c654856907ee0e443c287d70342074c10680a71959083631085d6834300cc03085750d761ae40ab8f590022157c2cc8c3d034631ca053c6bb0d72164c2af86b707f5014e0198403191615d4002844308261aec35c86b702ae03640298be5195a0fe41fd855f0b2a1b34657406180c200cc053406180662ebc00284430826055c0308bb7177615ec1c9895f0cb903e63de8223182501860308381000a011435d86b902ae2edc5df8bab0b3a157c2bf8bc101f2068471b87d11dca0ab45ca41a1976e161c5cf80590f7a2e8207cc6b3174d01860028045176e2eac0308ba301f22e3427387850f3206845c886a5173e088c0a741a18c420ea207cc0050c02110c2098ce51825018611d8ba0800b00cc0028061176e029e2018bae80c30014053803300c232942ba803307be188c1ea84e9195d018600280a708060f4c1244005800a029c0308033199e2eba030c0610066071a030c005014e108c0dd8c80800b169c5d080a7041a160c07c861d000a0e3c77281bb01f2158c0228309062e31bc03081a117b90e3e2c1861d0b7a1f740d381bb071e30da002c0f90ac601145d380050fa216b435986ad0b1e2f02002cbab01f2158c0228ee500c22e3400288b0871f3d440a7420d80662ebc0e3c1bb18e506860fa875d0d0900161e9800481f300cc07c8ca9175e06846528cd1037231620d0ccd118b215ec5cc8647175e067c61e845f0d8d03e60ab840301f232f42bd8cd112be318429d8c4481f3108c18883170342334466583d30d9a03e42588c670d45068618d8311038e068461881a70b0106860d0843e838f3bdc0a740a78066328420181c680731aec35b8b84806700cc01c80a7038f32cc63a81bb1765029e01983a5177200e40198575074a1aec35c830906221adc0ab85930abe029c3218c5d18ea0dd41b6815192061b4447f40a78d76164c27684e30c3210e43dd8227009f310462e819d18e900e601c803308260e9435d84ed0d72138c0ab841b009e15d42c9855f00a6054430c84390f76089c0e380a718c9071e1fb86311235054635b815107ee0fea0a8c64318ca0eac3dd80a79892067c5dd40538d761adc31d85f4809f00e402783f707f2014c65e80d917d9014e053841b0072013c1fb83f900a6186c0198413008a0e4c65e8bf1116233942bf8c09199a117410640538066104c1d284ed09c60b7465e8bf1071e119a027c41b007200cc20983a5008a013c16e8151197a014c6308635038d014e16e8cbd0ad201141d38c45075633940298bec82a3013c0198413074a01140a881c787c22d0a0a8c41b009e029c1d3803308260b743178c49034e2eea053c03308b2106a027c41b0066104c02781c701b20e4c5f680a702a22f22233c03308b30e9427684e3087205463dd8151186210fe0dc8b9e82a3069c0a841c7809e106c0198413074a13b42718659038e10fc053845919ca2f440d38b8c88b32fe40d38b90814f0e9427684e3014d10fe1d284ed09c62fb41c7c03d03ea1a8421c404f8c36106c01c8033074a011427684e3009e071c1c78cbd188a15a4029c05300c10e3e27184ed074a00cc20d81c700720114273838f0f023c5402286b908b231fc2518f6f1945013e01c861b009e106c0198413008a0e4c21f838f18c214ec60287bb18890e3e2c28567071d10fe01984130726106c21f845908ce069c68d446788b22e8c0d08bb688b3311435a8c36809f013c0608806887f0e9427684e3038d0fee49086d1123d0b7635d86b70e1d00e60198413074a1aec35b82dd192615d41fd8039192d0fee16e8c930066323c1d286bb09da138c1fd861b0c4218d464d8c550b261864113843887f70fec20dc3a500662ee21fdc41b0b920b7464985750066323c20986bb06361ae418481570b26157c0088173087e2f8410183fb0c86) (ReplayFast.packedGroup 6 0x131c48f867d041a241c2d58dae83e3022c08980610296022c0898061063a14d42998ed3062206b6184837481f306ac0ca81ad1a31009e0f884270116044c030803b0aae1524008837f003e14d4299814b011e0ab42fe80271da603e403e8079102d03e61bf80f917e20fdc5f041f1884e022c08980610076004400f81510a6a14cc0a5808f102207c4156c26f063507c643485570a920dfc2fe8843004e175403d8bf11da50546089806108da00ea045c11300c2004400f81f111be2134045808f104201e42a8855b06fe12f426184c711fe23ac34c82ad0d12368a045c1f107f621dc0898061007611e4045811300c21cb439c8889013210d2045c11300c200ec0458f8302a110d61c08383133d0fee089813b00c107c61fd81f0863700640008ed306120c6c00281fc884f044c03085330a6a00ec00c8011003e1adc7c18ed3012a0c1c000863f1dcd0fee089814700c10fa67038e11033e341a1d4ce3b033639721c8cd87033636920f8c1f107221b7441d4391822601842638391088e1b7448743918dba247a0f8c01f0022023c089806100761b5c07c81f11052204441f807d1f06205a0f8c11300c200ec0f88853124201dc7c1889683e3044c030803b00f201ec1c840f98a6e2f9c5f4853501f1044e113803b0c2604fc36d83a9107607c41d4801f0022023c36a803b07d2044c1c08019026a02e43bf83fb031222fc4908869110a01e40508d6687f7044c01d83810032007c1d4813501721dfc36a83e90a3a07c41bf83fb1f5e18ec1f084e708d50fee45f892111561c0c44242ad855a236a1f4c1f10db60ea448f844b10750f565da844b08a2241a1d4c145044d0a2e101830d06e908ae19a8f4a8227044c113c6e30db623fa0c9c51d0e05044e01d86450c82154400c81130676089c1ba835d03262562113c6130075044e01d84690225089612981611aed044e01d84710076044c322864107020dfc30980530daa0f5441f41f18076118c0f84223866e07120f8c03b03e202da089c6d5122102de36d86d51295022e426888f0f16237a01dc11304460e041c1803b011610e42938061016e14ec0a2828a816f00ec08983830702022c21c852707d20182045c223022615442ab86190a920e0c1bf8435015a14ec51e83fb0bed00ee2a885570c32044c05b803b10fe088c1bf808b10be013c04c80ad11120ea439d85c11df61c8c5d68944809f022c1c0838306fe1dfc21c84150a4e02141d4403b844615442ab861902260e041c18225084e149c28481c708721724115822700623b4c0278639000a0e041bf8c591846315401d8c30884f089405d8223022601841d483e9827e0a2a112c5570aa2186408983810706089405684390a4e08b636f8060844b1b6441d42238446089436986d9129508964a286d11281088e2ab85510446149c03084d50c320a2c2ab854906be0cec7d785890bf1088e2a885570c32044c1c18381087202b435b8227063a3b4c285822d07f602dc3ef814c822714dc29f842700c2158c11283bb08f6088c1dd855107020dfc2898ed3091a0fa434a8112844b018411286df121508961ef851504920cec2a885570c320d7c2a4801106ea098c11281730365158e03086b7044514fe23781450a2b0a2c030408b87060dfc28a808b082902de1c083830a5a02dc21c453b8aae15241c1837f0136105420b85130bed0ea61c1837f0492144c2e0809b08290a3e14788330896246a16bc2d710650a3e22483a883a30744147450d988e1082227c98f0892113a273c38106fe139c6a883bf09d30f1c6a044e787020dfc74781b91d45138e3ce87c284370d0c1c985eb04361d5a25cc8cf02c2229a258c4fb09ee214a235c8251122241c43c8703115d11762f48f96882713fc3378ed087270d0c2f586c2871f0d0c7b8429b86960dba08fc16104a23842030c061027a0e4c03083450536317c7cb85eb023d07c6289838e80c3216c03081f0823f0d1428b8011003e024408f440388421eac24943a788262f8c69a4393872614321cbc7790f110e4e030813f10b50a6e14d885b003604f4417429b925a018437088f2831f143c0c4c5eb1f5d01861d3829b0476063c49d845d116e0e4c465832b00c209cc1378c35105e227448c818900ee140c7ce429b831e24ec19d845d116e0e4c465832b00c20a6c1d385eb1f5e13cc201811685372274168845d116e070c0c7893b06760e4c465832b020630d41ba8919068e0d743c5869111a9063e22e88b700c2063c7be872d0e720e5c180829a88071cb439c839786ea0d8443e85df072d063e0c7826d04de100a0c7c6bd08ba0e4c2ab85510a920064008855b113a05dc2358077105e09cc0c78ba50bee17344c5446b88ba22dc0e1823b0a0a0e4c465832b00c2046c233c7330ea605840f0445d86be117414dc1450726232c195810f00c21524008882f06ea0cec19b893b113a05dc04d85051efa01dc39b88031ade35b46b5829b03b21b0222ec26704d2100a22cc5eb0e550e4e1488392887f0d1408f441397fe0f1c1e68e7a80c301840f8c8f30dba24ca030c54900220e9c4998145027e04d4209806110fa248c14884c50976242449381f1084623541ae817510b620bc030838106fe3bc444e809b087e01dc14c8d7b19aa0f046be443f90b620bc1c0837f113a026c03b8d9319b60f046ca44238502))))) (q (q (q (ReplayFast.packedGroup 6 0x1a242238dac81730d0405c43b7876e0fca1d4c50b0a9615742f48473082e0f4424342d582b20574235830106820ea416a83e911ae0b8446643a988d60d0421a8f8301760b140ab86dd0752228c466848b82c235e223cc4c70b6d11ae28586c50a9615740ae815709860abc34144598c7a192c119445382b6055c19d81fd000106ae08486b7035510d636e86e11279109e18d80a10e0903d60a280f487d30bbc17488c0876f01dc03c889486c311f415f43478dba1b5c4a343398dba24ba0edc1db11f50b1e11f836e82a703ec0a942bb8de220c2156c513091508c611f878c83bf1b5448041db8db623ba0d6c6e911e900b601681ad055a37ca0d6c2c7057638ea016ce65057637d2000c02d035a00020ecc63b1c3906b618080b982ba055c15740958da62e92016c00106c200b41af886f10d621c41ae887302b2055c11e817b02c23812016c00106be005c00e8361028a02e4082835d068e06b40a4813f03b2025401685df106e1b6c415402d85021cec3b1802c83b3003c00e808d1116206c42382410142114a0d6c00106be22ec36d8195829222ca04ac8d70db6234a016c8a30db62262000c1ad001e056c00b815d003a00b419d83bf063e00c400085c90d920252016c02d04620cd40ec854b0aba19fc0ac8157076e06520ecc339001e00740ed81d9028a02320edc15902ae077c0ed845883b305640ab841b03b20fa40ce8d74883705640ab846a8463056c0ae831f028a109a016c0311db200b411841958836065472181991a5908c619a843502ae056401d85590a96056c4c585f70c7608c40a288151032058411e84599a0a0fa40d18e04886b051440d402d80623b6401685590a9610d42fb89bf08c60ce4007801d017602340ac815708b211ae6bb8d83032e362a22cc15902ae022c0658d211a0a065c689443582b2055c70d8e41032e397a213c00f002e0074083808d000110460ad815d066e2e4c394831e83570d8419d8ed8832b06ac0ca8d1c81eb0cdc007815b02ae007413780f517250fee36b83fa880b219c369885c8807240436988f487f71b844a143f78142099a092c69302490106140804087e7210403d8850858b003c00e808d0b820b121f6c2e305da2342091c6ff0245092e12585a887ab099422c43bf820e1adc1a28ed8876f228c445866d11510eae18082d4805b094c0ac815b04ba091c12f888d110e227c1af802c8753218403b88a2872b31b405f8c0319de03246b34391808e26321c3c047134d0e0e0098009011d093629483af04990e062328d0a86ff145c21f4365871213f424a431d87e61dc218dc51f18150b5e03b8c4b1f890b0623e85310f62124a15fc4ff01e6100a15dc2c3057e3912156cdf5058237ba147c01b1055099e0688ec30231060601f8411074615f4365401180220602131c011125109260088708845b004474542278022176a10dc01107d90836008886c841700441db420780220e1a0fcc0110bb90436008810c83e300447e541d580223f220e3c0110809064600886fa82e700442af4025802200920a8c26b046503e679282d90315020e2a1869881031adc220831e80ff0c4c18282ae80c305840f2404f8022020404140498db61b8c59040278dba2d8a008c0490022018200fc3650fd100461138145026a004400f8263004d007e0248061003e013c36f88b8809f15442ab855b0a9203a40248061003e004403f8443009e0a3a03fc01f027e0124030807f10fe0d5c28e82d7024e1ce43df885f016f13ec298409b86ba1fa200fc01104de0cdc00f80b7027e17ac61a821b028a0aec145402780220cdc7a580270aa20d7c0e48b9680230124030813f002213e427d84b110ca21a461a86ef10bd00460a2804900c20e0c09f801108860124030807f063603e403b809b03d63b0c74b40f98db6219204dc6db128211a4487407f809208b201dc7cb01f20ea40cb81f8804704141ad8bf680230514013837f00220e0409f809b1ea500460248061007600440a283d48033075444440118076009c2a8854907020dfc0c8801100323a9474c85b502a207c41e08d52803300ec00885570a9217f419d80270aa20e0479b88130d89004601d85570a92008c00c8011003e01fc2fc81c704e609a409f83950122081c00184e707560e4203fc1910076009c1c0837f1d4a3adc74c8eb1077e07c40b981c700fe39c20b9c54900460064008801f04ce081c0b9820a83e3241c4488011003e02447998824832300ec01385c903e2193c273819083e300ec2a885490b6d064644889070b9e242a01dc5570a9200ec2fc8049004e0e04106824880770ab40f880110a9205cc00182730092018401d822b0db612e201dc5510032064401d42ad87020dfc1f08049027e004400f809500c207c42ab82ad08fe0c6c18e83838db620ea18ec6db123e01ec1298d8c86371b6c45342ad816e009c1c0820d90263eba05bc049016e01820f8c1450702009c21d8383086e14b402480610aae15442a4855b051e03a413480270aae152432a81c5067617f20e3c0270cad0546139865482270f0c1e78d3e8093009c29b80488117000c01dcbd5183d009e08980610282044c030803b07060dfc01384730a12071c20a85ed028e026a013c11300c200ec045842702a2009c42981f10c8609cc1378829112e01dc261801f0022023c49085490ab6) (q (ReplayFast.packedGroup 6 0x11e2000c021001e04ac00b8001028e00ee0078021025600ea000c00f0002207c12888148077003c0008094804302340078001029204fc07a803a803b003c0ad81570f060002007c01d0ab2152c040800f004217dc13681aa8043003c00e86b700420174054c147051d01761b883731db100863948080801f003c040802100ba178c2a585e9073e130400e827301290176040863f003a09cc13885590a9617f402e80dd0e2102560a581da810302a400e80e301020e04289803b0102007407183810a2602a41734081803a02a4010854b001e0e8c040850f05ce0252040c0a901ce020404ac095032902067d7808081cf003c010854b07460074054823b04d609c4139805d1f2e3b9c0a58097064209ea054c021003a152c007846f0a0e038c68580e9073d008600e815d01ce09c4139811d04fa0ce400e815902ae038c0a183470152240444680210baa36046c4819919c10ce608e801d01ce0b9e139805c84fb00740ae8c4c82971b8c19c411d82ba3e5c00e80e704e609c4135823b189a0474190834104f6051c0a5427b91ba21244468021115a230c3c581c308cd052e1a786e30295077e1768a7c8297231c17681de823b057400e80dd01ce11c477386250c8605640ab81b281cf057400e814b189a02041b8837304fa3eba040c01d01c6047407382e7010104760ad8157023902067cb827b11ea2374446802101021832173c1470039052e0d58095803a052c01dc03b0ab2154c2a5855d012a24da0cac5590aa6152c2ae819482bb0074073801d028e00740ae827104da0a3e13d88f50dbe23ba13dc3f30a9615642a9855d0dc22e920cac19511de1bac49b415d803a038c00e80dd02ba055c0ac855908fe06ca0efc85711321e3448a41ad80fa2fbc3c5415d8ab2152c3f385130c4a18fc2fb40e989820e8a054c34711b9020647a88ef08922372010c88d109201f446e401d81d20074054826900420202054c01d01d2008413480a881d306b4147802101d1007600e815d03be052414741df803a06b6010803a82bb00740ae4195832a1bb40d6419592021bcc4a1415d804206aa074c1490355007600e826f004202361a38081120101760ef859e803b09d409f801c80771b5436f8942803b008413a8373032a0dc402e85590aa6003c00e808d0076101430c80e91db20574454894300ee180c5fa415d807609ec02e40e98042152c2ac803b001e0074046805d0aa6157408480e902ba09ee13d82bb8daa006a01dc27506e60dc40ac8157007609d4007801d011a0dc41b9827d00ba0aec325863f182604d438542bb82b218ac1db8bd105ce065c5ee427d89b6137476c427b829209d20cac8bd0daa06520aec8bd1152219c441807701422f1a054c347120102061a386d111f50176010805d068e207a02ec021107a1b540a4882a8077017476c402180760084285815902ae02042098ee6810300ec04082ba804300ec04086b7004202a4208827b06ce3b62040c6b707a1008601d815b02ba020401d86b701523b6401084108077005c0078157003a0dcc1a18341068a207c13e8815011a206c40782ed02c235e403e882707521b8c415402186ce09d401085eb00750aee00b88370576207a208c017105605640ab814d08223e5c209c6490365104600b86df1061077e37181de8807016419f43fb84ca29e21f6c345179d0f562b8856f090d054e1a98152877f03cc20941b9879206e205fc099017d0cfe0028f62808b0d0402242e7800a2f3210bc359042d034e19780d285ab1adc63d40b386a202ca14ac33f0eb9086e294821a80230834008409f85ea027a105c553041509e603d8c9082570d0c09541ab87f6100a095c5eb172504761a1820481730d0c1ea402182b6055c1a185eb0409005e05c80bb0d6e005c1a180211db202a41f68410812301e42134021817600841b88453027e0b12010c017068602e405d815b02ae00842f5820500773e5c16240178176003c00e8017011a0efc01d8371000100ee05d800f003a005c048808d023a317c05c802187e602ec14740178176154c2a5815902ae06ac28982d505ce0fac17b8017082a117c39382790075005e0d5851305ce14b405d80b905aa02a435b83eb09e2152c007801708120a5460640178356144c05d80b905aa02a417382f70a5a1adc1f584f10aa6152c0ac8017004215740ab841b070a13341dc86810f9204ac01dc5b50075106e1f585590aa6152c00784810e4e0e8430c8f1285cf02e405d841b05ab0fb422941ab81761adc2ac854b05aa0b9c19d81ab06e23b6426e8faf0bf2192c134870b0201106e1bf814c87e71b8c36f88f485cf0fcc16a80b901761adc13a837f029a04241b38ed906820edc17386e311b90b9e05d827d089605640ae81570e2e06cc173864d1b2d0fce16a823b0172003c00b8021003a011c44c879b118e01ec1f6837f11de215c3c587330ea60ca40b082ed03c20bec3c643ed82b6057419d808186e202021f4c32b0c4d0f461b884411db10b9e1f688c305ce230216ac00105aa0fa428b83d087d3000416a843f07a30edc20d42d584ba094c44640b982820b540a488fb01721b6447a40b982923e0c05d82c501720ea41db82d50a96157442488fb11860f4434188e101e619bc6b943d185aa02ec16280b9075223747c183b711f6154c2ae846d098212dc34c88d911ce) (ReplayFast.packedGroup 6 0x19ac56843b7935e19c44ba437d9aa206e42748e8e86f317c434143518bd60fea18cc4f509ee28da16ac6db13710b4e338866b14410b3636a86df14a1059636a86db135d02fe36a86db14a502c61ff87c0814f1b5436f89ac805b035400c833b014e09240e282b101aa170418c80a705120b5434e801904de17ac19d8375061a080c1c1818b017e00b40588af8817f1b6c1a840b1805a2a7c0488a24814f035400c833b17b60ac414480d50b820c640b2851d05a6029c166837c814f170429780a7017e05cc0584319826a006216ac6db14010a2609f801884171b6c36f8b7e817f1b7c5ae40b18dbe2aea053c0a705aa2de200cc0d5076e142c1f68f83003217a422e848708e61584293862b01ba36d476b401981aa0edc1f68f83080a024c28582b108da0fcc26384c3016208ec05f8413163a29b44f08019145902c61bc84350836109c0588ee706821b745b68ae7169203cc18c40b188360de421384110b9217644b180b10dba2db45738b49088e39e2058c42718b61ccc3a9841103ca057c1a082b50076104421f80b1084e316c399875303ca057c02182af0512082a21fc427035a1b7455e443586f22c74588844700be3372213c6dd1401106e36e8b5e882b36a43668dac8827095c208c6dd15190fb61f684110dc20fb2208c6dd16fd10160a083b687db0fb45974401802a0ee21f9c137076d0fb636c8b30876f0edc59686dd16f50f4675085de867f10ec38d864e81bb0fac78780dc84670cfc11943b78dc60ea21d8c4f7071214c4271840087531b6c59842118e9e0c8c1a581c304221d8a0b4c16702d20d1a1d1c0990fe90e762f885e100390df655d89ff16ba0244522437795fe2bca1a8c24715790b36123825f15750356166814901aa2ccc36e8b8085cb0cac08c42cd81aa0aee1668b7c8123112c048422f8a3e196c18d40d581aa052436b82e481ab1b5c15880d506ee0aec36a8351151604fc4fe88930e5a1ce4134835f038a0c1409a822f14850d4611182bb85760ac21a3c34706a1059636f89fe81ab0df40b280d506ed089e4e98a0081ab0ac436a8ab9026a290c1138a8b027e03544fe4227866e17b4137813f06ea27f41868203044e177a0b2c6d502c90e4660583879e923f121bec377026a04fc15886d515722d6c4fe8a4306f732342b6437986f201ec03c89c086f329fc03b89ee86ef1b5459640a788aa329a003c0a7000d0d9e05386f486a3029c3b94347814e1c02113c2270e750ce60728f8b1df5079e03d81c30482079a18cc4471ae10b9e76286fc85cb1b4459842dd8502228216ac45508962d72169c6df14890b3636d86d517010b1628b8188856f17240d642b18562260436e89a2856305244d086db134507a62e482b102be07a2044c5eb0a5a1adc0848e290a260bdc1f5846314923c3c2be849f0112025400883a107621f2213dc3930bd605b433a8095002216bc327424984de3d2a0f8c3430b820e6c4b1857d0d85052e2be839a814f07c405384fb06f60df4166851d02061dc43d2814b0e6e092413d82b7186a24741bb82c4859b1b6c05342c58f1622940c483930a1e19a42478924856f029c36d86df127d09ee13d86d5014d09ee05386db1291092605386e3014e1b6c47e414b83e2029c27d810306fa0dec28e84d2814f029c49880a70492051405381f1105a052c28289391262140c48b8c350db224aa0a5c0a704f60dec1be80a703e2040c15b87710e5a011c464832b023201b41f489171d2e226c26987430bbe22d40a5801a856f029c292827a851f1714773427d85020b9418c427b826a21ea124c6dd11e107c612481f104f61b6c09f88fc84f71b8c124c1f1014e04fc47880a70dba24c2106c2b7096907c605388590db6218a0c0c3450a2e06041bf40a78292029c1068105014e09ec0f884ff049223f213dc0a70292130c4714249897a029c474837d06f20dec290868905a5029e36e80a6810f1f541a2808683f3148c0fc40a7814e247412484c70986098c36b894884c70fac23985090bd20bdc524848704a300fc3c942498dc224fa118c34b0461086e1ce839b00122f6209dc39b12c615f424340a784921b742638881121a04ec41c8447014e086a124c5250dba1b5c128810504920ddc1be837b09fa1dc439687a5091e19a449f89491f061f54452878b10c5094626186dd1249093e2e4866907d909260a0824f04921bc40a38838849f1bc44314249889a029a116c66f057d089e3918bac843704c4431420d826e21d2053c37706f6316c28180a683f303ec25487b30e860a920f8c1410292212a0edc3351e3d075665a86e3196a1b5436d8b3e838f1b9c1c341ab808e260a0cac047135106462cb843a82470d3c0e18325024505ce03c8c0b0142093c382415d86a205ec123821482b711843db415980ae1e8a0abc2cd15d62dc43388b86829717b416e412b87222b7208ec6df0da62d3a027c52708c21ee2000c001009d00460008010821b000413140f58002187a074c0010491039e000822c81bb000411340a98002086a04ac0010419023600082d4810300040fc405d8002043202dc00103e100ee00081d4804b00040e340218002064200ec00102e5005e0008024801f3d543624001801e000421a400f8042003c00e813f028a0b12007c0010042005c054881e8003003c0ac81570002016c01d85530a96))) (q (q (ReplayFast.packedGroup 6 0x12c20bec17d02fe0d1a1dfc2190f560efa271ca6f00fa278a116c47d0459137e57580f316e1136e29e849d090d135e7a48c0a899b094c5f580608983097465d44b98ce20afa25bc525033d0e5e03082ed0e9e0e5a25ac9631c661962092c2810249054613583410d8a3b9c33c867500ba016c32b859902a112c621082ed0d4d12ae0e182e0895319a43d0430b80fa12ac3c542e18a0601f4069878c824708fc1708281024507ce547830a80ff07cc03f449f932e2d64542877513e912564bc807714c5124e5438e971331123636d8a3a858f0c941a582c689031b6c577447f8daa282a23dc44b045d11e611e8de0873f1b541cf446f8db62bc2074c1cf01d10a8617e82a088d7027c3b1425584aa0182233caff0d122bda014c26b015a184c21d8e170052054222fc9951d2e2a0a22ac6db0dbe2d9a227c5790afa30fa21ec25300c110d636d895688671b6c50a442f8dc61b6c53944298db61b7c54a441b8daa1b6c54c44038db625921fdc94d00f626ea1f7c6db147d0ed60b08a14875f1b7c50541758db605d21cfc6db14190e3619d81c4836b1b6c0da438b8db61b5436f8b8886f31e2c2228c4686a31b6c55a431f8db61b7c562416b8db605aa16bc6db13e90b3636d8a84858327cc37789f485573eec114428b888a14c213dc16d0cea093623880950ca908a63c5807d1895081e2228434840b01ec4d8420388d209ea0e6c51b0399076e1ae81da83df106c78541ed86860d42016c017005900a6014840281bf02ec06f41cd89ea0b020e5c32f05ad067e1ad83af0a521ce440281270132313c26f86011d8212d20cbc34100761b120bbc38d07160d1a003ceed000d04761f1843c81630254312408f8db62792045c177007a0dfa00bc0b1011609bc19b811d06ea04fc18680170b8217ac1c9816d179619d404a84bf011d04760588337011609bc00b80ef86ea0c343474017802e0592045c01700d71b7c36d89aa802f02c4314801680c71b6c4e54017897e01ac03180170b8203bc2f684631e22183c2e187bb0b6e15d4045845100731b6c01c40ef816201ac03183370b723d2c7d6895880d7005c1268063002e02c403585ed08c63c4430786590b6e15d4629406b80c6005c2e080b1066e01ac2dc81351e960b3422980a10b7d02be0c68f810b321942031c4bf016209bc11d80170b8204d408e82cd00d6114402f8718802f02c409f833700c63d2c09a8453032e12fc00b80af033e03ba00bc0170162065c25f833700c63d2c229808f01df1b6c01c805f01dd067e19b85eb0515023e0c48393039a3e942b8808e832f02c409f81350db605d436f8ac5048e119a0bac6df149d05ae36a8ac880d701ac22a40ef8daa2b246148b0c81c3195c32a843b0ade0ebc047c3b30b6d018e058826f08be02c4137813500c6002c294823b066e0dc409f846b0d6e110404781b31f5a053c1148b8309760de425a408f8d6e07dc0f6808f0ccd018e1fd80b1026a09bc2978063097e11ea031c0b104de005c297806304760cdc21d83b306e211ac27684ef09b23b9c0f7800f0739005e25f80b1002e038409a816b0b2616dc077813f015d05ae058801701c2037c21784290a5205ac30786590bd6020435c848309e214bc09f84bb0a3105ae058801701c20cdc7a587fb0852113c0cf40e1802e02c409a800b0f7609bc2198429066e12fc22785b91e620e7c1be819701c204741b8800503ee07b40ba808f85561b0a00bc16b0b26005c06f80b1066e14a41ba813f061a0c440e586410c76314c1018575007a0254047848307de13c418f85b6839705ac2c98f31097e16c20b5c0b1066e005c7a5801708a62562076c0791b4101ae37286ef158d005e058826f1e623b8c1fd801703ea0e0c3de81b2802f0fec058826f1e763cc409a81cb04760cdc297806b040a07dc2358ee70d86143c34180ed02d6005c1da84bf0fe10816058826f1e623b8c79d81cb066e081410381b2839702c4137823b066e072c0f78529026a18641d9859b027e11ac77384d7096911ae166846b0dca1bbc5058ac701222da2235c4670dd22834564809116d5119e5b38ac50122282222fc4bf0b71115656486e91589037e01880df0b9213aa224c66f148103be2b780ee8187374472d80c31a6500ce36d8032863f0ebc3bf41b58dbe282204ec09d0405067e0cf8b35036a112208ec52f023a1b545a9419b8006066c69981991c91066e0d78c56832f000c0cd81b1032e394a0cdce8703363922155c2ab063d114e7178fad1f023ed43f74449833a345a1fdc13f016314bc0eb852f016217040ea40b1889210fc04b86e3051e0e3c0b683930cea025400883b3102611a402484f30cd217ac7cb8b8b0db6112c1fd8b2907121474058853088931b8c21f828f071e143c2f58f970092112c36d8ad713ca2ca428e8434887f14bc0ea443589f61432213c5bb0e95106e37186d50dbe2cf2147c6e304671b6c36f8b3a83ff112c62341a780ba09940e4833d034e07fc5e58651070605ac119410d8a260432046c28f0119104e27d84f513bd1046216820086f30d0c26b84830d8a0de4773440587d6118c21b43fb964201e44f243b792e20edc4ce410b82162e3a020c2e10081067e6998e49033e396a05ecdad1aae02f46ec43f3817a36aa169c2d3147d00ce22a803287db0fb456b8b3f0ce22ca21f6cb2b15b2) (ReplayFast.packedGroup 6 0x73c09f89b50daa26644fb8c0b1e92124a0e7c145002e147c09f80970db6127c26b89968247051400b813f186a147c1cf841b07220592053c145002e029c0e7813f024613ec160412382460b020e7c6df1329048e28f8c0b0e761c8c36f845e814f005c28f813f0246029c6058a970e761c8c7e283af0dd211fa091c335035a073c36481c30482048c0da42c78db61b54586428b8daa1b6c5bb427f833e007c2468175186a02fa0cfc6e307521b8c163827f051e08cc25d80490a5e0b240cf81d504f60ba20cfcb1b00920ba428f84710db625b43968723033e1f041458b1685d3005c17442c980920b2409e82e9885e064c0aa42c9827a00b2163c6e3003e0aae36d8a3084ff09fc14742a988a208ba13fcc2b087d09c62318ed684ab13ec27a89fa847b14a42328fb08467084436d8a9c843311141d84211803e087c114816b027e147c19a831f028a025c61a821906a21b6c4b7844b0a621efc3e087390e460844124802d054a2a8a114c6db1431087e36d86e31551086627d84f5138d07fe1fa876e803f007c371813503fd08464e58fc514b5083e7708fc483ff1b6c554401f803e1b8c09a80f0839b1b6c53041778db6273a085c6df090103c636d8ad680cb1b542374043856a010c24e8484803f04cc00f405188ce0dda00fc6e3026a08cc0aa820f09f6040c297851d06b207fc00b833d005a007c0ea86db0726042c03288f90cd20124594844b08fa02dc0e687bf0f8203c440287ad0ee21c8c3d386cf0ffa20341f383e50c4e123c303805105ea197c0bb401f8d0e007c23341ff8a3a083c27d852f03aa10bc1a0810b1f8a07fc024420f826a04bc04741eb8d12275a0efc6890d2625f20e7c34118be01aa0d6c3410b82317c21440e9848203a20b4c4510a61054622881ea824717240e5411985d22b2a085cc5f051d03a60e181ca814714941ab81c306521e2c3968739100a03fc444827f050a0a0c16c86870d9e181c302820f0145038e7d08e030ca102a66ed8958810b0a040bd82a501f60b22022c25517d6046201dc161142500a65098161143d009e01382f30bd601140a28029004e09ec1794029804e0bcc2f5803b017207b401e8471005100ee01d802705e60176287838e807704f4099808500762cdc56989e3163e2c9433780f300ba01b41df8219165a1cb439887a906ca2c4c1798477096d0176013813d0076278c5698b2501e62cdc337861506560bcc13885eb0402057c15487651d8e017201dc34f027a00ec4f88ae1156613ac5ab4085945e021451c405d827a017401d84e713e1021610f8a1e80bb2c94569842113c5011604285130701009e179805d0682317c0138a81028a06b45374027828a04cc01380a9154a011457a8b37145e1a2c58f852506a60174179813d13c61e2c3968739100a222436780990c0202962388625014902a6013804515ea2cdc517868b163e04f44f1832f038614941a9805d06820bcc3c5872d0e72201423888890d9e0264300820f0c4a0aaa022c027145e2cdc58f813d13c6138c02e8045164a0cbc179835b0a4a0d043c5872d0e661ce44028753111202640548aa504d60d8c0e740a98e72222404c835b0a4a1eb4082805d05e6070c07f847103d219e433a8095087602a41d28b2d0d1211f425340a588e202b40a8405d828a33ac0a285c7028a04cc085805d014a28bc57a8b370846084202ec0a502160bcc07185e908ea03a4135805c81d3029409e81290dba2c1c0918ac081c713b40d68b631472108c25d8b5a814b04cc179810b014a038c59b8ac104d6077c5b185e908ea017628784870caa19dc339805c81c71b740528aa502160d8c179826b015a3efc30b830501d102961ec810305e60ca40528b37047e12ac5b182f700da04543bc82bd058d029630a810b07b21b7411e8359145e038c052416786060eaa071c2f308ea17a428782f71dae038c3e381611c2102960b48b1e8147070c1948229061622242e98167014a028c1a341698a4a23b40e18103065212c43968739100a03fc44482850506029405184df0d9e181c302820f02d20c2a26fc68904210f6609e85e6821705142e3813d02162cdc59283d913c5042e194834f0dba28145b884df09fe17943918779057a31c2013c1ad004d0006294810b000113b657a81ad15f513a64b4869f0bf10f6633780f308423b747d342f3828a03f2108c4bb16590456391821102290af61b5861505e62baa086c5ef0219022e1a285171f36022a01dc0fd035a087c13884710bd60e4c32a860f0c1600ec14b427b8bd609c413d8392843f03f40d683d90266087c1c7850f069a1b7456084eb16e108d67e387ec84630d3c53e41ad993206b427483d9069a2f7c53e41e984fe0bf41a081e90d85087e36e8a4a835b03f40d683d903be3264099834f06c609ac36e8aeb14960d04292878b0e5a1ce440288890132073e7b48c630d0e061c3678601046a073c01d8f8c83bf32641ec834f03bd06b66038c99035a0f6427681c3064e0d2c11882e9020604cc3c58a4b0e5a1ce407f82bd043d13b636e8b06835b03f41ec84ab193206b4274c6dd09d106b60e1823f0f1606b436e872d0b921ce410b88890c020264575834108e2189477344ab89563262275c24502fd12ae1a5823f095513a60998a4a87b304f41ec44e795c210845ab44b1827a1e2c4f1417f864e)) (q (ReplayFast.packedGroup 6 0x144c1678463067e3b5a01cc0010a5e30ba016c06300720004042842f005a0e4c2f5838f0cd23e5c28786e3043d021604f800100c60554024807b08960ca40e980390522058412980850faa3e5c04586690b92000c030864b0c8e1d443aa874f1c321d84383877904f2035c0dd846905462e2c17c80ac810b000403181550092112c04280010222055204fc00100c6055401c845d010a3f1439887610e661d4c3908077055a19a4194816104a61e84176809f054e03cc1cd84c502a22e2a031c063071a00e20b2c0010805038e0008c328147000436d8996807314bc01c81d4811f01dc11240398002023c016841b02c2059412980390516018c1348291027e0e7c079861301c63772047c039051600040b2806304d204fc1cf808f06ca1084116841b0e6601dc05182530ea6112c03081fb16d500e621f813f007210fc047c62900c500e601c80010976035201cc39f05ea13ec20d8e970e461f040b484c50071018e3718001011e00b40318193072617ac1c786691f2e143c10fc6db13ca0d841cd419380c610fa051c51b033d023e031821f00c610bc29781d50146023c22e804903261b6c371812f1461037616780dc811f028c031842f010a01dc0e18241065213ec74b872d0e720c6c081808f0092112c17480990db61b8c37c8a310fea2bda047c085020610bc0e183290a5e075400086db0dc61be45188af7059e1fd2042c6e3011d018e148808500c60816137824d061a0d4a031c13f00c507a622581118a3a067a031c11100c6044409a82290a3e028c15481e906a2112c0cf41e98db6296a0b5c0031af219340dd8d7e8223021419d8291022203be13780ee822304fc00082a90126021419d82910486028c0b58135022208140f482471aed05ae05182a9010a0cec1488243022204d40b541eb83d6089a0b5c23b06f1044608882d703261b6c4e2411186361cec391800109f60b9436d8110812302440b584f705ad0de60008093040a07a46bc82f1137228ec0c88a1482d7024423d82d681230b2404882cc810b05ac09a80a3017e0c6c39d8723010a106c7e2813f073d0216000833704de00b47a58085058d0aa609f82a882d3146c0b4431d9c8e1b02154cc3501460e7c0b582a9026a02fa154c31b0e761c8c210828b09f6131415480388147028c09a820780020552051c0010a5e075c09f800105ea0c741bc82bf01460ac428e83910db6265c4a8899d040e10844c8872d08d212da1c8c00105ea0c741bc82bf014612ec15840a3827e028a15fc0010869028e19d8001057e028c36d8951133a20044be40a386ba3d2c13780a2857f063c15f437980021b6c4b742bf80020d5c1bc86db12ca25f40e18329057d0de61ae80a3820a000436d8997106a25440518964863b000417a852f186a075a17ac00102c90ba676282e4857f0414174429b8a3e067a126c33704de0dd20e7c1cf05e902b619182ed04ba0dba055c32305da0a6a052c6df0499011636d8a28804b0cac03e85cf008900060a286e30a5e03f40ea80250752029428986b705ee0fac0558000814b009429781d501fa0afc07880a7015a184c05242bf8db600941d484bb0a3a04f44f28049004a0ea41cd8207097e2e2a012c52f004a09ee0a280fc849b1b6c585421186063082042c2e3010907a636d83b4804b0514012419183860c2a06dc6d513b102161ab8084804b1b8c21f80251856025c09e89ed0a360e6c047847d01b609ec21740db8206025c1cd8c2b00920d04197807d0f161ccc3918ec70ea61f0429880db0d8a135426c8f9304220d640e181e905fd036e3c587310f521cb408186690639009637182bf098a10fc15f850f071e10bc09e808f0a362e2c1bc804908ea143c1c7842f06f201242f484870ce619dc62f830505ee093404a8b9d01b6193c0c8802486f313ec1bc42bf887e04f41c885130bd2121c334839b011e11f415f4391887e04f41cd847d011e0e4421783930cd20afe15f80f0872304f40478103073611f402484130a361b6c56b80f307223aba1cdc6db16510e4639687310e461ea43e084911e1214c21b2c47d09710c4e079866f06c906fe0b081be839f02ec0e741f3862607ca185c32f06150e1e28784da87030dac30a423d8946119a046c4e1011905ce226817281fb0a3c07e40178946005a108c291042102ae055823c86ef08cc54d40a78522029a106c52904190d4e1a1868e811b1364046400f8d72003a1a3cc35089e0e6a17ac3fb13a10bce178816104a61e82150c2a103c106fe12982f1037d0b3e23182ce85d30a043a082a4823f0bb408f41119e020442069c1c301a507ae34981ea85670f4c04d812305650b261c3895c832f145c7cb85d9032d0b061a081c4840b08142f98a1084ff125c207420f960a16da0e7c079092904362a185450219067e10780b68247168c3f640a7833e073c0918017033e08cc00f80a7027e051461a82b10a3a09fc605873b0e460b047e286db15190b064e0819313dd09fe36d8a46839f05140164123802e082a053c14501a9005e0cf80a7028a007c1198017024613dc09f86db039e09fc23d896484ff0fc428f84f703261e2c39187c1097e279c29841cf839e2542091c123028a13dc09f851d0db6255c50a89b90f161c8c3e08169097e28d20e7c1931389048e0a28016814f09fc28f819f0466029c0a280170246) (ReplayFast.packedGroup 6 0x75206dc0db143a19ac51140db8cda1122010c1410041035e6908e5b0196362a052c0c51b8d022e0008a6f02c22b4a014c0010051021e000876c80a700045378253130500860ea802100360a2425f84bb0faa3f1c79b40458002036c589402183aa011400d8289097e12ec02481070d6e145c1a2808b010e1f547cb84ad1f8e016c01084830cca0294029821d0365014e06b80530816184c20f820d01c10296053880b04ea02946908bfb01ad036e00086dd1699029e00082bd166e0bc456940538002014c1d382bd1e5e029a06bc001162629dc08f8adc818f030c06380cf19d9029e000897313060bbc4d340458002011400b40a58002397470c8de3057a0a645694049827e050402440a385a6294a024c0db03a9007e00080d6803704fc000801f003605040518090803f006c35e86b7025e0dfc00f8049050e0a52024c00100360504097804705220124052401f803605040238291003e041c3e28049014d006e0a0801a81c7038c36b86d31675038e5c486e1167d02de36c86dd1679027e29384f08037000400d8aeb0dba027a00dc13f00361af40ea4069865a14042ea806905fa109a00dc12f000202fc00d85b3016e1b745258125160d006e00080db01160d14290801f01ce0d3c071801b0dba292c54880e90a2201b4000838104ae1e243bc874f0ebe05841cb824f0f4103a625180010702184c12b87890eee1df439c8749120a02640b080e9037a05e416f82350fa903a600080c500be000c2348b4c81cf000406d801f130628bc000801b166e039c000861314de0d14288806d0faa3e5c33b86730b92176400e843d030e1d343a887390e8e22240df80991626116478b40e786c60d1428b87d51f2e3f1c25685770042007433282d881b7000428b80db01ae038e000818481b700044c180d7871e006a05fc001187102de0008af5166e108c517401f8282007a048c0010329007e00f813f012202c4059c04703ad02c60008296808f000402340a7800226a4052c0971335028e0e380010355027e09f8ad2812300044c1804715a5012602480858002011c4aa89a702a625ea024c00115d62b340a98a1e803f04bc02486d7003d01260a0813f00910096000802480d700040ee404980023b3c00fc141000202140358049003e2b0c5d8845d1f2e322455985c914b201ec12b8396810b0004035814112d501ae0a08001003e0d2c03589a9010a2932035c001003e01ac36e8a4b069602164ae87390eee02b2035c049003e0a44644808b000225841b58275023d0196000801b12d501260a0801f0002011601c86e1134900e6000801a803f04fc00f402582c2299200fc025003d00ce3a7846a804b00040a08b3908ba005a00fc001028228bc59c8b1f13062a942ef85170e761d3c00b8f97071e1724537832903cd005e000801b1305000600080170072007a000c12f0dc6000200fc6e3004a007c000c001002e0aaa000c001002e0a3a000c001008a112c00b80250a5e07540358c2b0091000603280851856011400b80250002012427b8033085e0e4c2f5838f02da19d47cb84dd045e069c11940338dc601940198f970b9202146158097030201140cb8017009201ec28f839b043208e45c54085804a005c035c6e301e1019600b843e808b005c103403380021dac00bc033002e03a2019c51f008a019404b8017004a0004035813f036a024421481ad0c5200cc22a823302e60212048c017008a0194000806b027e06d428f86b7066a00947e2872d0e720c6c119844104a6024422180330a26043436486c50b9219d40e580e703820bec0ed8127014a0264152841d0415024600b800100d604fc14d81b4810b09541174065802e0e2a022c017004a042a00bc065186a005c0428097004a068400f8319027e029c28d8233057e123422582d50206067c05b87c1086601e41c985eb04de19a41158045015e0fbc123817b08fa0ffc0ff8e40810b01941028017004a04d45078085027e26ca042c065026a005c0128c35143607a400b8025000204d44a9401780ca30d40428097034204fc4f680250466029c19d8001002e02440b683930bd60e3c137867506ea0c345e5822f088602c2048c9ed0122090423d82cc802f02140d08065004a005c04b852f013e080c264409f810a01940d0813f01c630d40518025002e029c00081650f161cb439c82a5013e1b6c4be409f86760a1c1594085810a019461a8025013e088c1c7823309e608bc22586db15c5027e09f809f010a019401281771f8a1cb439c831b071a08ca04fc0250399021600080250db625d2032c02500ca02140d0801f017d021604282f5004a019419a81c504660c6c39e87690e7e1d6c05080a7083609bc11582c701f6091c0bd86930165021617a802500ca0cd40e2823306361cfc3ad80a106ae029c12081c3059208540bc813f07a6057406d4065804a0192016c6131d7a02644444025805a14bc07e813f004a00b40da402581ae13ec042833b013e00b40888455004a18a4214402587d21cc43b087330ea601e4195825302c2009421e81e10b920bf47d78c3f0a1e19a417982a701e62dd2088c02d0d9217042e4842900ee13347e240d7805a06d404f8085067600b418f80d708aa0fa43968739063603a609a817481af00b436485c10b9203a4214409f805a00040354085805a0e2a031c6130bd2)))) (q (q (ReplayFast.packedGroup 6 0xa3c00881e704fa05d2008c027031e0a3c1c985eb031209bc1628135186a0cec0b68675010a0dd4158830d002202545e583b31f49099e0138c350396099c160813f02f2024c1bc8135041a009c1798c35057e0bd40bd878b0e5a1ce4152817505620bac2298d8484cf009c0e58c3506760bd40f3813f01260de412182e3091508c601381d680a70974029420b80f20de40da40b181620772038c07106cd058e19881630ba2078a08ac047037d040e08183230229078601c827b04d9045603b811483a71b440d341bf80420532041c5470105061617882d482371b440c040a9839a027e36881ce80f707342e680fc80d314241f5809e80c3011400c4033806602ec010806103ba08c40c3406180d202ec01080330152074c0b0825700f6133c03082cc80f702ec01080330152074c03d820b030901a605d8021006602a40e9816104ae0ca403482cd00c21d443a787610ef20a8c17c878880f71d443a380bb004200cc05481d3030202ec01081bf098a065a030c0bb004200cc05481d302c2095c194807b00c207842e482fb015a1de43af87a104160614287811a841719bc0c041d384ae0d3c3c640a9817600840cf80a916de1d52054c0bb03a60084029808b00f600cc0cf8503015203cc13c832900c2078426785c905fa082c287832902360a8c5b78764823719a424340a986520a8408d40338066011c05d8021185d00ce1f881d30176011c0108093063201ec189827504ce2f4c05481dd069605341d18032815302ec0e9827507e2024c03d82251c0602a2133c37705da054a019c07b038600cc0ee8187064a140c18581af04cd00ce0e1807b00661c7c3ac8e5486fb011c010437986f20afc03e817886f301ec03b8192806b00d41fc83cb01961f621b2ce330ca50ba635b80b685bb1b4459142cf80ee277212ac6d90dc22c5a071c24b01c62c62125c6d70dba2d52084ce7d1d060f0469940b3869e0d640a9407980f201ec0d0408f8476091c04782e8808b04d409984bd01660112073c37702ca108412a4045825e04d409984bd097e12ec39381d5008a075c01c81090496067c101820704f2077419580e70c4d092e000834f0dba054412581ce82131adc09781330a5604241f584630112144c20582cf0871093e13e825484970c9c15e81d70dba092a08bc11709fe0a2a125c24b049d0b2616e82a8822f0c9c62d811703d203cc145424586260b2412282f282d3081c0b48ba905350d4613c86d704710b7662d829a85af0b743bd80aa802f04cc00b41b98dc22d420d8c1b11a1206ec71641b1836206bc6a5411385ae0df40dc811285cb102c40e42d786fa0b5c1e583bd1a950b5e6a183c51d2109de1a484c084db0b5c0a489850dba26aa12dc963082106860d089bd0dba27120d0c149034107960d38161039d0196032826905a1055636c817480cb01940aa82e880cb09b4137806482ab07940e9825b02aa09dc2e6802705bd096e0f285c906e608ec13982f305ca01b403d807702d2096c0b242e585e6011c1bb832905ca1d54763813f06a20592172c13f05e6011c1bb832902ca0b941a8c8930c4e0b7c61a816885cb011c1bb832902c2078417e85c90e621d841a882a30cd21b0c1724351808e0ddc178815085cb1afc16f42a18e661cc43a987610541079609a835102aa09bc174827305e608ec172837902d230d416f81e50e761c8c1b241e585e60ba41bc8169186a0b7c023837702c2222423187ff000603040f287551d8e0d96449836486f3011c1bb832902c201ec0f287551d8e189c1b2c13f02c90d4630d803905e6009c36982de81b7142476b40a381b6028a1a2c4730cb1001618b8005055d0af61a280b305790d161648047014d0cfe2b985790cb10c7e013814503a90c6e1e5831a81fb03f456a86dd15dd000600085e6857b000415e403b800200ea013c001004d055e000815682570004095431b80020eb2168c00105a10c6600085b28253000409443138002373a17ac00112f50bce000896a85d3000452c42e58002285a16fc00115850b5e00089a485ab00045c342d380022d92166c001140d0b260008982858f00045b142bf8002264a159c00108b50aae0008aa0855300044ea42a780022b3214dc00115f50a660008af4852f0004583429580022c22147c00113350a2e0008b5684f30004592425580022ada127c00116e108e60008b7284670004545422f800228ca114c001136d089e0008a3884470004513421f8002287a10ec001145d08660008a4a841b00044aa420b80022ce2103c001163d08160008b128407000459b41ff800223120fdc00114bd07a60008ae083cf00044b941dd80022b4a0e7c00115d507360008aec839700044b041c7800229920dec001152506d60008a80835b000453741ab80022a220d3c0011521068600089c2833f00044f14197800227a20cac00110a9064e00089f0830f00044e64185800227e20c0c001140905e6000894e82ef000422b41758002269a0b9c001135105a60008ab282cb00044e4415d80022ae20aac001157d054e0008aa482a30004560412780022932092c001169d047e0008b40822300045a6410d80022632085c0011555041e0008a7681fb00040a48ae881c71b4458b40b781c61b4405b401d8d721aec00e40f18176073a074c3011ebd038600080e081cf1eac18940e1804e) (q (ReplayFast.packedGroup 6 0x524534836d020d02d605a80c119e23592096c25d04be091c553412b8b4a16640744125820e018a08fc02701c5047630d8039015e009c0f7861b05a1011602282de8227077c158410d84ba0142085c10b135e1b744c4410b8da21b5c4c34109819e03246cb40c1818a030466d410782123f0c69783c51cf503e619f83a081d30f84089806281c7011c05740b98712018a057c0b903ad018e07480f9040a130c07c80e9040a018c09b8a2a80c703a407c82050dee03e40748b0f015e018c07c80e90e76222404c87af101211f41ad8525040a1a2436784a704aa18041d28b1508da10ea057c0f901d22c3c08380af021625fc27f82050e463a5c071410b81d203e40a3820481f305240a2810d007204740a481450256043407c812502c2094c08380af00ee0cbc37e87330ea610f423c84cf0b92042c096811e824b186c0a481250fee004a08ec14901f205140958161021a041c0578077065e04d4117806502230f4423c4107827e03a40a0820481f3012408340ef8bda0d1206ecf8308e617a42b082ad0a16149c06e40e98dba018a071c0630dba1b640718a671f062c52031c0e900c62c5a074c1490221018e0888063015e03a40988a3481d304440dc824b00c602bc22e814301d1018e08881b904963e0c087811d146a03bc55780f904d6018c07440ef822206e41258f8314f6142c1a7823f038603bc56f82e1168a0bdc13185e9070e09c2077c1110372092c7c18a7b0a160dac0778341168a0adc77340f9822203e409b8a34823b04dc08840f98372092c07c849901d103e60a3811081d303a44c840ef9856038a074cb4501f203a407780ae81f32d14088810506d602ec29281b90a4e184c23680ef015e140c62d84bd09861cb439b8019168e1ce423e888909a6026408e40ef82820442074c36b0176316c39687390dba0444557895d097a0062057c9eb032e052436e89da81573b5c053c42d055d02760248011014d026e0c281cc8023011c0084049827e026c0248038812b3dec0744049827e012419b826f1e9601f405540498092186c19b826f1e96004c09a80950446177c1bd824d0e760a6c39185ed0dfa01b40744095866e09bc7a580bb0412011c04a8715015e062c2f6838303fa0c341264095826a05ec123826f008e0cdc7a580ef014236fc024861b0026093471d830d05c602542f6809d0b8503be10f82e31c7501260248145017304fc0084049866e09bc7a580bb009202b603e8180815718a40a8409b828a004204ac21f06f607a203ec6d10db2004a008c1750da200440aa8012802300440eb835d012a08340ba81790db21b441368173186a1adc19d82bf088202ac0e5807d0f1608ac14381db0e5a0e3411d80650382318c10b809b170603e43008697011a08da055c1d702ea1b440b9833b0db20924136407d82ea075c0bc86d904da1b440b9833b03ce0bc461a82bf0396024c121807c8023075c0ba8179056200440f3822d0da20a3c0b9850f06761b641368c3503120afc049824303960bc403ec07d091500460ba80110456019411d83350db21b441368173186a09bc15f81cb03860c2c0af8f3480231b643688010812b04d40eb4087860a0c0c1af852506b61ce4402888901320b646648ebc80bb017405d808f07da0d3404386710042283421087230ef202b2043c08716ed023e578808780ba1b5c1f6405d8292055a022c6d102a1009670d86bf1c3d004e04a801103c201140238013068603bc012403d855605441278376804b004405d81e1012a01140238013009200dc012823b048a07241a94037806e07741938186806f0c8c195819e804b07840088095008a011c05d80130092009414d8207032607a41a4817f00ba0a2a012c011008a078404a80470176004c0248025054e07740c38c5b0e5e09da012c1e1002202540228013008e02ec024802504ca0c6401e803704ca05940cf803d017609dc16b87770e72177c3498061045100f614c82c905561c8c3bc80aa806f0a04313872d0e461ce43b3877904ee054c45080bb0bbe1a4c030821c804b07840088095008a011c18c80bb002601242f58025040207b46c580370e2a397c72c83fd02d1009618c8383004a02e40c584e4804b0d0c01e86668027011c05d8013011e008418c8053010e009404980bf031a089470181710525023e009804701760cec09f8243012602fc0b681c703f6068417181c5011e362a0b6c047002604fc05f80bb01260cec1218253044a07a40c38503065e04fc0c3833b048635dc09a838d1b16087c1bb81af07ed004e11d804702da004c02380870632063401982070dba0b1a0c6c1ad036a06841a78c76804b07a401981fa8027011c0b686b7067609a4032824308820dc4012818b031a004c00a854f0a9a0742012c0bf0176024c11d80251aea05ec154829b0322071a012c02502f636140d78cd682db02ec035c13f0041009601282a6808b025400880bb03c230d41be81e1002202540228c35181d011661a8047063202ec022806b0d3a02240298e650fc209d2043c087033e0cac0ee415d82ba090411940d383020b1c0e781a70a06034a05fc0bb0415025604a80be812302440e6409580220b5414a80bb026a049c09f8091059a073413e8423047212ec15d4085826a049a008c011017e00440a281728023078401382f50462099c162818f02f2) (ReplayFast.packedGroup 6 0x3a4c0a88d44804b055c012404d82be042a000c001015a014c02680c680a7046c166404d80761fda025c133015d00f60018e031cae3edc69681bb1ced00d63308734805f135c74b400f83a606f2003c007098e02ec007802e8023067c101822d04f1003e05d8007097e006c26284c704760124008815d01c600d4120800e806b038c02281650fee00f2008c0350176001c25f801b098e004402484c504a6003e0d581a7001e068201ac007098e12fc05d8039071a0352007c22d03f5001e00780350476001c35e833b0096186c7a580128097097c0f040078092012c05d86d1000d012e12981bc806b0524007401b80360a22018cd470262353a013ce9d1d52050c6ab40259a9a04c46aa400f804a02ec01884bd00320504261800f0476097402f80270a6e14d405280d7056a2ef406c842d1dad009e0ce84bd098614dc15a842d004e012c52a402789860ad421685371eee188c2db8c25025608f468f40258062130c007802500be14dc6aa8d3b019a06dc0d48ce31ab2019c6884025804e097412f8253004a00d43378a5d1f0603f201aca731f062cea012c25304ba00947c18a6a801f003c018c0bb005f005c08a402b817600840a6400f802e08ec26184bd028214dc29a802f006a003c7e3893500563e0c0f885b902562562015c69d0a6e02ec11d802b021a1844615865706ca024c1ca8977018236b2007c23b1e6e003c6f6802a801f08ec0e48ded001e03d4018810901d2208c4ac40318b8217fc19e80aa801f02ec00785c1016d003e2e4803102120e640748343073a0ee433a800f00120e0c04a4035817608ec096880b06d23e0c2ff8935067a3cdc32c80ef010201fc06f8a56805f12f42618035009a0cf4143802f014e04b47c1884500ca0b6c0a780e8809b3f1c2ff8f370fda07c416d804b8f6a03a201ac0bb047600ac4058363005e3f1c2ff8f370fda196416c828d00b500be1b18f690246318a013c25d07d9005e09b81350626009c09b81e104c204d400b402b84ba097c1298a70804f04dc09a82cb00a5009612e825f164d001e057825d04a6080c02481a68007000c6828e1903763842001cd05006a009470a802f00060f7c0a18e131bba3844003802b004e387c15a829d00d6061a013c3df093a009a015c02f0006009470a83df0286384c1ed80070812080470d8ddd1bd603ac7088035005635dc025804d00b2009e013811f01c624d423a87ea804f3f1c2ff87eb004e0d1c15e40599c22377470f82b5053a07ec03b80af004e11d403d404d9c22122424e8e1f056a0a740ff80f703f601c43924007804a3854017800307be050c7098ddd1bd603ac708803500560f6c6bb804b1c660964244849b092e128470f806b053a07fc0c381e901ee01cc003403580b200be0128e1502a2131c06380251c2a05441ee8e130c3601346db80351aee00bc05d806f008e01b43f287910f3205a41f8806b01260274708406d8b16164470e87bb1c0900be30d802f00da386c2c581d8806b186c06580350a7201b2037c0251c2a131c0a8406d8c3605440b88f190fc9013630d81510096031401781711c361e7c31d8f151c3a162c0b6402587ae3414012804d0005009629b802480b314dc0014025804a000c1eb8d05009b055c38d8e12804b031c3208e1d004a381402c8f050d9a3882012c3d70b2e1094320806d1c3638742de861b1bd636dc026858d042618243f1874503060ae479b8025002501b632380c680cb10c42a7820e80ab356475981511d5500ee139803b029202ba01dc1490047019401181c300d9008e042829100d60154042813500ca00ec196823b00da02440ca822901420d5c19681110046222403a806f050a0a0c39d873f0e9e1d6c0b181e3042a172c0be406d84de074c02a403b826a09bc042803b02c2015419680650052177c39d87230ff204fc0d085050dfa1794210806d053e0c740d5409180ee11e45f58892810b04fc02a806504de09cc008818703f6224c39687390bbe04d410f4055805230d4139809104de00a461a81bd06520584032829100aa11e43aa8ec70e9a1ce406882cd184e132c605808481a30a44035405580ee01ac1664029826a0524014826f02ea04fc03c8273012609a40688cd51af205ac0dd81a3018a35fc6ba80551abd0346134826f04e604fc049817500f20194008837306b2376c0b78e030486002c068805f19ae336c0d28cde81a309cc09f801100ca09bc0ba8079012608ec23480b501520bc40694029829209bc0ba813f04760194023802906ae0284068819902ee06840fd8c8d07d105de0e18161042a061c4b3875881a3019413780470052028409f817500f208ec0688c430e3905d60ba826f0292011c0da81e902c20ca403580bf026a04441134175829201920b9c3330662068204ac30d060202520b8c3bb056505b61dd8f2282d30eec0bb4063879a018a02fc05f00c5057e223806282af0f2c03141558792018a0a9c3c700c505461e28062828b0f0c03141438782018a098c3bd00c504761e7806281870f7406140dd88ba0372029c0bb00a50426257825a805f00bc18d40f5860607ca046c4ef0119008605d8020800b0c24002406b827a01aa00ec01d01e9041e36e86d716d5031e08e81e08187130c71940a5818e030c0528d2081af035c0848ae4818301e403181590292030412b82ce8183))) (q (q (ReplayFast.packedGroup 6 0xe944ce895712a211f427f81050a4607e44be82db061e1a1c02c8fa3094e13c43d783e30edd0046004801d0096000c2cb801f0092011400c802d007a006c02b87b5074a000402e8025013200bc04b83950c9217fc020803302be00441f9807e805f019416d4025933a255c4a8847d03f225f416d81670fe63e3403a897500660d8200fc04900961e8c1dc85a10012005c02587a30f9a006c1dc85a10012007400187b50002195c327805b05b606cc02f82c302262bf40fb80f102be1052004c04b0f6a017400e821b085a01cc00487a303650076025805d0092007c0298009070630042f6801d0f6a00940178b03036500962f6842d005d007600f804900a63004004805d0002011400e803d00c6009401982b5085a07d4092806100cd018e79e89351e6e03a2012c02516060152029c04b00ba0004024801f008a006400e803d00a6018c29e842d04a2193c15a87cd00e300cc02ac05500e2054c0a28d5480e3353408e8ea680c703a402d805f0f6a0ee42d0801705b60b0c65b808880a7012c02e80010092007c022801d007a2e6c3d18125009a01840338c8300a501860038f44809b17fc0198024803b018403880928003011c016804b00ba003c00080630f6a01f400e85970f460264024801b07060564022801901060b6c042804d00ee1aac744409987aa16da042c085012f3ddc2db408592e20fb434480b5017a057c04240838096011c00e80658106188a00ec07d0002011c025805d001e018c3da802d004601942d08083081a31ac34c830f0d8a155400e842b0c9e195c26881f7036501f60008047009601740078063012e012c6168065808e019403e409780c6165c79b4077809a02f4085406380c603a409286b10d5600943f9802680c7052c719803e800300b401e800f0096012400d804700ba01dc000806f009e018c0058793160600fa000c7b5000210b40d987a300122c0a000c7e7000217b460083b90f46168403ec05f0d56005a031c0e9024a1ac403e8024807f025435a86b100a900a6014803f081e3e2c031800d00120b92043c097010e33f204bc0971bfe04746fe4059862e0c442a0402b805637e402c8cfe805700ac0a881571bed025604a80991d060474742409982a6054474340879a02051467f40318062021c6f381511bd102460118436810f00c4048811d1bc9004e0098eb51ab605447564063880e258a02dc08700b6018c08e8df8805700ac67d400b8c26002a04bc15102a6380204acd331a62051469a4037806e042c0af819a80cf019c04a813102ae349204acd2302a2399a026c04d006d00be014802f1dad00fe0358069007e0e842a3854308020e12032c05d0096086a018c06519ed004e0098d4f023a3aa2013c0270062055c0a88e948123054c0a28cf68117012c34c40898d3a08f400b408799fe33ec0aa8d0080832bf459089f516b22dac0208ae2810b0bbc08c4081810202146d580c91aa9021606780cd19c502066c88e73019634b203fcd691bae032c679407d926a3cda000c0db000101ee774800080f3030c000407781ba000203acf89000101a6034800080e70ce4000407184c60002027c04f000101be0ad800080db3afc000406b81ca0002030cf83000101762618000809712f40004049828e0002023c4c7000101160a48000807b04dc000403988da0002017c461000100b629a80008053142400040238a660002010c27f1f15005e00b80211aae05546ad402180c6055c75a40179d3e351c08e8e9c802705140a98d568023057c53a400f8a6e0002001cefb0003000418f80ae8003004409a8001005a004c01080bb000e004401c8049008e008c02581bd039a00a400b816100050006023809f00c2004401c8023005a004c1ae8375064200840008049008e003c0d381e51126024439680870089003e01680130042004400380390092011c011866d007a0584007402d821e0172009c0390c36004c35e80110092011c0118001025201f40b985050432073c0d3829706b63a5c29282810e5a3b1c01782ff0e7201140e0802c80c31b4410c40038ffe000a02ec01f0001012e01c861b0026012c010c03900420042024c049002100ae0988cfc8023011c008802a809700440934037820e0b745904033876e0174051401f827a01aa00bc47108da005c0358000802f11c42368463003e005c01486bd015e01240238007020a110c0878333017e0b9c37e809901421cb405480450c263af40e0803306b601f407f8281052d00ce75e83051e9500a60578049008e001c30d80130fee04fc16980790126026c6c5401788da005a00fc46308e211b40578029002f0484238806c802304d401b82bd015e00e400881d5012e143c058801f025e005c1aa80330dba022c001872704e900ce0008203034e07941a7803300ee1e241638779055a1d3c3af84a8806f04e40704011818e0044025402180461fda008c0bb026a038c057802100da02c401b801100c100de03680e3015e001c010803700de02c415e80b300020dbc3bc872318b6045c073842102060d4404481aa80df1c9c036c0e3037d01ae0a080e300d5019e7348d27028639b2032ccf9028a33d202fc06500be055c0aa8d3480cb39f469980631d0d017e697811d1cfd016e70081571bf501660a18dfc804b00947538d5502863a6a029cf77056a24d42db4025804a) (ReplayFast.packedGroup 4 0xf44ab802d0096006c4a8800705620174001801d00220024324806a8017007c0854009885a2674043803101f603cc4be89751e6a30ac15a895b0421001e002803d000201144c3805d0006002400380f9096a002c0374009800a000402289870006195c0278079000f019c1b68124800b000c02e801d0176001c01e8005072a019c07c84b50016013a002c02d0046012c05d8005007a000c000805d00121924321801f080a10ec03c8e31009a059c16d82871089007e773806d0fe60842004c02d017600f4001800100ba0074074801107d6106431f8090800b012c05d801b000e000c000805d003a00f4022802d001210b4008801f160615cc17b8025000a010c15a82af0cfa0c1c3318068804b02ec000805d003a17fc0198c950101007e34e80950026021c018805103d60b0c58080f30dae2b3c6158b0c802304ec03c814b16c201c2004c69d005603a40928067004e0b0c32481eb1602105c0178afc8007000402e801d0096002400f80150092006c022803d004600b400c8011004a000c02f805b0d3a005c0f582c3160200bc3f38afc805f057c05c80ec8007007c02b801d0096017400080150092006c01e8023005a011400c802502020e5400880090f6a0b6c0b380590b423e8c00184f1011610ac046864f0f0e07dc01b40258f6a)) (q (ReplayFast.packedGroup 3 0x252002c05d008e003c00085b901d210b418a8307055e0012001c5ff00aa00fc0014005800e00b402e804b008a000400280b6800f011c000804505d2017402580070b72003c01180170026086c0148cc5197204745e140078096011c02e800b00220054000804b008e0114007800b00221ed416d805b00be0b0c3558007161500563da842d0365004600580450096012400c800f008e017404a80e9010e10b425281b08017011c00085b8801312cc00a8fa2800f1b8457b4005846a1b12001c29d011d0006023803900920014001800100960ac4003803b007a00b44ab8009005603a407d8649001625f2004c0050002) (ReplayFast.packedGroup 2 0x10096011c02282e9005a001c001805d001202dc2d080050fda01d4183834318d601a427440058b423b9c0368c6b0441000e0238001000e16e40078023005a0114174805d009603a40028003001a002c09d400d80da01ec01a400b8042103c0068fa2800703a421680310006256c15a40038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25960 : (runProg 6 (evenMask 217) (s25960,get4 s25960 0) p25960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h103 h108 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25960 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1144,(R Z5180 u124 124),Z1144,Z1144⟩,⟨Z1947,Z6138,Z1947,Z1947⟩,⟨Z2787,(R Z7371 u75 75),Z2787,Z2787⟩⟩,⟨⟨Z277,(R Z4243 u124 124),Z277,Z277⟩,⟨(R u29 Z1255 29),Z5476,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z6520 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2995 u124 124),(R Z7695 u92 92),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨(R u93 Z1484 93),(R Z5690 u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),(R (R Z6773 u68 68) u75 75),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩,⟨⟨(R u20 Z945 20),Z4853,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5860 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6954,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1179,(R Z5244 u124 124),Z1179,Z1179⟩,⟨(R u103 Z2007 103),Z6354,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2843,Z7510,Z2843,Z2843⟩⟩,⟨⟨Z308,Z4356,Z308,Z308⟩,⟨Z1328,Z5527,Z1328,Z1328⟩,⟨(R Z2187 u74 74),Z6572,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7761,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨Z1500,(R Z5722 u124 124),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6818 u68 68) u92 92),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3395⟩,⟨⟨(R u20 Z996 20),Z4889,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1762,(R Z5982 u68 68),Z1762,Z1762⟩,⟨(R u113 Z2615 113),Z6993,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1204,Z5296,Z1204,Z1204⟩,⟨(R u103 Z2029 103),Z6420,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2872,Z7573,Z2872,Z2872⟩⟩,⟨⟨Z357,Z4422,Z357,Z357⟩,⟨Z1369,(R Z5578 u124 124),Z1369,Z1369⟩,⟨(R u108 Z2279 108),Z6660,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4712 u124 124),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1533 93),Z5756,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),(R Z6840 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩,⟨⟨Z1042,Z5096,Z1042,Z1042⟩,⟨Z1822,(R Z6020 u68 68),Z1822,Z1822⟩,⟨(R u49 Z2694 49),(R Z7096 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3759⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4178 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1221,(R Z5440 u124 124),Z1221,Z1221⟩,⟨(R u103 Z2058 103),Z6472,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2921 113),(R Z7639 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z389,Z4526,Z389,Z389⟩,⟨Z1414,Z5620,Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R Z6726 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u20 Z894 20),Z4808,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1582 93),Z5807,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6888,Z2522,Z2522⟩,Z3566⟩,⟨⟨Z1116,Z5142,Z1116,Z1116⟩,⟨(R Z1867 u68 68),Z6064,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2769,(R (R Z7216 u74 74) u92 92),Z2769,Z2769⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R Z5187 u124 124),Z1148,Z1148⟩,⟨Z1962,Z6152,Z1962,Z1962⟩,⟨(R Z2810 u39 39),Z7493,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z292,Z4316,Z292,Z292⟩,⟨(R u93 Z1286 93),Z5489,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨(R u63 Z3005 63),(R Z7709 u92 92),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4572,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5700,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),(R Z6797 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3351⟩,⟨⟨Z982,Z4857,Z982,Z982⟩,⟨Z1723,(R Z5869 u124 124),Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z6966,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4016,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,(R Z5255 u124 124),Z1186,Z1186⟩,⟨(R u103 Z2013 103),Z6366,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u64 Z2848 64),Z7523,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4362,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1333,(R Z5539 u124 124),Z1333,Z1333⟩,⟨(R Z2211 u44 44),Z6584,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 Z3057 64),Z7774,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4694,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),(R Z5735 u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6823 u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3427⟩,⟨⟨(R u20 Z1000 20),Z4896,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1788 u39 39),(R Z5990 u68 68),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u20 Z2646 20),Z7012,(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1208 20),Z5303,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2044,Z6432,Z2044,Z2044⟩,⟨Z2879,(R Z7580 u92 92),Z2879,Z2879⟩⟩,⟨⟨Z365,Z4451,Z365,Z365⟩,⟨Z1381,(R Z5584 u124 124),Z1381,Z1381⟩,⟨(R (R u108 Z2289 108) u124 124),Z6674,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4723 u124 124),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1554 29),(R Z5776 u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R Z6848 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3512⟩,⟨⟨(R u93 Z1070 93),Z5110,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z6032,Z1830,Z1830⟩,⟨Z2734,Z7108,Z2734,Z2734⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4184,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1236,Z5455,Z1236,Z1236⟩,⟨(R u103 Z2062 103),Z6480,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2946,Z7644,Z2946,Z2946⟩⟩,⟨⟨(R Z402 u68 68),Z4531,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1420,Z5643,Z1420,Z1420⟩,⟨(R u109 Z2323 109),(R Z6735 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3278 64)⟩,⟨⟨Z901,Z4816,Z901,Z901⟩,⟨(R Z1604 u127 127),Z5812,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2528 49),Z6898,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3575⟩,⟨⟨Z1120,Z5152,Z1120,Z1120⟩,⟨(R Z1894 u39 39),Z6072,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2774,(R Z7266 u74 74),Z2774,Z2774⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3980,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1164,Z5213,Z1164,Z1164⟩,⟨Z1969,(R (R Z6192 u74 74) u92 92),Z1969,Z1969⟩,⟨Z2820,(R Z7501 u92 92),Z2820,Z2820⟩⟩,⟨⟨Z296,Z4332,Z296,Z296⟩,⟨Z1307,(R Z5500 u124 124),Z1307,Z1307⟩,⟨(R Z2158 u44 44),Z6546,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3017 63),Z7735,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z688,Z4584,Z688,Z688⟩,⟨(R u93 Z1492 93),Z5711,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),(R Z6803 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3373⟩,⟨⟨(R Z986 u84 84),(R Z4865 u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1735,(R Z5960 u68 68),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6979,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4034,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1196,(R Z5265 u124 124),Z1196,Z1196⟩,⟨(R u103 Z2021 103),Z6404,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u64 Z2854 64),Z7541,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4401,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1355 u92 92),Z5549,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2223 108),Z6606,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u64 Z3065 64),Z7803,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4699 u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1509 29),(R Z5740 u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6830 u68 68) u92 92),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3454⟩,⟨⟨(R u20 Z1004 20),Z5058,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1797 103),(R Z5998 u68 68),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2675 u124 124),Z7029,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1212 20),Z5308,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2048,(R Z6452 u92 92),Z2048,Z2048⟩,⟨(R Z2888 u128 128),(R Z7586 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z374 u16 16),Z4470,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1401,Z5601,Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z6684,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4765 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5783 u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z6857 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3530⟩,⟨⟨Z1091,Z5129,Z1091,Z1091⟩,⟨Z1847,Z6052,Z1847,Z1847⟩,⟨Z2752,(R Z7120 u92 92),Z2752,Z2752⟩,Z3794⟩⟩,⟨⟨⟨Z255,Z4202,Z255,Z255⟩,⟨Z1243,Z5460,Z1243,Z1243⟩,⟨(R u103 Z2066 103),(R Z6498 u92 92),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2965,Z7662,Z2965,Z2965⟩⟩,⟨⟨Z466,Z4535,Z466,Z466⟩,⟨(R u20 Z1428 20),(R Z5650 u124 124),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2328 109),(R Z6742 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3282 64)⟩,⟨⟨(R Z931 u84 84),Z4831,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5844 u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2550 113),(R Z6909 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3594⟩,⟨⟨Z1127,Z5160,Z1127,Z1127⟩,⟨Z1924,Z6084,Z1924,Z1924⟩,⟨Z2778,(R (R Z7321 u75 75) u92 92),Z2778,Z2778⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,(R Z5232 u124 124),Z1172,Z1172⟩,⟨Z1974,(R Z6272 u75 75),Z1974,Z1974⟩,⟨(R Z2835 u127 127),Z7506,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z300,Z4350,Z300,Z300⟩,⟨Z1321,(R Z5506 u124 124),Z1321,Z1321⟩,⟨Z2170,Z6554,Z2170,Z2170⟩,⟨(R (R Z3046 u124 124) u127 127),Z7743,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4604,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),Z5715,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2381,(R Z6812 u68 68),Z2381,Z2381⟩,Z3385⟩,⟨⟨(R u20 Z992 20),Z4874,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1751,(R (R Z5968 u68 68) u75 75),Z1751,Z1751⟩,⟨(R u113 Z2605 113),(R Z6986 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4039 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,Z5280,Z1200,Z1200⟩,⟨(R u103 Z2025 103),Z6410,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u64 Z2860 64),Z7559,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z347,Z4408,Z347,Z347⟩,⟨Z1360,Z5572,Z1360,Z1360⟩,⟨(R u108 Z2270 108),Z6622,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7810,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z811 80),Z4703,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1529 93),Z5745,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R (R Z6835 u68 68) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩,⟨⟨(R u20 Z1008 20),(R Z5070 u124 124),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1815,(R Z6010 u68 68),Z1815,Z1815⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7084 u92 92),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4171,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1216,Z5426,Z1216,Z1216⟩,⟨(R Z2053 u39 39),Z6460,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2892 u128 128),(R Z7633 u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z381 80),Z4514,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5606,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2315 109),(R Z6719 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4799,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5799 u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2517 113),(R Z6871 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3538⟩,⟨⟨Z1108,Z5136,Z1108,Z1108⟩,⟨(R u108 Z1855 108),(R Z6057 u92 92),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2762,Z7150,Z2762,Z2762⟩,Z3816⟩⟩,⟨⟨⟨Z262,Z4216,Z262,Z262⟩,⟨Z1251,Z5469,Z1251,Z1251⟩,⟨Z2076,(R Z6512 u92 92),Z2076,Z2076⟩,⟨Z2990,Z7680,Z2990,Z2990⟩⟩,⟨⟨Z525,(R Z4541 u124 124),Z525,Z525⟩,⟨(R u29 Z1473 29),Z5674,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R (R Z6758 u68 68) u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3319⟩,⟨⟨Z936,Z4840,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5853,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6948 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩,⟨⟨Z1137,Z5173,Z1137,Z1137⟩,⟨Z1937,Z6120,Z1937,Z1937⟩,⟨Z2783,(R Z7354 u75 75),Z2783,Z2783⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1145,Z5183,Z1145,Z1145⟩,⟨Z1948,Z6146,Z1948,Z1948⟩,⟨(R u63 Z2796 63),(R Z7390 u75 75),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z286,Z4246,Z286,Z286⟩,⟨(R u29 Z1260 29),Z5477,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2121 109),(R Z6521 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2996 u124 124),(R Z7697 u92 92),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4548,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z5693,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),(R Z6793 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3333⟩,⟨⟨Z962,Z4854,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5863 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6959,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,Z5245,Z1180,Z1180⟩,⟨(R u103 Z2009 103),Z6356,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2844,(R Z7514 u92 92),Z2844,Z2844⟩⟩,⟨⟨Z314,(R Z4358 u124 124),Z314,Z314⟩,⟨Z1329,(R Z5529 u124 124),Z1329,Z1329⟩,⟨Z2189,Z6578,Z2189,Z2189⟩,⟨(R Z3051 u127 127),Z7770,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z741,Z4656,Z741,Z741⟩,⟨(R u29 Z1501 29),Z5723,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R Z6819 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3397⟩,⟨⟨(R u20 Z997 20),(R Z4891 u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1763,(R Z5984 u68 68),Z1763,Z1763⟩,⟨(R u113 Z2616 113),Z6999,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4132,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1205,Z5298,Z1205,Z1205⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨Z2873,Z7575,Z2873,Z2873⟩⟩,⟨⟨Z359,Z4426,Z359,Z359⟩,⟨Z1370,Z5579,Z1370,Z1370⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6664,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u80 Z818 80),Z4714,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1535 93),Z5757,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R Z6842 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩,⟨⟨(R u29 Z1044 29),Z5097,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R Z6022 u68 68),Z1824,Z1824⟩,⟨(R u113 Z2708 113),Z7099,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4179 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1229,Z5445,Z1229,Z1229⟩,⟨(R u103 Z2059 103),Z6474,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u113 Z2927 113),(R Z7640 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z393 80),Z4527,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u20 Z1415 20),(R Z5622 u124 124),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2320 109),(R Z6728 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u20 Z896 20),Z4809,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1590 93),(R Z5808 u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6889,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3568⟩,⟨⟨Z1117,Z5143,Z1117,Z1117⟩,⟨Z1871,Z6066,Z1871,Z1871⟩,⟨Z2771,(R Z7232 u74 74),Z2771,Z2771⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,Z5188,Z1154,Z1154⟩,⟨Z1963,Z6154,Z1963,Z1963⟩,⟨(R u103 Z2816 103),Z7495,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z293,Z4318,Z293,Z293⟩,⟨(R u93 Z1287 93),Z5494,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨(R u63 Z3006 63),(R Z7710 u92 92),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4576,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5702 u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R Z6798 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3352⟩,⟨⟨(R Z983 u84 84),Z4859,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1729,(R Z5954 u68 68),Z1729,Z1729⟩,⟨(R u49 Z2587 49),(R Z6971 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z5258,Z1193,Z1193⟩,⟨(R u103 Z2015 103),Z6378,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u64 Z2849 64),Z7531,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u103 Z333 103),Z4364,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1342,Z5546,Z1342,Z1342⟩,⟨(R Z2212 u44 44),Z6586,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 Z3059 64),Z7784,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4695,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1506 29),Z5736,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R Z6825 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3430⟩,⟨⟨(R u20 Z1001 20),(R Z4898 u124 124),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1789,(R Z5992 u68 68),Z1789,Z1789⟩,⟨(R u20 Z2648 20),Z7013,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1209,(R Z5304 u124 124),Z1209,Z1209⟩,⟨Z2045,Z6434,Z2045,Z2045⟩,⟨Z2882,(R Z7582 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z366,Z4452,Z366,Z366⟩,⟨Z1382,Z5589,Z1382,Z1382⟩,⟨(R u45 Z2297 45),Z6676,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3209⟩,⟨⟨(R u80 Z823 80),(R Z4724 u124 124),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1555 29),Z5779,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R Z6850 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3525⟩,⟨⟨(R u93 Z1077 93),(R Z5112 u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨Z2743,Z7110,Z2743,Z2743⟩,Z3773⟩⟩,⟨⟨⟨Z244,Z4194,Z244,Z244⟩,⟨Z1237,Z5457,Z1237,Z1237⟩,⟨(R u103 Z2063 103),Z6482,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2958,Z7646,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),Z4532,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1422 20),(R Z5644 u124 124),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2324 109),(R Z6736 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3279 64)⟩,⟨⟨Z926,Z4821,Z926,Z926⟩,⟨Z1606,(R Z5814 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z6903 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3589⟩,⟨⟨Z1121,(R Z5154 u124 124),Z1121,Z1121⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6078,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2775,(R Z7308 u75 75),Z2775,Z2775⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3981,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5217,Z1167,Z1167⟩,⟨Z1971,(R Z6210 u74 74),Z1971,Z1971⟩,⟨(R u103 Z2823 103),Z7502,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z297,Z4333,Z297,Z297⟩,⟨Z1309,Z5501,Z1309,Z1309⟩,⟨(R Z2159 u44 44),Z6548,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3018 63),Z7738,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z689,Z4596,Z689,Z689⟩,⟨(R u93 Z1493 93),Z5712,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z6806 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3375⟩,⟨⟨Z988,Z4871,Z988,Z988⟩,⟨Z1736,(R (R Z5962 u68 68) u74 74),Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z6982 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4036,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,Z5272,Z1197,Z1197⟩,⟨(R u103 Z2022 103),(R Z6405 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u64 Z2855 64),Z7542,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z343,Z4402,Z343,Z343⟩,⟨(R (R Z1356 u74 74) u92 92),Z5554,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨Z2229,Z6608,Z2229,Z2229⟩,⟨Z3067,Z7805,Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4700 u124 124),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1510 29),Z5741,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z6831 u68 68) u92 92),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3455⟩,⟨⟨(R u20 Z1005 20),Z5060,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1808 103),(R Z6000 u68 68),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7041 u74 74),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4156,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1213 20),(R Z5310 u124 124),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2049,Z6454,Z2049,Z2049⟩,⟨Z2889,Z7606,Z2889,Z2889⟩⟩,⟨⟨(R Z377 u16 16),Z4494,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1404,Z5603,Z1404,Z1404⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6713 u68 68),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4771,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z5784,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z6858 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3531⟩,⟨⟨Z1095,Z5132,Z1095,Z1095⟩,⟨(R u108 Z1849 108),Z6053,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2753,(R Z7122 u92 92),Z2753,Z2753⟩,Z3799⟩⟩,⟨⟨⟨Z256,Z4206,Z256,Z256⟩,⟨Z1247,(R Z5461 u124 124),Z1247,Z1247⟩,⟨Z2070,(R Z6500 u92 92),Z2070,Z2070⟩,⟨Z2978,Z7664,Z2978,Z2978⟩⟩,⟨⟨Z478,Z4536,Z478,Z478⟩,⟨(R u20 Z1431 20),Z5657,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2329,(R Z6745 u68 68),Z2329,Z2329⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z932 u84 84),Z4833,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1646 80),Z5845,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2551 113),(R Z6914 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3595⟩,⟨⟨Z1128,Z5161,Z1128,Z1128⟩,⟨Z1925,Z6086,Z1925,Z1925⟩,⟨Z2780,(R (R Z7332 u75 75) u92 92),Z2780,Z2780⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3998,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1173,Z5238,Z1173,Z1173⟩,⟨Z1975,(R Z6274 u75 75),Z1975,Z1975⟩,⟨Z2840,Z7507,Z2840,Z2840⟩⟩,⟨⟨Z302,Z4351,Z302,Z302⟩,⟨Z1322,Z5516,Z1322,Z1322⟩,⟨(R u108 Z2173 108),Z6556,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7745,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z696,Z4608,Z696,Z696⟩,⟨(R u93 Z1497 93),Z5718,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z6813 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3390⟩,⟨⟨(R u20 Z993 20),Z4884,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1759,(R Z5974 u68 68),Z1759,Z1759⟩,⟨(R u113 Z2612 113),(R Z6987 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4040 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,(R Z5282 u124 124),Z1201,Z1201⟩,⟨(R u103 Z2026 103),Z6412,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2867,(R Z7567 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z353,(R Z4410 u124 124),Z353,Z353⟩,⟨Z1362,Z5573,Z1362,Z1362⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6654,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7835,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z812 80),Z4704,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1530 93),(R Z5747 u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),(R (R Z6836 u68 68) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3462⟩,⟨⟨(R u20 Z1009 20),Z5090,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1818,(R Z6012 u68 68),Z1818,Z1818⟩,⟨(R (R Z2680 u84 84) u124 124),Z7087,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4172,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1217,(R Z5428 u124 124),Z1217,Z1217⟩,⟨(R Z2055 u39 39),Z6462,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2893,(R Z7635 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z382,Z4516,Z382,Z382⟩,⟨(R (R Z1410 u75 75) u92 92),Z5608,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z6720 u68 68) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4802,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5802,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2518 113),(R Z6872 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3540⟩,⟨⟨Z1111,Z5138,Z1111,Z1111⟩,⟨Z1856,(R Z6058 u92 92),Z1856,Z1856⟩,⟨Z2763,Z7165,Z2763,Z2763⟩,Z3818⟩⟩,⟨⟨⟨Z263,Z4235,Z263,Z263⟩,⟨(R Z1252 u84 84),(R Z5470 u124 124),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2082,(R Z6514 u92 92),Z2082,Z2082⟩,⟨Z2991,(R Z7688 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z531,(R Z4542 u124 124),Z531,Z531⟩,⟨(R u29 Z1474 29),Z5675,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),(R (R Z6769 u68 68) u75 75),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3320⟩,⟨⟨(R u20 Z941 20),Z4844,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5854 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6949,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩,⟨⟨Z1140,Z5174,Z1140,Z1140⟩,⟨Z1940,Z6122,Z1940,Z1940⟩,⟨Z2784,(R Z7356 u75 75),Z2784,Z2784⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1146,(R Z5184 u124 124),Z1146,Z1146⟩,⟨Z1950,Z6148,Z1950,Z1950⟩,⟨(R u63 Z2802 63),Z7489,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z289,Z4248,Z289,Z289⟩,⟨(R u29 Z1261 29),(R Z5478 u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),(R Z6524 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2998 u124 124),(R Z7699 u92 92),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4553,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5698,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),(R Z6794 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3335⟩,⟨⟨Z979,Z4855,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5864,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6960 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4012,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,Z5252,Z1181,Z1181⟩,⟨(R u103 Z2010 103),(R Z6358 u92 92),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u64 Z2845 64),(R Z7516 u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z317,(R Z4359 u124 124),Z317,Z317⟩,⟨Z1330,Z5537,Z1330,Z1330⟩,⟨Z2209,Z6580,Z2209,Z2209⟩,⟨Z3054,Z7771,Z3054,Z3054⟩⟩,⟨⟨(R Z747 u16 16),(R Z4663 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5733,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6820 u68 68),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3412⟩,⟨⟨(R u20 Z998 20),Z4894,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1765,(R (R Z5986 u68 68) u92 92),Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z7010,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3707⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,⟨(R u20 Z1206 20),Z5299,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2041,Z6428,Z2041,Z2041⟩,⟨Z2876,Z7576,Z2876,Z2876⟩⟩,⟨⟨Z360,Z4449,Z360,Z360⟩,⟨Z1374,(R Z5581 u124 124),Z1374,Z1374⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6666,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4716,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1536 93),(R Z5758 u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),(R Z6845 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨(R u29 Z1057 29),(R Z5099 u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,(R Z6024 u68 68),Z1825,Z1825⟩,⟨(R u113 Z2713 113),Z7101,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4180 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1231,Z5449,Z1231,Z1231⟩,⟨(R u103 Z2060 103),Z6476,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u113 Z2928 113),(R Z7641 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z395,Z4528,Z395,Z395⟩,⟨Z1417,Z5633,Z1417,Z1417⟩,⟨(R u109 Z2321 109),(R Z6729 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u20 Z898 20),(R Z4810 u124 124),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1591 93),Z5809,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z6890 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3569⟩,⟨⟨Z1118,(R Z5145 u124 124),Z1118,Z1118⟩,⟨(R u45 Z1879 45),Z6068,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2772,(R Z7257 u74 74),Z2772,Z2772⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1155,(R Z5190 u124 124),Z1155,Z1155⟩,⟨Z1966,Z6156,Z1966,Z1966⟩,⟨Z2817,Z7496,Z2817,Z2817⟩⟩,⟨⟨Z294,Z4326,Z294,Z294⟩,⟨(R u93 Z1293 93),(R Z5496 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6538,Z2156,Z2156⟩,⟨Z3009,(R Z7725 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4579 u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5705 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),(R Z6800 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3359⟩,⟨⟨(R Z984 u84 84),Z4863,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1730,(R Z5956 u68 68),Z1730,Z1730⟩,⟨(R u49 Z2588 49),Z6974,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4031,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,Z5262,Z1194,Z1194⟩,⟨(R u103 Z2016 103),Z6382,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u64 Z2851 64),Z7533,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u103 Z336 103),Z4378,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1351,Z5547,Z1351,Z1351⟩,⟨(R u108 Z2217 108),Z6588,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3061,Z7785,Z3061,Z3061⟩⟩,⟨⟨(R Z776 u75 75),Z4696,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 Z1507 29),Z5738,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6826 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3451⟩,⟨⟨(R u20 Z1002 20),Z4899,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1791 u39 39),(R Z5994 u68 68),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2649,Z7014,Z2649,Z2649⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4148,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1210,Z5305,Z1210,Z1210⟩,⟨Z2046,(R Z6449 u92 92),Z2046,Z2046⟩,⟨Z2885,(R Z7583 u92 92),Z2885,Z2885⟩⟩,⟨⟨Z369,(R Z4458 u124 124),Z369,Z369⟩,⟨Z1383,Z5593,Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z6680,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R u80 Z827 80),Z4756,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1556 29),(R Z5780 u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R Z6853 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3527⟩,⟨⟨(R u93 Z1082 93),Z5122,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6048,Z1834,Z1834⟩,⟨Z2749,Z7112,Z2749,Z2749⟩,Z3774⟩⟩,⟨⟨⟨Z247,Z4197,Z247,Z247⟩,⟨Z1241,Z5458,Z1241,Z1241⟩,⟨(R u103 Z2064 103),(R Z6494 u92 92),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2959,Z7652,Z2959,Z2959⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4533,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u20 Z1424 20),Z5645,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2325 109),(R (R Z6737 u68 68) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z927,Z4822,Z927,Z927⟩,⟨(R u64 Z1624 64),(R Z5840 u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2532 49),(R Z6905 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨Z1122,Z5158,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6080,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,(R Z7312 u75 75),Z2776,Z2776⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,(R Z5219 u124 124),Z1169,Z1169⟩,⟨Z1972,(R Z6246 u75 75),Z1972,Z1972⟩,⟨(R u103 Z2829 103),Z7503,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z298,Z4334,Z298,Z298⟩,⟨Z1310,(R Z5503 u124 124),Z1310,Z1310⟩,⟨(R Z2162 u44 44),Z6550,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3023,Z7739,Z3023,Z3023⟩⟩,⟨⟨(R Z692 u16 16),Z4602,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1494 93),Z5713,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R (R Z6807 u68 68) u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3382⟩,⟨⟨(R u20 Z990 20),Z4872,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1737,(R (R Z5964 u68 68) u74 74),Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z6983 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4037 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1198,(R Z5274 u124 124),Z1198,Z1198⟩,⟨(R u103 Z2023 103),(R Z6406 u92 92),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2856,Z7543,Z2856,Z2856⟩⟩,⟨⟨(R u103 Z345 103),Z4403,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5556 u124 124),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R Z2241 u75 75),Z6610,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u64 Z3070 64),Z7806,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4701,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1527 93),Z5743,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z6833 u68 68) u92 92),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3456⟩,⟨⟨(R u20 Z1006 20),Z5064,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z1809 103),(R Z6006 u68 68),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u84 84),Z7082,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4169,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1214 20),Z5420,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2050,Z6456,Z2050,Z2050⟩,⟨(R Z2890 u128 128),Z7607,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z378 u16 16),Z4496,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5604,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2313 109),(R Z6717 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4779,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5786 u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2515 113),(R Z6860 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3533⟩,⟨⟨Z1102,Z5133,Z1102,Z1102⟩,⟨Z1850,Z6054,Z1850,Z1850⟩,⟨Z2754,(R Z7126 u92 92),Z2754,Z2754⟩,Z3810⟩⟩,⟨⟨⟨Z259,Z4211,Z259,Z259⟩,⟨(R Z1248 u84 84),Z5464,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2072,(R Z6504 u92 92),Z2072,Z2072⟩,⟨Z2979,Z7674,Z2979,Z2979⟩⟩,⟨⟨(R Z480 u12 12),Z4538,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1469 29),Z5658,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R (R Z6755 u68 68) u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩,⟨⟨(R Z933 u84 84),(R Z4835 u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5847 u124 124),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),Z6946,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨Z1133,(R Z5162 u124 124),Z1133,Z1133⟩,⟨Z1930,Z6088,Z1930,Z1930⟩,⟨Z2781,(R Z7341 u75 75),Z2781,Z2781⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4001,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1175,Z5240,Z1175,Z1175⟩,⟨Z1976,(R Z6280 u75 75),Z1976,Z1976⟩,⟨Z2841,Z7508,Z2841,Z2841⟩⟩,⟨⟨Z303,Z4352,Z303,Z303⟩,⟨Z1323,(R Z5518 u124 124),Z1323,Z1323⟩,⟨(R u108 Z2176 108),Z6560,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7746,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4611 u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1498 93),Z5719,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6815 u68 68),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3392⟩,⟨⟨(R u20 Z994 20),(R Z4886 u124 124),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1760,(R Z5978 u68 68),Z1760,Z1760⟩,⟨(R u113 Z2613 113),(R Z6988 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1202 20),Z5293,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2027 103),Z6416,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2869,Z7570,Z2869,Z2869⟩⟩,⟨⟨Z354,Z4414,Z354,Z354⟩,⟨Z1363,(R Z5574 u124 124),Z1363,Z1363⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6656,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3158,Z7844,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4710 u124 124),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1531 93),Z5748,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),(R (R Z6837 u68 68) u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3463⟩,⟨⟨(R u20 Z1010 20),Z5091,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1819,(R Z6014 u68 68),Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z7089,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4174,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z1218 20),Z5432,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2056,Z6464,Z2056,Z2056⟩,⟨(R u49 Z2895 49),(R Z7637 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z387 80),Z4518,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5612,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2317 109),(R Z6723 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4803,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5803,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z6876 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3542⟩,⟨⟨Z1113,Z5139,Z1113,Z1113⟩,⟨(R u108 Z1858 108),(R Z6060 u92 92),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2764,(R Z7203 u74 74),Z2764,Z2764⟩,Z3820⟩⟩,⟨⟨⟨Z267,Z4236,Z267,Z267⟩,⟨(R Z1253 u84 84),Z5474,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u45 Z2084 45),(R Z6516 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2993 u124 124),(R Z7689 u92 92),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4543 u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),(R Z5677 u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R (R Z6770 u68 68) u75 75),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3321⟩,⟨⟨(R u20 Z942 20),(R Z4846 u124 124),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5855,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6950,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩,⟨⟨Z1142,Z5178,Z1142,Z1142⟩,⟨Z1943,Z6124,Z1943,Z1943⟩,⟨Z2785,(R Z7362 u75 75),Z2785,Z2785⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1147,Z5185,Z1147,Z1147⟩,⟨Z1956,Z6150,Z1956,Z1956⟩,⟨(R u63 Z2805 63),(R Z7490 u92 92),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z291,Z4314,Z291,Z291⟩,⟨(R u93 Z1281 93),Z5479,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R Z6528 u92 92),Z2133,Z2133⟩,⟨Z2999,(R Z7706 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4556,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5699 u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R (R Z6795 u68 68) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩,⟨⟨Z980,(R Z4856 u124 124),Z980,Z980⟩,⟨Z1712,(R Z5866 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6963,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3637⟩⟩,⟨⟨⟨Z35,Z4014,Z35,Z35⟩,⟨Z1184,Z5253,Z1184,Z1184⟩,⟨(R u103 Z2011 103),Z6362,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2847,(R Z7517 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R Z322 u39 39),(R Z4360 u124 124),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1332,Z5538,Z1332,Z1332⟩,⟨(R Z2210 u44 44),Z6582,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3056,Z7773,Z3056,Z3056⟩⟩,⟨⟨(R Z748 u16 16),Z4676,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z5734,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6821 u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3417⟩,⟨⟨(R u20 Z999 20),(R Z4895 u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1787 u39 39),(R (R Z5988 u68 68) u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2628,Z7011,Z2628,Z2628⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4138,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1207 20),(R Z5300 u124 124),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2043,Z6430,Z2043,Z2043⟩,⟨Z2878,(R Z7579 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z363,Z4450,Z363,Z363⟩,⟨Z1380,Z5582,Z1380,Z1380⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6668,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4722 u124 124),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1553,(R Z5771 u124 124),Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z6846 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3510⟩,⟨⟨Z1065,Z5108,Z1065,Z1065⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨Z2731,(R Z7107 u92 92),Z2731,Z2731⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4182,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨(R u103 Z2061 103),Z6478,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2933 113),Z7643,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z399 80),Z4530,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u20 Z1418 20),(R Z5640 u124 124),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2322 109),(R Z6734 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3277 64)⟩,⟨⟨Z900,Z4815,Z900,Z900⟩,⟨(R u93 Z1593 93),(R Z5811 u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6893,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3572⟩,⟨⟨Z1119,Z5148,Z1119,Z1119⟩,⟨(R u45 Z1880 45),Z6070,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2773,(R Z7259 u74 74),Z2773,Z2773⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,Z5209,Z1158,Z1158⟩,⟨Z1967,(R Z6186 u74 74),Z1967,Z1967⟩,⟨(R u103 Z2819 103),Z7498,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z295,Z4328,Z295,Z295⟩,⟨Z1304,Z5499,Z1304,Z1304⟩,⟨(R Z2157 u44 44),Z6540,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3012 63),Z7733,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z671,(R Z4580 u124 124),Z671,Z671⟩,⟨(R u93 Z1491 93),Z5710,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),(R Z6801 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3372⟩,⟨⟨(R Z985 u84 84),Z4864,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1734,(R Z5958 u68 68),Z1734,Z1734⟩,⟨(R u49 Z2589 49),Z6976,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1195,Z5263,Z1195,Z1195⟩,⟨(R u103 Z2019 103),Z6402,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2852,Z7540,Z2852,Z2852⟩⟩,⟨⟨Z340,Z4384,Z340,Z340⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z5548 u124 124),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2220 108),Z6596,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u64 Z3063 64),Z7789,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4698 u124 124),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1508 29),Z5739,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R (R Z6829 u68 68) u92 92),Z2435,Z2435⟩,Z3452⟩,⟨⟨(R u20 Z1003 20),(R Z4901 u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1796 103),(R Z5996 u68 68),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2660,Z7024,Z2660,Z2660⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1211,(R Z5307 u124 124),Z1211,Z1211⟩,⟨Z2047,(R Z6450 u92 92),Z2047,Z2047⟩,⟨(R Z2887 u128 128),(R Z7584 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z372,(R Z4460 u124 124),Z372,Z372⟩,⟨Z1386,(R Z5595 u124 124),Z1386,Z1386⟩,⟨(R u45 Z2303 45),Z6682,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4763,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5781,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),(R Z6854 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3528⟩,⟨⟨(R u93 Z1083 93),(R Z5124 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,⟨Z2750,Z7113,Z2750,Z2750⟩,Z3793⟩⟩,⟨⟨⟨Z250,Z4198,Z250,Z250⟩,⟨Z1242,Z5459,Z1242,Z1242⟩,⟨(R u103 Z2065 103),(R Z6496 u92 92),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2962,Z7654,Z2962,Z2962⟩⟩,⟨⟨Z465,Z4534,Z465,Z465⟩,⟨Z1426,(R Z5647 u124 124),Z1426,Z1426⟩,⟨(R u109 Z2326 109),(R Z6740 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3281 64)⟩,⟨⟨(R Z930 u84 84),(R Z4823 u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1627 u16 16),Z5843,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),(R (R Z6906 u74 74) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3593⟩,⟨⟨Z1125,Z5159,Z1125,Z1125⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6082,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2777,(R Z7320 u75 75),Z2777,Z2777⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1170,Z5230,Z1170,Z1170⟩,⟨Z1973,(R (R Z6252 u75 75) u92 92),Z1973,Z1973⟩,⟨(R u103 Z2832 103),Z7504,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z299,Z4336,Z299,Z299⟩,⟨Z1315,Z5504,Z1315,Z1315⟩,⟨(R u108 Z2164 108),Z6552,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3045,Z7742,Z3045,Z3045⟩⟩,⟨⟨(R Z694 u16 16),Z4603,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5714 u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),(R Z6810 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3384⟩,⟨⟨(R u20 Z991 20),(R Z4873 u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1749,(R (R Z5966 u68 68) u75 75),Z1749,Z1749⟩,⟨(R u113 Z2604 113),(R Z6984 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4038 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1199,Z5278,Z1199,Z1199⟩,⟨(R u103 Z2024 103),(R Z6408 u92 92),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u64 Z2858 64),Z7544,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4404,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5567,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 Z2269 108),Z6614,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7808,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4702,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5744 u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6834 u68 68) u92 92),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3458⟩,⟨⟨(R u20 Z1007 20),Z5068,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z1810 103),(R Z6008 u68 68),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7083,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4170,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1215,Z5422,Z1215,Z1215⟩,⟨(R Z2051 u39 39),Z6458,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2891 u128 128),Z7625,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4502 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1408 u92 92),(R Z5605 u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6718 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4781 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5797,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R Z6861 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3536⟩,⟨⟨Z1107,(R Z5135 u124 124),Z1107,Z1107⟩,⟨(R u108 Z1852 108),Z6056,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2757,Z7149,Z2757,Z2757⟩,Z3813⟩⟩,⟨⟨⟨Z261,Z4212,Z261,Z261⟩,⟨(R Z1250 u84 84),Z5468,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2075,(R Z6510 u92 92),Z2075,Z2075⟩,⟨Z2989,Z7675,Z2989,Z2989⟩⟩,⟨⟨(R Z483 u12 12),Z4540,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),(R Z5660 u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R (R Z6756 u68 68) u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3318⟩,⟨⟨Z934,Z4836,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5850 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z6947,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩,⟨⟨Z1134,Z5163,Z1134,Z1134⟩,⟨Z1936,Z6118,Z1936,Z1936⟩,⟨Z2782,(R Z7353 u75 75),Z2782,Z2782⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4006,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1178,Z5242,Z1178,Z1178⟩,⟨(R u103 Z2004 103),Z6350,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u64 Z2842 64),Z7509,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z306,Z4354,Z306,Z306⟩,⟨Z1327,Z5526,Z1327,Z1327⟩,⟨Z2179,Z6564,Z2179,Z2179⟩,⟨(R Z3049 u124 124),Z7757,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4612 u124 124),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u93 Z1499 93),Z5720,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R Z6816 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3393⟩,⟨⟨(R u20 Z995 20),Z4887,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1761,(R Z5980 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R Z6990 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,(R Z5295 u124 124),Z1203,Z1203⟩,⟨(R u103 Z2028 103),Z6418,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2870,Z7572,Z2870,Z2870⟩⟩,⟨⟨Z356,Z4416,Z356,Z356⟩,⟨Z1368,Z5577,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6658,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4711 u124 124),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1532 93),(R Z5750 u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2498 49),(R Z6839 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3464⟩,⟨⟨(R u20 Z1015 20),Z5093,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1821,(R Z6016 u68 68),Z1821,Z1821⟩,⟨(R u49 Z2687 49),Z7095,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4176,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1220 20),Z5438,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2057 103),Z6470,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2916 u61 61),(R Z7638 u92 92),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u80 Z388 80),Z4520,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1412 u75 75),(R Z5614 u124 124),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2318 109),(R Z6725 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z883,Z4804,Z883,Z883⟩,⟨(R u93 Z1581 93),(R Z5804 u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6887,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3564⟩,⟨⟨Z1114,Z5141,Z1114,Z1114⟩,⟨(R u108 Z1861 108),Z6062,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2768,(R Z7207 u74 74),Z2768,Z2768⟩,Z3823⟩⟩,⟨⟨⟨Z270,Z4240,Z270,Z270⟩,⟨Z1254,Z5475,Z1254,Z1254⟩,⟨(R u45 Z2090 45),(R Z6518 u92 92),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2994 u124 124),(R Z7691 u92 92),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4544 u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5688,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2336 45),(R (R Z6771 u68 68) u75 75),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3323⟩,⟨⟨(R u20 Z943 20),Z4849,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5857 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6953,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨Z1143,Z5179,Z1143,Z1143⟩,⟨Z1946,(R Z6126 u92 92),Z1946,Z1946⟩,⟨Z2786,(R Z7364 u75 75),Z2786,Z2786⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25960 ok25960)
