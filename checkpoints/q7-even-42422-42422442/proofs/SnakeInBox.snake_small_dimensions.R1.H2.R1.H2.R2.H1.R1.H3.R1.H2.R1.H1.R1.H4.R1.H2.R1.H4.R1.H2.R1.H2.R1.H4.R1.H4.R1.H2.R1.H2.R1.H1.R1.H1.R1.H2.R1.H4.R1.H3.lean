import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s38900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 1153059502846640142) (lf 57349)) (node (lf 855771350710796430) (lf 107213927071788) (lf 8707754993589701623822) (lf 855771350710796430)) (node (lf 4094074925) (lf 6715389547731715719196) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 963865983540887598) (lf 8523604047) (lf 8523604047))) (node (node (lf 13356032135) (lf 3227975) (lf 1071947981182058534) (lf 13356032135)) (node (lf 101716168335525) (lf 12886237248) (lf 8560172045895129923620) (lf 101716168335525)) (node (lf 46734412161093) (lf 116558702215196) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 963870381587398710) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3449251) (lf 1071965573368102982) (lf 10134659219)) (node (lf 855780147877691534) (lf 16913031292) (lf 1062977062656868400) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 10603986974) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753462198504) (lf 14227767372) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 6715326495144419672198) (lf 85767142006812) (lf 8781532959386884407304) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 98966247473176) (lf 9076870049835984470086) (lf 101717107957927)) (node (lf 48934106603593) (lf 810742497369554988) (lf 48934106603593) (lf 48934106603593)) (node (lf 115457138711704186634747998) (lf 972852292208517128) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1204363) (lf 3375405) (lf 1071941933398343700) (lf 1204363)) (node (lf 1297089473536049176) (lf 95668450983982) (lf 1062930883168043028) (lf 1297089473536049176)) (node (lf 9298023808193998979228) (lf 95667980976156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 942115) (lf 11677728814) (lf 942115) (lf 942115))) (node (node (lf 756688309476966532) (lf 3424597) (lf 138004547862576) (lf 756688309476966532)) (node (lf 1400875) (lf 138551552344136) (lf 1098969576328527910) (lf 1400875)) (node (lf 98531217821735768226848834) (lf 92369580523550) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1621353597059760200) (lf 1144014369366736950) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 1130534363923857512) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 7822122132363240767512) (lf 8560181064089500958776) (lf 12148170899)) (node (lf 117112149942421) (lf 95668786692142) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 1135024762163740750) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677893641) (lf 878296495940796446) (lf 8707908112678497615880) (lf 1677893641)) (node (lf 31339772813337) (lf 864774697781821464) (lf 8781713156148537688168) (lf 31339772813337)) (node (lf 14564360344) (lf 105564659515436) (lf 14564360344) (lf 14564360344)) (node (lf 17249067261) (lf 698140415009931276) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 1071941933532561430) (lf 4630814725)) (node (lf 125906229469349) (lf 107214463893556) (lf 9003056024455457079316) (lf 125906229469349)) (node (lf 12819292335) (lf 7822239228152575868956) (lf 12819292335) (lf 12819292335)) (node (lf 1597603) (lf 98962489540660) (lf 1597603) (lf 1597603))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 1130537659237564472) (lf 9887797121270128132100)) (node (lf 90671650296583557193433100) (lf 6443089987) (lf 9002983976757023670310) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 810734799580200990) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788191944845590572) (lf 954868679756595264) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6641530511650192507012) (lf 864780748853870616) (lf 1153055653616320539) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 86871619387416) (lf 7969885260326791331908) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1135012670488936512) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 138552827412566) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101715094446217) (lf 13087522846) (lf 7305739392490930634764) (lf 101715094446217)) (node (lf 106115288604825) (lf 1134990677303214104) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 1144008871808450604) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 1130533258238197772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 1130533259848810532) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 100062001127478) (lf 9076770944255903072278) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 963856087936204828) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 12080382004) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 3342697) (lf 1130534361507938372) (lf 10671480971)) (node (lf 1433647) (lf 1144030862041055299) (lf 891820483057057840) (lf 1433647)) (node (lf 12249124504285601103884) (lf 954849988058906654) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114718443) (lf 1135012667535917120) (lf 17114718443) (lf 17114718443))) (node (node (lf 87421443301523) (lf 1135014318682636312) (lf 9445480638052814864392) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 94568200896536) (lf 9076861041537218084932) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 138549740404832) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056427) (lf 698139315229851656) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 783720896249823267) (lf 8707908114877520871436) (lf 1269899)) (node (lf 1564851) (lf 6346391615862070296604) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 7896026214343152943150) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 882790748645785614) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 1130494775867523092) (lf 548871)) (node (lf 8191210140077751713934) (lf 94564442988588) (lf 8781623034677966864398) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 7822194192156302082076) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1144009971320061998) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205143286557491204) (lf 3391821) (lf 1153059504457252902) (lf 9740205143286557491204)) (node (lf 128105521160359) (lf 1135012667535679552) (lf 8707755005684329529380) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 117658213859356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 954863182198456374) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 3391869) (lf 1153059506604736582) (lf 14161207443)) (node (lf 1071961176664227982) (lf 1144052852273938499) (lf 1153051255569743920) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 139648580960286) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 14362001484) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 107212853477404) (lf 8560181037701221892104) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 819738699897421848) (lf 9445840960107865620550) (lf 135802102669479)) (node (lf 48934106505241) (lf 7084369473998944649260) (lf 48934106505241) (lf 48934106505241)) (node (lf 115457101795695841518534718) (lf 1130531058946473992) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3506477) (lf 1130494776001740822) (lf 1597587)) (node (lf 1368227) (lf 954858784151855150) (lf 7305739396888977145876) (lf 1368227)) (node (lf 4362592287) (lf 810733699665920028) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 139649654702126) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3408215) (lf 138005084799024) (lf 13624254603)) (node (lf 15772000427) (lf 116553870311491) (lf 7969876236634862157862) (lf 15772000427)) (node (lf 127008023044231) (lf 11275583518) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241449) (lf 105558351347776) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235091) (lf 878287699444989976) (lf 1153059508886437992) (lf 117108257235091)) (node (lf 16308920467) (lf 9297861658262689251352) (lf 8707836081472738623544) (lf 16308920467)) (node (lf 134704738771141) (lf 954862088324022324) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980596) (lf 139646433230926) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48929945329673) (lf 878307491057238046) (lf 9445804897225986129928) (lf 48929945329673)) (node (lf 1405154423445291032) (lf 963853888912949272) (lf 9076870070726705397868) (lf 1405154423445291032)) (node (lf 761883) (lf 94564443029548) (lf 761883) (lf 761883)) (node (lf 141304291885248) (lf 85221546786828) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 1130494776941264932) (lf 13221568645)) (node (lf 125905692565637) (lf 98962489499700) (lf 9445840932620074926100) (lf 125905692565637)) (node (lf 17114325167) (lf 9297978754052024352796) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 98962489573428) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246853) (lf 3490145) (lf 891820488761327684) (lf 10537246853)) (node (lf 95119232770189) (lf 138546787237955) (lf 9445777892120896274470) (lf 95119232770189)) (node (lf 5302231115) (lf 819741998700740638) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 1135012667535769664) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309060) (lf 83567984533528) (lf 1153059509825962102) (lf 7822230220957885309060)) (node (lf 134702591025331) (lf 783718704340123672) (lf 9002902928456405270596) (lf 134702591025331)) (node (lf 65426915254295) (lf 11275075656) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280365782) (lf 17046683744) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 828746454143238280) (lf 1144001175226966046) (lf 8560172032700990390284) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 9298113859841822457880) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056403) (lf 117659287601196) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 1107970729880502284) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 1153059504323035172) (lf 2617434119)) (node (lf 100616656707719) (lf 1135007169977540662) (lf 9076861016248450646038) (lf 100616656707719)) (node (lf 140750441922744) (lf 963856087936237596) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 9372080995515052818484) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745353871) (lf 3309933) (lf 1107993270875504708) (lf 11745353871)) (node (lf 61026184060967) (lf 14362894422) (lf 1098986069003108400) (lf 61026184060967)) (node (lf 12322920488879339946054) (lf 1134993975838081054) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114718383) (lf 9372081002112122585152) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985504407) (lf 107213659275292) (lf 1044909887320358920) (lf 100615985504407)) (node (lf 1499191) (lf 783709903146827800) (lf 8560262136579375169606) (lf 1499191)) (node (lf 135804116164807) (lf 1144052855092527228) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 738675560167014408) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878285) (lf 810742501865848876) (lf 9445795892225754628108) (lf 4093878285)) (node (lf 1466539) (lf 711654508266242076) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 864786790799114286) (lf 16980353237) (lf 16980353237)) (node (lf 3162391) (lf 1130512367651176462) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 882790749048438804) (lf 1138821)) (node (lf 4362330137) (lf 13087637548) (lf 9445777878926756741134) (lf 4362330137)) (node (lf 12953559197) (lf 9297933718055750565916) (lf 12953559197) (lf 12953559197)) (node (lf 8657838175) (lf 11677581358) (lf 8657838175) (lf 8657838175))) (node (node (lf 1188989885655097348) (lf 3359055) (lf 138001863180336) (lf 1188989885655097348)) (node (lf 128104447385737) (lf 13086851144) (lf 8781623046772594769956) (lf 128104447385737)) (node (lf 116561454579844) (lf 1134992876326617116) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911015) (lf 116560447045686) (lf 16040911015) (lf 16040911015))) (node (node (lf 29138736029715) (lf 3506557) (lf 1130533263338471512) (lf 29138736029715)) (node (lf 1369129474381430828) (lf 6346382606463792283672) (lf 1153056753127964720) (lf 1369129474381430828)) (node (lf 102762974726248130400632900) (lf 94569274867756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 16912449612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13745439023113) (lf 1134996726765027356) (lf 9076689871766028861448) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 100065759117336) (lf 8781713147352444665944) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 819749696624312364) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099733975230) (lf 1130534357481406472) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 882790749182656534) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 11677491246) (lf 8560172037099036901396) (lf 10773132750418740527108)) (node (lf 8523341879) (lf 7896017197248293535772) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 819754094670823476) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3277145) (lf 882806692436803640) (lf 1155085)) (node (lf 8633859947400709554314) (lf 13087014988) (lf 9445615762534310641702) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 7822194193255813709854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 1144019866924679232) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 774708756306296856) (lf 1130537662727225452) (lf 99516339658901)) (node (lf 31339638579221) (lf 6641539518842936737816) (lf 9445705844422462865464) (lf 31339638579221)) (node (lf 134705007206549) (lf 100066833006646) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041811574325428) (lf 9298122900026426048596) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5973155865) (lf 107212987531294) (lf 9445399575458545303564) (lf 5973155865)) (node (lf 101717107974313) (lf 954846689524023320) (lf 9076897093423981297774) (lf 101717107974313)) (node (lf 1007699) (lf 94564443062316) (lf 1007699) (lf 1007699)) (node (lf 3219847) (lf 1130511268005314572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 882795697320525860) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 1144013269854871604) (lf 7969876227838769135638) (lf 8412490009117514285188)) (node (lf 8657575999) (lf 864776895597117468) (lf 8657575999) (lf 8657575999)) (node (lf 7315693637) (lf 98962489589812) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 3195235) (lf 972885282054144068) (lf 774704907278172292)) (node (lf 130304812884133) (lf 963886874261880899) (lf 9076897053841562697766) (lf 130304812884133)) (node (lf 128656485138570) (lf 864777994974527518) (lf 128656485138570) (lf 128656485138570)) (node (lf 139104127590573) (lf 116561118134336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650343447) (lf 954846689523949592) (lf 7969660047360073564168) (lf 30238650343447)) (node (lf 134702859493557) (lf 6715389545532692463640) (lf 8707836088069808390212) (lf 134702859493557)) (node (lf 65426780905495) (lf 116559507521612) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050110474928310) (lf 10402881584) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 972878684850651272) (lf 107214062026798) (lf 7969885229540465754124) (lf 972878684850651272)) (node (lf 516123) (lf 9298122867041077215256) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 138550008840236) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 698139315632504846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 1130511269750145062) (lf 10134560903)) (node (lf 127005875364007) (lf 105558351306816) (lf 972867685371478052) (lf 127005875364007)) (node (lf 581699) (lf 1144000075715411996) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 7896071254737473241142) (lf 1892455) (lf 1892455))) (node (node (lf 1171597) (lf 3342703) (lf 1153059506470518852) (lf 1171597)) (node (lf 61026049777679) (lf 1597536) (lf 1062958370958917680) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 86867861684254) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958125) (lf 14227767368) (lf 1958125) (lf 1958125))) (node (node (lf 118209782161559) (lf 878297595318222876) (lf 7305739390291907379208) (lf 118209782161559)) (node (lf 65424767508503) (lf 9297942723055982067736) (lf 9076770970644182138950) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 783720898397323308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664395965) (lf 85221278351368) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990878240020267148) (lf 864785690951942188) (lf 972855590743572494) (lf 990878240020267148)) (node (lf 2056363) (lf 9297870667660967264284) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 7896071250339426730030) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 1130531059349127182) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1130522263658627092) (lf 1138823)) (node (lf 6509797401) (lf 864786796906020910) (lf 8707601874500905631764) (lf 6509797401)) (node (lf 16980091061) (lf 783712102170083356) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 963865984212058158) (lf 843877) (lf 843877))) (node (node (lf 10268778629) (lf 3539279) (lf 138003205521456) (lf 10268778629)) (node (lf 1044928033423917192) (lf 1335368) (lf 9076861023945032040484) (lf 1044928033423917192)) (node (lf 1630279) (lf 9372080982320913285148) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 117659958689846) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3408255) (lf 1153059507812696152) (lf 46731190542357)) (node (lf 1466419) (lf 7084252369413516525592) (lf 8707746009480191049784) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 11544100908) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724904574675183108148) (lf 1135023662652096590) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5972893719) (lf 92369916772382) (lf 8781623031379431981064) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 864774696439644184) (lf 9445804941206451241048) (lf 9076653869361651826838)) (node (lf 119311374647448) (lf 864785691690139692) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023841377) (lf 1153006725885853704) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 1044920335768289302) (lf 2483134469)) (node (lf 99517413531813) (lf 1144009971319816227) (lf 8707754996888236507156) (lf 99517413531813)) (node (lf 12953575607) (lf 7084369465202851627036) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 7896071253637961613364) (lf 1925315) (lf 1925315))) (node (node (lf 42334217674757) (lf 3473755) (lf 1130522266074546232) (lf 42334217674757)) (node (lf 26941055082509) (lf 138546787221571) (lf 9445624769733565399078) (lf 26941055082509)) (node (lf 40136939708425) (lf 783713203023888414) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 105559559340096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136316053) (lf 783709902542848024) (lf 1130538762238869612) (lf 117110136316053)) (node (lf 64325255864357) (lf 711652309242986520) (lf 9445795916415010439224) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 105564391145536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975031351) (lf 139652204838996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119307280507029) (lf 86867861594142) (lf 9445480640251838119948) (lf 119307280507029)) (node (lf 101717107875993) (lf 1143997876692156440) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810635) (lf 954857684640317484) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 1130522263121756172) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3309881) (lf 1130522264732368932) (lf 1105927)) (node (lf 10846928735012479320070) (lf 107214598111286) (lf 7969885235038023893014) (lf 10846928735012479320070)) (node (lf 8657575985) (lf 105563585773596) (lf 8657575985) (lf 8657575985)) (node (lf 6778560549) (lf 116560312827956) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3211625) (lf 1130531062973005892) (lf 9961448981879698046982)) (node (lf 1062944631225090188) (lf 14228414548) (lf 972878680487821360) (lf 1062944631225090188)) (node (lf 12249052438445024641036) (lf 864777996316704798) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 61030076637231) (lf 117660629778496) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47832447049751) (lf 10939990040) (lf 7969732104954111623176) (lf 47832447049751)) (node (lf 134702859460773) (lf 774702704026288152) (lf 9445705851019532632132) (lf 134702859460773)) (node (lf 103367511405016791359471638) (lf 116559507619924) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 698134917183275016) (lf 1040507) (lf 1040507))) (node (node (lf 221195) (lf 13087604808) (lf 9445624755439914237964) (lf 221195)) (node (lf 1548467) (lf 138548666662936) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 810743596881182766) (lf 8389402717) (lf 8389402717)) (node (lf 3293453) (lf 747682759824424974) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 1044926383417786406) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 105559559241763) (lf 7969822192339821985828) (lf 8486322024707362447522)) (node (lf 1630403) (lf 10469621788) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 9371810780636921724982) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3162487) (lf 1044943975603830854) (lf 1204243)) (node (lf 131403384971431) (lf 139646433230915) (lf 1062968266563715120) (lf 131403384971431)) (node (lf 14430150867) (lf 963857188119035934) (lf 14430150867) (lf 14430150867)) (node (lf 17248919785) (lf 17046683720) (lf 17248919785) (lf 17248919785))) (node (node (lf 100615985488007) (lf 878307490923020316) (lf 7305793433487435923464) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 810731501045317656) (lf 9076843028238220197958) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 95669054717996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513899808129212) (lf 882790748243132424) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 94568939356204) (lf 8560172033800502018062) (lf 1302559)) (node (lf 4362575925) (lf 92369446502428) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 9371810776238875213870) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 1071941932995690510) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 698140415546802196) (lf 286725)) (node (lf 999886538786652302) (lf 954857684640227372) (lf 9076689875064563744782) (lf 999886538786652302)) (node (lf 4094074909) (lf 7084324429206577840156) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 95663954690094) (lf 6375989279) (lf 6375989279))) (node (node (lf 7305658333200028598407) (lf 3293511) (lf 1130534359494672422) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 12885450816) (lf 8707745998485074772004) (lf 92919941079177)) (node (lf 42336097181701) (lf 9298113862040845713436) (lf 42336097181701) (lf 42336097181701)) (node (lf 6912794663) (lf 100062001201206) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3187075) (lf 1130534361642156102) (lf 12013707411)) (node (lf 1071961176664260774) (lf 17046986878) (lf 1153049056546455600) (lf 1071961176664260774)) (node (lf 1744981) (lf 1134993975838244894) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1135023662652096588) (lf 1990771) (lf 1990771))) (node (node (lf 7895918115861830975622) (lf 107212853329948) (lf 9002893888271801679880) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 9297969744653746339864) (lf 9445804931310846591046) (lf 101717107957911)) (node (lf 48934106603545) (lf 98967589650476) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457138711704186634747966) (lf 972862740790706184) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335435) (lf 3391789) (lf 1153002877058244628) (lf 1335435)) (node (lf 303139) (lf 95662612439086) (lf 1098959680723877908) (lf 303139)) (node (lf 1564735) (lf 9371729701549977747484) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1135002771931267118) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3473749) (lf 130852286480432) (lf 1006739467)) (node (lf 3154485291) (lf 139651063988296) (lf 1153012772662280230) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 92369580572702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 197919140266056) (lf 138550679928886) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 83418980840614172431630340) (lf 107212852977692) (lf 1099005862830047336) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 7895909108658213191704) (lf 8707755016679445807160) (lf 16308936883)) (node (lf 121510599237829) (lf 11678318638) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664330421) (lf 1144031961552699470) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825410069) (lf 810734798842003486) (lf 8781695088973470040072) (lf 3825410069)) (node (lf 35737953558553) (lf 105563317338136) (lf 9076861061328427384936) (lf 35737953558553)) (node (lf 778333) (lf 9371810775139363586092) (lf 778333) (lf 778333)) (node (lf 141304359002305) (lf 738675560435449868) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9463472261) (lf 3473717) (lf 1130534358420930582) (lf 9463472261)) (node (lf 125905424130181) (lf 98961147322420) (lf 9003074038853966594068) (lf 125905424130181)) (node (lf 12819292319) (lf 7896026204447548293148) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 12080185396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537246859) (lf 3408225) (lf 1130538758749208632) (lf 10537246859)) (node (lf 90673421238059478307651620) (lf 13087014990) (lf 9076770953051996094502) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 810734800788160542) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429720636300764741676) (lf 963875879145553984) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822122132367603810436) (lf 864774695835664408) (lf 1153055653616377972) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 9297870665461944008728) (lf 8560181070686570725444) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 1144019869743693888) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323415) (lf 139652339056726) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119307280490633) (lf 1134996726899245086) (lf 8707691942095406694412) (lf 119307280490633)) (node (lf 864792845495992488) (lf 1143997876692172824) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056415) (lf 116559775957036) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 1071941932861472780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 1071946881670430756) (lf 1543626759)) (node (lf 100617059377319) (lf 12215148598) (lf 9445705825730765193238) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 10469572636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 1144013269855109172) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 3178861) (lf 1098986069003108379) (lf 11745222795)) (node (lf 26941189349391) (lf 117660831187030) (lf 972885277557686320) (lf 26941189349391)) (node (lf 61028197556295) (lf 963857187447865374) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 1144019866924875840) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 711654507528044572) (lf 882780298319101960) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 9297933715856727310360) (lf 9445795923012080205892) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 139649252048992) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1130484879457419272) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 783720904101576748) (lf 9445777877827245113356) (lf 1286173)) (node (lf 1564843) (lf 6641539521041959993372) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 819750796135940142) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 882783600545136654) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 85222083657748) (lf 155659)) (node (lf 2080612377) (lf 107213927219244) (lf 9076770939857856561166) (lf 2080612377)) (node (lf 8389107741) (lf 7895981168451274506268) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 954858784151945262) (lf 17114587295) (lf 17114587295))) (node (node (lf 1188989884648439812) (lf 3440973) (lf 101158828245019) (lf 1188989884648439812)) (node (lf 128104447402121) (lf 1135014321366990912) (lf 9445624768634053771300) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 9298122869240100470812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 100062001217590) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 1044953871208480856) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 1144052856904466556) (lf 1153052355081388080) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 9372080983420424912926) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 1144031961552699468) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 10940022812) (lf 8707754990291166740488) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 819738700165857304) (lf 8707908156658962727000) (lf 135802102669463)) (node (lf 53332287332425) (lf 819749695416352812) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358953199) (lf 1062934733338279944) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 85222217875478) (lf 7158066364012550996100)) (node (lf 1400995) (lf 95668451147822) (lf 8707691946493453205524) (lf 1400995)) (node (lf 8523358271) (lf 810733699934355484) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 7084369478396991160372) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3424599) (lf 135250333057072) (lf 11476787339)) (node (lf 11745452171) (lf 116561319460940) (lf 8560172046994641551398) (lf 11745452171)) (node (lf 126458200121538) (lf 1144006674933071902) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108541542568) (lf 954868679756546112) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626131) (lf 734173610880778264) (lf 1071986464089030764) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 9371648634557661675544) (lf 8781623057767711047736) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 98967321575476) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513849524) (lf 16912449614) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48932092846101) (lf 89620801454110) (lf 9445831918823750402056) (lf 48932092846101)) (node (lf 1405158271937331224) (lf 10201137176) (lf 9076897092324469669996) (lf 1405158271937331224)) (node (lf 778323) (lf 11543314476) (lf 778323) (lf 778323)) (node (lf 3162371) (lf 137998104920076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 90170355744804) (lf 10000375941)) (node (lf 125906229436549) (lf 12080930868) (lf 1098960780235505686) (lf 125906229436549)) (node (lf 17114325151) (lf 9371765730346996776988) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 12080218164) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988677) (lf 3514795) (lf 891820486613844036) (lf 11610988677)) (node (lf 130303739125925) (lf 138551552344142) (lf 9076861025044543668262) (lf 130303739125925)) (node (lf 5167996939) (lf 819742000042917918) (lf 5167996939) (lf 5167996939)) (node (lf 16980484325) (lf 1144019866924728384) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 107212584878104) (lf 6789032397843495747592) (lf 1237015)) (node (lf 99517816152213) (lf 11275534360) (lf 9076689904751377694788) (lf 99517816152213)) (node (lf 65426781003847) (lf 1376328) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050111280365750) (lf 1144052852273938528) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 972861642219094152) (lf 94569275613228) (lf 8707745985290935238668) (lf 972861642219094152)) (node (lf 864792845361676440) (lf 9371900836136794882072) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728667) (lf 9371909854331165917228) (lf 1728667) (lf 1728667)) (node (lf 3260681) (lf 1153006726154289164) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 91269867372582) (lf 4764917767)) (node (lf 127005875314855) (lf 107215269199936) (lf 9445831926520331796502) (lf 127005875314855)) (node (lf 140750441906360) (lf 85768350040092) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 864791189114060854) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 3211631) (lf 1130538759554515012) (lf 96217938911367)) (node (lf 34637904994319) (lf 1135024762163740739) (lf 1153029265336860720) (lf 34637904994319)) (node (lf 12322848423038629232654) (lf 1144001175227039774) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1144045712696983726) (lf 116553870311496) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171548823) (lf 774708756574732316) (lf 1098953083654111240) (lf 118208171548823)) (node (lf 31339772796967) (lf 783709903281045528) (lf 8707836089169320017990) (lf 31339772796967)) (node (lf 135804116164759) (lf 6641611587432091074604) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672121417788) (lf 1130493675550572552) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6241361933) (lf 810742495423397932) (lf 9002677718788222386190) (lf 6241361933)) (node (lf 1466523) (lf 7895918118056491204636) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 864786791067549742) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 972862741193359374) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1130511268542185492) (lf 1204357)) (node (lf 6509813785) (lf 1135001675037114412) (lf 9076861011850404134926) (lf 6509813785)) (node (lf 16980123837) (lf 9371720694350722990108) (lf 16980123837) (lf 16980123837)) (node (lf 8657838173) (lf 1144009971320078382) (lf 8657838173) (lf 8657838173))) (node (node (lf 10268778631) (lf 3408207) (lf 108862053597232) (lf 10268778631)) (node (lf 128105521160329) (lf 116553870278723) (lf 9445705833427346587684) (lf 128105521160329)) (node (lf 125357547602052) (lf 1144000075715575836) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 9298113876334496874550) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465171) (lf 3539325) (lf 1130534362850115672) (lf 29139004465171)) (node (lf 167129056133164) (lf 6420169582758764707864) (lf 7305793459875714990136) (lf 167129056133164)) (node (lf 102762089264516544363790356) (lf 94569274900524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 17046683724) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346069) (lf 1135014318951071772) (lf 9445624753240890982408) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 9297978751853001097240) (lf 9076861052532334362712) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 100067101294636) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445881521099197104318) (lf 1130537656016338952) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 1130511268676403222) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 13087653934) (lf 8707745989688981749780) (lf 10773348923200854310916)) (node (lf 4228243487) (lf 810733701276532764) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 100067638165556) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888523) (lf 3359067) (lf 1130511270958104632) (lf 24740957888523)) (node (lf 1417261) (lf 1335372) (lf 7969885243834116915238) (lf 1417261)) (node (lf 1035945575395639430) (lf 774706003769131038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 105558351380544) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525703317) (lf 774702703288090648) (lf 1108015258624950299) (lf 117108525703317)) (node (lf 29140480991253) (lf 6715326495137909162008) (lf 8707908139066776682552) (lf 29140480991253)) (node (lf 134704470204565) (lf 963870387090407478) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 9371909876321398472788) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 86866653634590) (lf 6789140486433576091660) (lf 48932092846089)) (node (lf 101717107974297) (lf 963853888912982040) (lf 9445831974898843418734) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 11543347244) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260675) (lf 891797947766325260) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 891802896575283236) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 864791194952532022) (lf 8560172038198548529174) (lf 8412526037914533249156)) (node (lf 4362543153) (lf 7822284264148849655836) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 12080234548) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3228003) (lf 972885279906660420) (lf 1171471)) (node (lf 130303739076749) (lf 963886881576763476) (lf 9445831935316424818726) (lf 130303739076749)) (node (lf 42336231399437) (lf 864777995108745246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598572) (lf 9298113881832055013440) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47830836387863) (lf 954870333587488792) (lf 9002677715489687502856) (lf 47830836387863)) (node (lf 101716973625493) (lf 7084324427007554584600) (lf 8781623064364780814404) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 11275075660) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372058511608756486326) (lf 129752774959212) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269787) (lf 98967321215011) (lf 8560181039900245147660) (lf 1269787)) (node (lf 417835) (lf 9371909843336049639448) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 139649520484396) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 698140415144149006) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 891803996086911014) (lf 11208302727)) (node (lf 127005338427527) (lf 107215269249088) (lf 1098968476816900132) (lf 127005338427527)) (node (lf 614467) (lf 954848888547295260) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 864791190456238134) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171593) (lf 3482023) (lf 972886377069330459) (lf 1171593)) (node (lf 91277957943850287122169894) (lf 138549404860512) (lf 1107994367903711280) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 10603839518) (lf 1728595) (lf 1728595)) (node (lf 17248936169) (lf 14362001480) (lf 17248936169) (lf 17248936169))) (node (node (lf 100615985488019) (lf 810737553593761820) (lf 7969822176946659196936) (lf 100615985488019)) (node (lf 30239992635415) (lf 6715425574329711493144) (lf 9445705852119044259910) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 7822203208151649861676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131228) (lf 137997836484616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282651873428) (lf 878307491996762156) (lf 1152999578522746894) (lf 990895282651873428)) (node (lf 2056347) (lf 774711505353801756) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 864786792409727022) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 1062927584632987662) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 1044920335634071572) (lf 1204359)) (node (lf 6510092317) (lf 95668450951214) (lf 9002749779680795328532) (lf 6510092317)) (node (lf 12684992669) (lf 783712102304301084) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 117659421818926) (lf 942181) (lf 942181))) (node (node (lf 11342520453) (lf 3342675) (lf 127553751547952) (lf 11342520453)) (node (lf 8560118005452542083208) (lf 589891) (lf 9445831934216913190948) (lf 8560118005452542083208)) (node (lf 47834058006599) (lf 774711505488019486) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621353597059760200) (lf 9298122883533751631926) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801155093) (lf 3441023) (lf 1062977065811017832) (lf 46732801155093)) (node (lf 3691421747) (lf 702645109585575960) (lf 9002893914660080746552) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 1144008874627416108) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576213) (lf 1144030862041055310) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301641) (lf 107213659291678) (lf 9002983960264349253640) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 864774696573861912) (lf 9076897081329353392216) (lf 9076653868811560468630)) (node (lf 119311374647448) (lf 7822284272944942678060) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023841345) (lf 1153059502443986952) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 1130531059885998102) (lf 4630618117)) (node (lf 95119098552453) (lf 1144009973803499566) (lf 8560262109091584475156) (lf 95119098552453)) (node (lf 12953575599) (lf 819740898920677404) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 864790090944610356) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3490139) (lf 1130531062167699512) (lf 42334217805837)) (node (lf 59926672416805) (lf 138551552344140) (lf 8560262118987189125158) (lf 59926672416805)) (node (lf 57730333745223) (lf 95668115193886) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 12885524544) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 878297595049787416) (lf 1153059509154873452) (lf 99516339626117)) (node (lf 64325255864341) (lf 7822131139562495524888) (lf 9445804923614265196600) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 105564391178304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 65427854778423) (lf 9372081013107238862932) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 101715094462601) (lf 107212987695134) (lf 972854491231944716) (lf 101715094462601)) (node (lf 106115288703145) (lf 954846689524039704) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 963864884029276204) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 1044920335097200652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1044925283906158628) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 100060658950198) (lf 8560181045397803286550) (lf 10847144912193109418018)) (node (lf 96718788228421268288241712) (lf 9298023790048298139676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906709733) (lf 963869282746941492) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593097067773902854) (lf 3228009) (lf 1062957274601717828) (lf 9961593097067773902854)) (node (lf 1062952877763674252) (lf 14227767363) (lf 1062950674377408560) (lf 1062952877763674252)) (node (lf 12249124496039062568972) (lf 105563719991326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826438291535) (lf 9298122889031309770816) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 84022336846697872777953286) (lf 10201096216) (lf 9002749773083725561864) (lf 84022336846697872777953286)) (node (lf 134702322458773) (lf 7822194189957278826520) (lf 8707908145663846449220) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 14228455508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072827) (lf 1130480481410842632) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 11275624524) (lf 8560262104693537964044) (lf 1286299)) (node (lf 1548459) (lf 139648178307096) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 98967723868206) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 1130494775464869902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 1130531060959739942) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 105564055797824) (lf 8707691955289546227748) (lf 8486285992611741450374)) (node (lf 1663171) (lf 1144000075715428380) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 963870381587365942) (lf 7449927751) (lf 7449927751))) (node (node (lf 1543675923) (lf 3252619) (lf 1130531063107223622) (lf 1543675923)) (node (lf 131403384971407) (lf 16912449571) (lf 1071975465952673840) (lf 131403384971407)) (node (lf 16309199059) (lf 117658348077086) (lf 16309199059) (lf 16309199059)) (node (lf 1941737) (lf 1144052852273938504) (lf 1941737) (lf 1941737))) (node (node (lf 118208171532423) (lf 89620667236380) (lf 7969876220142187741192) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 7822230218754297856024) (lf 9445777909713082318918) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 810742495758942252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 1130511267736879112) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080563215) (lf 94563100811308) (lf 8707745986390446866446) (lf 2080563215)) (node (lf 4362575917) (lf 11275567132) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 95662746697774) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 1130534357884059662) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3178785) (lf 738675560972320788) (lf 90119)) (node (lf 999903581552459926) (lf 963864884029186092) (lf 9445624756539425865742) (lf 999903581552459926)) (node (lf 8389107765) (lf 774704902915325980) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 11677564974) (lf 8523603999) (lf 8523603999))) (node (node (lf 1122313) (lf 3342663) (lf 1130537658029604902) (lf 1122313)) (node (lf 128104447402149) (lf 13087801408) (lf 7969885242734605287460) (lf 128104447402149)) (node (lf 97926681115943860034904130) (lf 9371900838335818137628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 12214435894) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 3219847) (lf 1130537660177088582) (lf 14161191059)) (node (lf 1071952929991475342) (lf 17046683715) (lf 1099008059235991600) (lf 1071952929991475342)) (node (lf 48933972369477) (lf 1144001175227203614) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913395) (lf 1144030862041055308) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900690) (lf 963877533110681628) (lf 9445615746041636225032) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 9371756720948718764056) (lf 9076897071433748742214) (lf 105015777091751)) (node (lf 53332287348809) (lf 9297969755648862617644) (lf 53332287348809) (lf 53332287348809)) (node (lf 115457138711704186634616894) (lf 1130522262853320712) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597579) (lf 3440941) (lf 1153059503249293332) (lf 1597579)) (node (lf 319523) (lf 107214061273134) (lf 1153002877057630228) (lf 319523)) (node (lf 4362592311) (lf 6715425576528734748700) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1144009971320225838) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3539285) (lf 138004682096688) (lf 9597722763)) (node (lf 11745468587) (lf 5235114051) (lf 7969822193439333613606) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 963862689837924382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 197919140249672) (lf 139650191573046) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 86321931657363) (lf 10939334723) (lf 1130537662458789992) (lf 86321931657363)) (node (lf 12282388627) (lf 702645111196188696) (lf 9445624779629170049080) (lf 12282388627)) (node (lf 134705007239381) (lf 1144009974139043886) (lf 134705007239381) (lf 134705007239381)) (node (lf 134705544077493) (lf 786510) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5972893717) (lf 864780749256523806) (lf 9445777875628221857800) (lf 5972893717)) (node (lf 35737953542169) (lf 9298023787849274884120) (lf 9445804950002544263272) (lf 35737953542169)) (node (lf 761939) (lf 94563100852268) (lf 761939) (lf 761939)) (node (lf 17249067201) (lf 1130493675819008012) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 1130538756467507222) (lf 10000343173)) (node (lf 99517413499013) (lf 98961281540148) (lf 9076861015148939018260) (lf 99517413499013)) (node (lf 17114325175) (lf 819740900531290140) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1144013269854912564) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3440993) (lf 1153022670079524920) (lf 11610988683)) (node (lf 90673421238059478307651596) (lf 639043) (lf 9445705834526858215462) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 98966650126366) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484331) (lf 105559559356480) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822230220957885309074) (lf 878307490654584856) (lf 1153059509691744372) (lf 7822230220957885309074)) (node (lf 93091568025196665124454420) (lf 9371657641756916432920) (lf 8707755023276515573828) (lf 93091568025196665124454420)) (node (lf 65426915254343) (lf 11274928200) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323383) (lf 9372081014206750490710) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 119309428007061) (lf 1134993975838007326) (lf 7305793435686459179020) (lf 119309428007061)) (node (lf 864792845495992472) (lf 954846690329395224) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 9371900847131911159852) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 1130534357749841932) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 1130534359360454692) (lf 2617368583)) (node (lf 96218610196615) (lf 12214362166) (lf 8707908120375079010326) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 1144000075715379228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 138550545711156) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 3195245) (lf 1098986069473263684) (lf 10671480967)) (node (lf 34637904994343) (lf 14362632278) (lf 1044942872669356080) (lf 34637904994343)) (node (lf 61029271330887) (lf 86867861667870) (lf 61029271330887) (lf 61029271330887)) (node (lf 17114718439) (lf 138551351017536) (lf 17114718439) (lf 17114718439))) (node (node (lf 118207768879251) (lf 878288799225069596) (lf 891787497708060680) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 9371720692151699734552) (lf 9445804930211334963268) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 16912810108) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558125) (lf 698140414741495816) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946329101) (lf 783720897659125804) (lf 9003074034455920082956) (lf 1946329101)) (node (lf 1564827) (lf 7084261378811794538524) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 100067235512366) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 1130511268139532302) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 137998641790996) (lf 77978150488493595035746308)) (node (lf 4362330141) (lf 11544059948) (lf 9445705821332718682126) (lf 4362330141)) (node (lf 12953559221) (lf 774704904257503260) (lf 12953559221) (lf 12953559221)) (node (lf 139652943757470) (lf 963865983540903982) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 9740205143286557491204) (lf 3457357) (lf 101165472088112) (lf 9740205143286557491204)) (node (lf 101716168319113) (lf 1144019866924613667) (lf 8560262117887677497380) (lf 101716168319113)) (node (lf 97926681115943859833552900) (lf 9371909845535072895004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 12214452278) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3441021) (lf 1130531064315183192) (lf 1220629)) (node (lf 35737416622125) (lf 5829873772398985314328) (lf 1108019656671526960) (lf 35737416622125)) (node (lf 64327403610133) (lf 783720904437121068) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 786508) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 10469531676) (lf 8781541966586139164680) (lf 1253401)) (node (lf 135801968418967) (lf 7896026202248525037592) (lf 8781695132953935151192) (lf 135801968418967)) (node (lf 53332287332377) (lf 7822239236948668891180) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106334) (lf 1130533257969762312) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3408175) (lf 137998776008726) (lf 1089541)) (node (lf 1466531) (lf 95663954616366) (lf 7305793440084505690132) (lf 1466531)) (node (lf 4228309039) (lf 810733700068573212) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 819754093328646196) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3473751) (lf 138005219033136) (lf 13624270987)) (node (lf 15772016811) (lf 117653516156995) (lf 8707745999584586399782) (lf 15772016811)) (node (lf 117661100425350) (lf 7084324430306089467934) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449976939) (lf 105559559307328) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 711652308504789016) (lf 1130534364192292972) (lf 117108525670547)) (node (lf 1482805) (lf 6346391613663047041048) (lf 9002983986652628320312) (lf 1482805)) (node (lf 134704738771093) (lf 12080971828) (lf 134704738771093) (lf 134704738771093)) (node (lf 1103514964915290292) (lf 17046683726) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410057) (lf 107212987498526) (lf 9445840926023005159432) (lf 3825410057)) (node (lf 1405158271937314840) (lf 1143997876692123672) (lf 9445831973799331790956) (lf 1405158271937314840)) (node (lf 778315) (lf 94563235102764) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 828747552983023628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 137999715532836) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 12080144436) (lf 7969822184643240591382) (lf 6641602578041397330052)) (node (lf 9371810785588483047582) (lf 864776895194464284) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258149) (lf 1135006070465986612) (lf 7047258149) (lf 7047258149))) (node (node (lf 11611119757) (lf 3539297) (lf 1130512371275055172) (lf 11611119757)) (node (lf 130303739125901) (lf 139646433083459) (lf 9445795906519405789222) (lf 130303739125901)) (node (lf 5302214667) (lf 100066161770526) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 7896161332227578953792) (lf 15906676909) (lf 15906676909))) (node (node (lf 17044108140563) (lf 83568118751256) (lf 5534689829625983565832) (lf 17044108140563)) (node (lf 134702322573477) (lf 6420241640352802766872) (lf 9445624786226239815748) (lf 134702322573477)) (node (lf 47834326425623) (lf 138549740404808) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050111280234678) (lf 139654889193596) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 972878684850667668) (lf 107213927809068) (lf 9002893890470824935436) (lf 972878684850667668)) (node (lf 499739) (lf 963853889584152600) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 11543511084) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 1152998479011733516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 137999849750566) (lf 4765048839)) (node (lf 127004935774343) (lf 105558217089088) (lf 9445840933719586553878) (lf 127004935774343)) (node (lf 1597507) (lf 10469605404) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 864791189248278582) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3244399) (lf 1153029265336860699) (lf 783713206178758790)) (node (lf 61026184060943) (lf 1335392) (lf 972886377069330480) (lf 61026184060943)) (node (lf 12322920488879339945998) (lf 954849988058923038) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040960233) (lf 622664) (lf 16040960233) (lf 16040960233))) (node (node (lf 100615582834823) (lf 878296495806578716) (lf 1152996279987863560) (lf 100615582834823)) (node (lf 31339772698647) (lf 7895990173451506008088) (lf 8781623065464292442182) (lf 31339772698647)) (node (lf 135804653068487) (lf 7084333445201925619756) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852565098911132447113276) (lf 747682759421771784) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 819749694678155308) (lf 7969741115451901263886) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 711654509474201628) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 864786791201767470) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 1130522263255973902) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 891797948303196180) (lf 1335429)) (node (lf 6510092319) (lf 1144008871808360492) (lf 9445804900524521013262) (lf 6510092319)) (node (lf 12685058221) (lf 6715398554930970476572) (lf 12685058221) (lf 12685058221)) (node (lf 8657838169) (lf 116559910174766) (lf 8657838169) (lf 8657838169))) (node (node (lf 11342520455) (lf 3440975) (lf 138001997414448) (lf 11342520455)) (node (lf 828755251310133384) (lf 116561319460936) (lf 8707908128071660404772) (lf 828755251310133384)) (node (lf 1026937276495052932) (lf 138548935098396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 9371900852629469298742) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509587) (lf 3359103) (lf 1130537661385048152) (lf 46731190509587)) (node (lf 167130062790702) (lf 6641530511643681980440) (lf 7969876246530466807864) (lf 167130062790702)) (node (lf 102762974726248130400632852) (lf 963864889532268588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 1144052852273938508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910025) (lf 1144000075715338268) (lf 8560262102494514708488) (lf 1677910025)) (node (lf 9076653869361651925142) (lf 9371765728147973521432) (lf 9445795934007196483672) (lf 9076653869361651925142)) (node (lf 119311441764505) (lf 9371765739143089799212) (lf 119311441764505) (lf 119311441764505)) (node (lf 9408965512754617893054) (lf 1107970729612066824) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 891797948437413910) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 1135002771931029550) (lf 7969885233938512265236) (lf 10773348927598900822020)) (node (lf 8523341871) (lf 98966515908636) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 864790089602433076) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932939) (lf 3391835) (lf 891813891691561016) (lf 42333143932939)) (node (lf 26941055131685) (lf 622659) (lf 8560181054193896308774) (lf 26941055131685)) (node (lf 48933166964805) (lf 94568603549726) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 954868679756578880) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 878296495538143256) (lf 1108015261108060268) (lf 99516071190661)) (node (lf 64324987412517) (lf 7084261376612771282968) (lf 9003074058645175894072) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 100066833203254) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975260759) (lf 14227865684) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84122774184073) (lf 954849988058832926) (lf 7969732107153134878732) (lf 84122774184073)) (node (lf 106115288719529) (lf 10201169944) (lf 9445840982098098176110) (lf 106115288719529)) (node (lf 1827037) (lf 1135001672419475500) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 1130512367516958732) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 1130512369127571492) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 878307492667850806) (lf 8707745990788493377558) (lf 8412526040113556504708)) (node (lf 70922862534705) (lf 7896071240443822080028) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564549) (lf 1135006070466002996) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3342691) (lf 1130522266879852612) (lf 25840603750411)) (node (lf 846771849111306380) (lf 116554675683395) (lf 882806686598234160) (lf 846771849111306380)) (node (lf 59928551661581) (lf 7822284265248361283614) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 9371900858127027437632) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 89620398997528) (lf 7969669054559328321544) (lf 47832447000599)) (node (lf 134702591025317) (lf 774702703623634968) (lf 9002983993249698086980) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 11275075662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056315) (lf 130852286586990) (lf 2056315) (lf 2056315))) (node (node (lf 237595) (lf 107215269986368) (lf 8707754992490189996044) (lf 237595)) (node (lf 94905178124558540946620442) (lf 10201333784) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 9372080991117006307372) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 738675560569667598) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 1130512369261789222) (lf 13355786375)) (node (lf 127005875298439) (lf 954868679756505152) (lf 1153011673150652452) (lf 127005875298439)) (node (lf 680003) (lf 963856087936253980) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 105565330604086) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155209) (lf 3195253) (lf 972886381565771846) (lf 1155209)) (node (lf 91277957943850287122169870) (lf 138546787385411) (lf 1153030364848504880) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 1144001175227056158) (lf 5839167571) (lf 5839167571)) (node (lf 1958121) (lf 786504) (lf 1958121) (lf 1958121))) (node (node (lf 118208171532435) (lf 878301993364799516) (lf 8560117987306438590472) (lf 118208171532435)) (node (lf 34638307581975) (lf 7084360455804573614104) (lf 8707908146763358076998) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 7895990184446622285868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131196) (lf 828747552714588168) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282651873420) (lf 94568939323436) (lf 7305793436785970806798) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 783718704608559132) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 105564793733166) (lf 6510338127) (lf 6510338127)) (node (lf 3473693) (lf 1062934733740933134) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1130531059751780372) (lf 1335431)) (node (lf 6510092313) (lf 107214061240366) (lf 9445471637450629873684) (lf 6510092313)) (node (lf 16980091053) (lf 7822203199355556839452) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 9298122879135705120814) (lf 827459) (lf 827459))) (node (node (lf 92919001325701) (lf 3375445) (lf 138004279394352) (lf 92919001325701)) (node (lf 1044936279962468488) (lf 1597512) (lf 9445840941416167948324) (lf 1044936279962468488)) (node (lf 56630151028807) (lf 783718704742776862) (lf 56630151028807) (lf 56630151028807)) (node (lf 197919140266084) (lf 9371909859828724056118) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 46732801187861) (lf 3473791) (lf 1130533264412213352) (lf 46732801187861)) (node (lf 7717953587) (lf 702645109854011416) (lf 9445615772429915291704) (lf 7717953587)) (node (lf 134704738771155) (lf 819750800967778350) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 117654187327566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48929945346057) (lf 774708756708950046) (lf 9076770936559321677832) (lf 48929945346057)) (node (lf 1515577) (lf 7822284261949826400280) (lf 9445831962804215513176) (lf 1515577)) (node (lf 119311374647448) (lf 7896071249239915102252) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023611969) (lf 698136016963354636) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 1062934734277804054) (lf 2483200005)) (node (lf 125905692598437) (lf 1144009971319988270) (lf 9002983966861419020308) (lf 125905692598437)) (node (lf 12953575583) (lf 819740899189112860) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 105565196386356) (lf 1990851) (lf 1990851))) (node (node (lf 9887652997285959254020) (lf 3539291) (lf 1062950677531951160) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 139646433067075) (lf 8707836071577133973542) (lf 59926672416781)) (node (lf 48933166964745) (lf 7084360459103108497438) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792478797) (lf 1135012667535753280) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108525670533) (lf 810737553325326360) (lf 1130538762373087342) (lf 117108525670533)) (node (lf 64324987297813) (lf 7895918115857467949080) (lf 9445831945212029468728) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 105564391342144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 14362083414) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119307280507017) (lf 10940039198) (lf 1098955282677366796) (lf 119307280507017)) (node (lf 106115288703129) (lf 963853888912998424) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 94564443078700) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 1130531059214909452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1130531060825522212) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 100060793167926) (lf 8707754997987748134934) (lf 10847144907794593103878)) (node (lf 141300197744825) (lf 9371810766343270563868) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 117659824472116) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593105863866925062) (lf 3260777) (lf 1130533261996294212) (lf 9961593105863866925062)) (node (lf 8707709974640019669132) (lf 14228676692) (lf 1098979471933243440) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 9298023791147809767454) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438094895) (lf 9371909865326282195008) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84023517438318590189256710) (lf 13087473688) (lf 9445471630853560107016) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 7895981166252251250712) (lf 8781695121958818873412) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 14362673238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 698136016694919176) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 1376419) (lf 8707836057283482812428) (lf 1302683)) (node (lf 1548443) (lf 9372080980121890029592) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 7084369475098456277038) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 85221681004558) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 1062940781927301158) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 105559559266368) (lf 7305793448880598712356) (lf 8486322021408760414342)) (node (lf 1728707) (lf 7896161312436369653788) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 12214403126) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422740499) (lf 3277175) (lf 1062958374113345606) (lf 3422740499)) (node (lf 131404458746023) (lf 16912769148) (lf 1108004263508508720) (lf 131404458746023)) (node (lf 14295916691) (lf 9298122870339612098590) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 117653516173388) (lf 2105581) (lf 2105581))) (node (node (lf 118209782210711) (lf 107212853280796) (lf 8560172030501967134728) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 7896017195049270280216) (lf 9076861042636729712710) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 810742496027377708) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 891797947497889800) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 107213927055404) (lf 7969885230639977381902) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 6420241642551826022428) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 11677532206) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 1130538755930636302) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155655) (lf 3244321) (lf 747682760227078164) (lf 155655)) (node (lf 999903581552459918) (lf 94568939520044) (lf 8560262105793049591822) (lf 999903581552459918)) (node (lf 4094009373) (lf 774704903049543708) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1135002771931103278) (lf 17114587351) (lf 17114587351))) (node (node (lf 1188963496369373188) (lf 3375437) (lf 1130538757541249062) (lf 1188963496369373188)) (node (lf 101716168335497) (lf 1135012670153392192) (lf 8560181053094384680996) (lf 101716168335497)) (node (lf 97926090784102505085681668) (lf 963856088607408156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1135007169977614390) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3375485) (lf 1130538759688732742) (lf 12013723795)) (node (lf 1071961176664260750) (lf 17047249022) (lf 1108015258624950320) (lf 1071961176664260750)) (node (lf 64327403610195) (lf 138549069316126) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679251) (lf 117654187327564) (lf 7852679251) (lf 7852679251))) (node (node (lf 7896026202252887867526) (lf 85768349966364) (lf 7969885227341442498568) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 7084369463003828371480) (lf 9445831952908610863174) (lf 101717107859607)) (node (lf 53332287348761) (lf 9371756731943835041836) (lf 53332287348761) (lf 53332287348761)) (node (lf 115457138711704186097745982) (lf 1044920334828765192) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1335443) (lf 3457325) (lf 738675561106538518) (lf 1335443)) (node (lf 1351843) (lf 107214061289518) (lf 7231952420594004721684) (lf 1351843)) (node (lf 4362592303) (lf 7084360458003596869660) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 138550143057966) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3359063) (lf 134150821412912) (lf 11476770955)) (node (lf 11611234443) (lf 13086867532) (lf 7305793449980110340134) (lf 11611234443)) (node (lf 98531217821735768159698950) (lf 92369580720158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257833) (lf 105558217130048) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516071190675) (lf 734172511369134104) (lf 1130538761970434152) (lf 99516071190675)) (node (lf 16308953267) (lf 85772107743256) (lf 8560262128882793775160) (lf 16308953267)) (node (lf 121510599237781) (lf 98967321378868) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980628) (lf 138546787385422) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759285257) (lf 864777994370547742) (lf 9076861008551869251592) (lf 31337759285257)) (node (lf 1405158271937331252) (lf 9371810764144247308312) (lf 9445840978799563292776) (lf 1405158271937331252)) (node (lf 761931) (lf 954857684640268332) (lf 761931) (lf 761931)) (node (lf 17249050817) (lf 747682759690207244) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 1153059503383511062) (lf 11074084997)) (node (lf 125906229502117) (lf 98966986031156) (lf 9445795896623801139220) (lf 125906229502117)) (node (lf 12819226783) (lf 100066027552796) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 954862082686812212) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3473761) (lf 1153059505665212472) (lf 95118293049483)) (node (lf 90673421238057828838834188) (lf 1597518) (lf 8707908129171172032550) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 9371756724247253647390) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 12885540928) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230218758660702340) (lf 89620398800920) (lf 1153056753127964699) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 774711505085366296) (lf 8781541999571487998020) (lf 101716973740197)) (node (lf 48934106488855) (lf 117659019165768) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 16912449632) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119309428007049) (lf 1135014319085289502) (lf 7969876222341210996748) (lf 119309428007049)) (node (lf 833265998702641304) (lf 116558433779736) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1728715) (lf 963864884700430380) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 1098963530625744908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 1153011674963247140) (lf 4764852231)) (node (lf 127005338443943) (lf 13087719478) (lf 9445777883324803252246) (lf 127005338443943)) (node (lf 140750441922748) (lf 954848888547278876) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 139650057355316) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 3244397) (lf 1130537660042870852) (lf 11745222791)) (node (lf 26941189316623) (lf 14362001475) (lf 1062957271447273520) (lf 26941189316623)) (node (lf 61028197523471) (lf 10603823134) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911023) (lf 139650862661696) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301511) (lf 92369916755996) (lf 972852292208689160) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 7084333434206809341976) (lf 9445831951809099235396) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 17047027838) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658419772) (lf 1130485978969063432) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6241361941) (lf 878297596391964716) (lf 9076861010750892507148) (lf 6241361941)) (node (lf 2056383) (lf 711654508132024348) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 9371765740242601426990) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 891797947900542990) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 882786895388696596) (lf 1106053)) (node (lf 6509813789) (lf 11543273516) (lf 8707908115977032499214) (lf 6509813789)) (node (lf 12953559213) (lf 94568469331996) (lf 12953559213) (lf 12953559213)) (node (lf 6510338137) (lf 95663954706478) (lf 6510338137) (lf 6510338137))) (node (node (lf 1188989885655097350) (lf 3490125) (lf 107762541953072) (lf 1188989885655097350)) (node (lf 128105521160357) (lf 1144019866924638272) (lf 8707836070477622345764) (lf 128105521160357)) (node (lf 125358554259650) (lf 10469769244) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911047) (lf 954863183003811894) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944596496403) (lf 3473789) (lf 1062968269717995608) (lf 15944596496403)) (node (lf 1369129474381430828) (lf 756690509505986584) (lf 1153055653616320560) (lf 1369129474381430828)) (node (lf 64327135043605) (lf 864785697729937452) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 139646433230924) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910037) (lf 13087506460) (lf 9002902895471056437256) (lf 1677910037)) (node (lf 135801968320663) (lf 819738701508034584) (lf 9445777919608686968920) (lf 135801968320663)) (node (lf 48933972287513) (lf 7896026213243641315372) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099734106302) (lf 1071941932593037320) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 872488965) (lf 3457327) (lf 1130504671606538262) (lf 872488965)) (node (lf 1351717) (lf 11678277678) (lf 7969876226739257507860) (lf 1351717)) (node (lf 4228309023) (lf 7822230220953321111580) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 819754093462863924) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 140754333728816) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 6443073603) (lf 9002893904764476096550) (lf 15771984011)) (node (lf 126457193447558) (lf 774706002426953758) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040960235) (lf 12885491776) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 878288798956634136) (lf 1099008061853302892) (lf 86321931657349)) (node (lf 31339638579237) (lf 6420178589958019465240) (lf 9076770962947600744504) (lf 31339638579237)) (node (lf 121510330671253) (lf 864791195288076342) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 117661971955796) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5972893705) (lf 86866519416862) (lf 8707529812508821061644) (lf 5972893705)) (node (lf 106115288719541) (lf 83568118824984) (lf 9445840980998586548332) (lf 106115288719541)) (node (lf 680011) (lf 954857684640301100) (lf 680011) (lf 680011)) (node (lf 3195139) (lf 882790748511567884) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 828752501791981604) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 13087703092) (lf 7305793441184017317910) (lf 8412526040113757855906)) (node (lf 1581121) (lf 864776895462899740) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1144013269854945332) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3162467) (lf 972885277557686299) (lf 95118293049477)) (node (lf 103915460010125) (lf 139651063988302) (lf 9445804913718660546598) (lf 103915460010125)) (node (lf 15772246155) (lf 9297978755151535980574) (lf 15772246155) (lf 15772246155)) (node (lf 16980484269) (lf 954868680561950784) (lf 16980484269) (lf 16980484269))) (node (node (lf 17044108140551) (lf 954852741401444376) (lf 6789068426640514777096) (lf 17044108140551)) (node (lf 103916265447589) (lf 6641602569237720039448) (lf 8560262135479863541828) (lf 103916265447589)) (node (lf 65426781003799) (lf 139649252048968) (lf 65426781003799) (lf 65426781003799)) (node (lf 1112522164304265398) (lf 137998641618964) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667656) (lf 95668787241006) (lf 9445615748240659480588) (lf 972878684850667656)) (node (lf 1007677) (lf 117657945423896) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 1144008871808598060) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 1153059502712422412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 882796796832153638) (lf 9597689991)) (node (lf 100617059360903) (lf 107215269232704) (lf 7969741127546529169444) (lf 100617059360903)) (node (lf 565315) (lf 1134992876326453276) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 7822284278442500816950) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722761) (lf 3285391) (lf 1153029267149291588) (lf 9597722761)) (node (lf 25841409253391) (lf 786499) (lf 1044943972181000240) (lf 25841409253391)) (node (lf 12322920488879339913230) (lf 963857187447881758) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248936173) (lf 639048) (lf 17248936173) (lf 17248936173))) (node (node (lf 118207768879239) (lf 783715955829489692) (lf 7231952413996934955016) (lf 118207768879239)) (node (lf 65424767508519) (lf 95667712540696) (lf 9002983994349209714758) (lf 65424767508519)) (node (lf 135804116066455) (lf 783720898263105580) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 1130494775062216712) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846763051944411276) (lf 864785697394393132) (lf 9445480641351349747726) (lf 846763051944411276)) (node (lf 1400987) (lf 86871887822876) (lf 1400987) (lf 1400987)) (node (lf 138553297895580) (lf 7822284274044454305838) (lf 138553297895580) (lf 138553297895580)) (node (lf 3375389) (lf 1044920335231418382) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1130512368053829652) (lf 1597573)) (node (lf 4362313753) (lf 810743594935025710) (lf 7969669061156398088212) (lf 4362313753)) (node (lf 12685058205) (lf 7084333436405832597532) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450695256) (lf 9298113871936450363438) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 92919001325703) (lf 3457359) (lf 118757658394672) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 117660831105096) (lf 9003074047650059616292) (lf 1044936279962468516)) (node (lf 1026937276495052932) (lf 139648446742556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 963870382258569270) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3383707) (lf 1130538760896692312) (lf 29139004497941)) (node (lf 167130062790700) (lf 6715317487938654404632) (lf 8560172056890246201400) (lf 167130062790700)) (node (lf 102762974708232082422267924) (lf 94569275064364) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13724936101522781798484) (lf 14227767374) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3825410071) (lf 1144021518205829148) (lf 8707836055084459556872) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 864774696171208728) (lf 9076870059731589120088) (lf 9076626847213796245654)) (node (lf 14564376788) (lf 864785691555921964) (lf 14564376788) (lf 14564376788)) (node (lf 2105473) (lf 1130538755527983112) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1130512368188047382) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 1135014320159031342) (lf 8560181044298291658772) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 9371756723147742019612) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 864790089736650804) (lf 1990891) (lf 1990891))) (node (node (lf 42334217674763) (lf 3440987) (lf 1130512370469748792) (lf 42334217674763)) (node (lf 24741897609229) (lf 1597516) (lf 8707755006783841157158) (lf 24741897609229)) (node (lf 57729259987013) (lf 783713201815928862) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 963875879145537600) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 783715955561054232) (lf 1108015258960576620) (lf 117108257235077)) (node (lf 31339638464533) (lf 711652309108768792) (lf 9076861034940148318264) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 12215189558) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 65428660084791) (lf 138552693194836) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 101715094462613) (lf 89620801650718) (lf 9002749775282748817420) (lf 101715094462613)) (node (lf 106115288719513) (lf 1134990677303197720) (lf 9445840985396633059444) (lf 106115288719513)) (node (lf 1810643) (lf 1144008871808434220) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 972862741059141644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 972867689868099620) (lf 7231862348606289805445)) (node (lf 1368103) (lf 100066497462326) (lf 9002893895968383074326) (lf 1368103)) (node (lf 8657575993) (lf 864776896805077020) (lf 8657575993) (lf 8657575993)) (node (lf 7852564517) (lf 954862083492184116) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863667727) (lf 3178857) (lf 1044942876092203076) (lf 43433863667727)) (node (lf 1062952877763674276) (lf 116561319559252) (lf 891813885987192880) (lf 1062952877763674276)) (node (lf 12249124504285601153092) (lf 7896071241543333707806) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826438324303) (lf 963875879816708160) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47832446984211) (lf 107212585041944) (lf 9445408580458776805384) (lf 47832446984211)) (node (lf 134702591025301) (lf 774702703892070424) (lf 9076770969544670511172) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1376334) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024123) (lf 138005084799003) (lf 1024123) (lf 1024123))) (node (node (lf 253979) (lf 11275624520) (lf 9076689873965052117004) (lf 253979)) (node (lf 1564861) (lf 1143997876692320280) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 810743595539005486) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 1130493675953225742) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 1130522264866586662) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 963877535526600768) (lf 7231952429390097743908) (lf 6715398561535624495238)) (node (lf 1614019) (lf 85768350056476) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 9298023804341949300790) (lf 7047274567) (lf 7047274567))) (node (node (lf 9530605704) (lf 3277173) (lf 1130522267014070342) (lf 9530605704)) (node (lf 91277957943849737030778894) (lf 138551552344160) (lf 1044953867785797680) (lf 91277957943849737030778894)) (node (lf 102158438002440724053245970) (lf 116558836432926) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105583) (lf 16912449608) (lf 2105583) (lf 2105583))) (node (node (lf 118209782145171) (lf 864776894858919964) (lf 9445561702846107680776) (lf 118209782145171)) (node (lf 65424633159703) (lf 810731500911099928) (lf 8781695123058330501190) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 783720899605282860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345000124) (lf 1130504670667014152) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414155484147122316) (lf 107213927022636) (lf 7969876223440722624526) (lf 8117414155484147122316)) (node (lf 1548349) (lf 864783497901375516) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 9298023799943902789678) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 1130533258372415502) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1062934734143586324) (lf 1597575)) (node (lf 1297089473536049180) (lf 95662612267043) (lf 9002758786880050085908) (lf 1297089473536049180)) (node (lf 16980091037) (lf 7895990175650529263644) (lf 16980091037) (lf 16980091037)) (node (lf 843811) (lf 9371909855430677545006) (lf 843811) (lf 843811))) (node (node (lf 11342651529) (lf 3391829) (lf 129752774836272) (lf 11342651529)) (node (lf 1044936279962452104) (lf 138546787188803) (lf 972868784883105830) (lf 1044936279962452104)) (node (lf 43435608825863) (lf 864783498035593246) (lf 43435608825863) (lf 43435608825863)) (node (lf 1621353597059760200) (lf 12214599734) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 1071984265065775208) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 702645109988229144) (lf 7969885253729721565240) (lf 12282405043)) (node (lf 119311307530389) (lf 95668786495534) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 14362001486) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846103) (lf 774706001822973982) (lf 9445705818034183798792) (lf 48932092846103)) (node (lf 35737953558581) (lf 7896071238244798824472) (lf 9445840970003470270552) (lf 35737953558581)) (node (lf 14564376728) (lf 864785692898099244) (lf 14564376728) (lf 14564376728)) (node (lf 70926889394241) (lf 698139315498287116) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 1130533258909286422) (lf 4630683653)) (node (lf 99517145063557) (lf 864790088998453300) (lf 8707908119275567382548) (lf 99517145063557)) (node (lf 17114341567) (lf 819740899323330588) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 9371810779537410097204) (lf 1990819) (lf 1990819))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 1098979471933243419) (lf 9887797112474035109892)) (node (lf 59926403915789) (lf 116553870327875) (lf 8781623047872106397734) (lf 59926403915789)) (node (lf 57729259986953) (lf 810734799445983262) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 1144019866924712000) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 819744752580083736) (lf 1153059509289091182) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 711652310450946072) (lf 9445840952411284226104) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 12886278208) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310421719) (lf 1144031961552781398) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119309428007063) (lf 10603749406) (lf 1152998479011119116) (lf 119309428007063)) (node (lf 101716973658265) (lf 10201186328) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827027) (lf 11543363628) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 1062934733606715404) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 1062939682415673380) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 954863182198366262) (lf 8560262110191096102934) (lf 10847144912192639614982)) (node (lf 141300197728441) (lf 954848888547246108) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 9371909858729212428340) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593105864873598982) (lf 3309929) (lf 1071964473856475204) (lf 9961593105864873598982)) (node (lf 1062952877763625100) (lf 1135023662652096579) (lf 1107986671322202160) (lf 1062952877763625100)) (node (lf 100344827939107644646129676) (lf 10603790366) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 12885688384) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517546404981246148614) (lf 1134996726496591896) (lf 7969741112153366380552) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 774702705234247704) (lf 9445777908613570691140) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1376352) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056435) (lf 1130481580922486792) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 1597608) (lf 9076770938758344933388) (lf 1269907)) (node (lf 2056381) (lf 756691609286066204) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 819750794927980590) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 137998239137806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 1130533259983028262) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 107215269396544) (lf 7969876235535350530084) (lf 8486322024707295297670)) (node (lf 1613893) (lf 954848889352650780) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1144014369366540342) (lf 7986798663) (lf 7986798663))) (node (node (lf 5570224147) (lf 3342711) (lf 1130533262130511942) (lf 5570224147)) (node (lf 131403384938639) (lf 16912449603) (lf 1153040260453302320) (lf 131403384938639)) (node (lf 14430134419) (lf 9371909846634584522782) (lf 14430134419) (lf 14430134419)) (node (lf 2105577) (lf 639052) (lf 2105577) (lf 2105577))) (node (node (lf 118209782145159) (lf 107212853313564) (lf 8707745983091911983112) (lf 118209782145159)) (node (lf 93696104730988573316399126) (lf 810731502253277208) (lf 9445795924111591833670) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 7896017206044386557996) (lf 53332287348821) (lf 53332287348821)) (node (lf 70927023792239) (lf 1130512367248523272) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 105014031999119) (lf 94563235029036) (lf 8560181040999756775438) (lf 105014031999119)) (node (lf 8389140541) (lf 6641602571436743295004) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 1144009971320029230) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 1152999578522574862) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p38900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151c5d4552d8cfe1544252552baa120184a94c8df011a549e45f87cc896306f403880a087331a4c03a84b0872f0e5c1f08398aa4b018c0fd815caa471974355549b8446526aa8bc2252a2d548621f9404aa3f0894173825d01b2547640c87df91f61f7aa8dc013001e0602a8cc22504ba531c04655178cf201a412f44ab88f212aaa8ac15f103623bc3f6436780f612ba1b1c36707b20d8aa12c0812849544e0b586090ae9544609985eb0a7135a62b184aa9ac7358c3cf879d1ad1358e6b0879b1ac506262dd85b5088a1e420c2c18900360612a87c227009a0932a86c10102811cc638a8c808e571cc4314872aaa17243c413c8f3104d542633b86a0aa0f0a8c17a55058cda0952a81c38f07160a5a290c5210ba154063848728a9ff1c24a7ec6690e5109fe221844704fd53ee2208390a9f304040c153d385ea1d649e954f790ca2382119c22300720afc11954f58202051aa79c75d0eb61ea23a8c7090e591d363a686310ea14fde0ee93f70ba1538e09694e2a9e308a4a77c69504fd53b621d943ca9d70f6c1f18466a9d32484431c3d510de218aa73c37d29cb246c426c9011099125e23b8669092e17ac29993baa9c717ac9dd54e18e961d241c7857283eb076c0fa54df89f61c4247ac90511e9537611582a7005552de03094b6a9b74f2c1e08140a9b30dbc12f54d788761182a6ac01d0c85534e34184a388e2128aa68c4770926004426854cf88e201b425248f7901e23bc47b54cd84521a4432154cb844a06541bb80872993097ca63d3d70f895316143869100e609eaa61c08b1017202ca60c9050f8d52fe46d883991f620e2a5ec69f04ba52ee9eb88d6a973240c41a54b788e2128c04594b590fa240c3e254b3854a0c02a58c511295f2434450c901114152b623b94ab80921252a54c6430ebe1c342e854a7884e116a244c46f0911529623884a0a947240c43e54a186de34c2a4fc22304651d9e3ab8766a007400c7b2818f1ec1400e0d08195200552763af870b0ba1526e19b864d007a08d2a4cc64b09821a82429c3a9102a240c42954978e461ddaa4ac1010285524e26485d709b15246305844b0f254f7622193dca91f1d7430387470f2121ae38f871b0c85169e20486bf0ed5138646488cb10d508160ee820489b7136c2d384e08ef317542c5861688d710fc3c941498eb61ddc3bc87090cc6190a0a2c14500260522234c46b07ae11a2a46c0530921522e3e387b1801a1ec43d754898d6a1342259c07f096515be48a88c0896711e42b786930965521e32f848ea90b08a41c3828904f9520e33986a2a9031934119545f88f2517aa3fc4450f1d51f6296859aa8f7158c258461b8e7a186c350545b8e120e2c3a7400980120004a2d5479864e0fd2a3bc4790d1212c242ad46710a951d601081829163240c46b47b58f6a22c42c9545783b6515aa39c101030d1e563ae8794a8e3237442bc8ef10ad518e23c9462a8df11dc1138055005551b61a6835907e951ae15282d48fcb24143f24ff99ff63fe42e854698cda01542494879917e21e2a33c90510155196384874ea8c7159425654618d12514aa2fc5650961517608183f490270404028835b028d1eee3dd8812815f0784057545b8c961a84a0c848aa8b323bc45854578ba20f7c0fb545588f212b2a29c479095d514634b8302a89711e4a2553d5847600aa3ffc7bf0ffd225e9ea8896a89f50ac483544d8eba09fc34886950f29512e34b84aea8931a5413e5447845209faa22c1010301510e20d81f29123224448b88c0a88304f4096802aa87f04a409b802aa87b0a9418341f38bd607caa1dc479096550e623c8697096550de114869704fd50d62088466a8671b3c16d543190ea1f5647d87d4a85f104c233542d8bd604cc29f541f83b6507aa15c91711211f9e47787e691cf23ec47348478e121c9a3e1c7c3108d50a63ad8778a84f241443954258d2e09f2453c917114d508e3f888c28f7f1efc44b48239216208a457c8a7122e241a455c8cb115d1ef63de88aaa84321344808894a82f076ca0b541f882207d2a0ec879117e2042a0bc5ed282d1e3e3ae878ea8370024000864b09121a84a0cc873120a2362a0bc41f03e9505642089011219504e1528302a82318943a5540f8f822442a06c68d0e95502e48a8906a813103c230540787821182a02c3bd2791500e1cd83e906155006115822d07e94ffe15282daa7fb05c40e553fb87b60c0a9f0c75727c14f9621293e48fe3242c3f853f98472105416a53f78212081241fc90b107d4fd623d847d0ba14fce27a8556a7e30c7c9f7c2a5082a0fd29f6c90910d14fae20b813127754fa60fa81f1082e051a9f3c2f507a60df29f2c31b06f94f8e1dc81cea7c3179c3b453df827207429eec1dd02d208129edc66909294f6640493d792062052467c92108b621b63e1886c90671f0c41947ad8f5a233c31153d3a7a61e1a9eac8f312394f4e48e882f91e620ba415c91710554f46080802a840f07741034909921624223fdc9170ff54f3e48f88019196200248ac91712294f3605882daa7970eec9e4c40d08c14f1e20a82d6a78b188c46b8903119d4f0e48a891710cd4f062fa85f919e51f063e087f6a77f18dc313841f0bda4eec0f9877b02621cb20f9c1db026607ca9dec6370c5e0774102816b02d21d3a9ddc1db03e54ee635c83ef0ba1) (ReplayFast.packedGroup 6 0x123245dc39f27c907f60eb81fc84c308941304259844a0962252c47109490976112825c84b7089412d47838eb21e0a3c4c7590f111e163ac87848f031d643c047698eae1da2253c471094d1dae3ab876a8f0f1d643c3486f8982578a401c86f10051fe643787f890bf232c42f488f91962322432c8cb111d1ee643287b88f9f21943e747b7917e1eda441c8bf11051f8645f87e08fb322fc3ec488d91e62232420c90110812176485885c8f67242c3d948899216222244dc9171135212648b8848917323bc47e480791f6201a3e9c9050fa51eae48187aa8c47235431148b791a6188a2d9c8bd0b6522d645b85b2916722e42d9489b916616ca42fc8bb0b65217645a85b289ef226c27b43d590be0f523d9c85d07a900363d9800c8f571eac00647b78f6e00323dcc7b90019562e0ed958aabd71a3c255559580ce5652aabc06d2aad55b625e956c86cf11e41b3427f845209faa82c2272a09531611494c4a9bf1d7ca6f42338ca608caa69c06d29a5522623d9488a91b11dca4655e988765022235c75d08d5518e03f9462a90f11dca43545f80fe517a085c1df02151c463af8710856308ac158478d8eba1e323c8c75d0f211e4e3ae879284f708a413d4279845209e2268c47b09a107be0ed81ee83e3076c0f841f783b607da12ac22704a9094e1138252849f089c1274251844e094213bc22904ed124623b84908d731d8435c47778eb61dda3bac75b0ee91dce3ad8772865708b4195450188fa1402126c2270499080e0ee820284130774104420183ba08023bdc75b0ef54f8620593e0892711dc249448f88ee123aa24c07d2891521603e9484a91f1114a4754918eba5242a1bc081286d51a623b9468abcf0f1c20683c8894319dc23895410941579627c8570ab9f0584015553781c200aaa5dc4c12b9d0b7e143942484bf19e411294bb04bd0b6616c83db05bd21862d983d510c222ea47cc4c12a6d1ebe3499452895b11e42a084ac8c43236446b890512061ebc47c800d0c421cf2a38c455075651c435255e3807e54daaf0c0752bbf1a3ca2948b180ea512a1ccc4790ac60e6240ac677102a22c4a8455dd8cca56029f8c44127e1576e41c83148fef1fdc1ea886191962182aecc2b30179575e196814690fb01cc1439566903f219440f4815844a11c440a887d04be12941b48541030d57561c083f4817f079405f54bd844a0ba4a5e55d3809212c2ae8c6af0c85573e01f9499283254daa5dd4bb0d415126114838f28915736114827f0401572e3259508ab9308a41c4869504f1559e11495669ad31a4c6b455619186227e485889ea9ff19a4ab0876f0a0653fc1968122aa6f11bc3259536ab8b1514779556388e25712297c0812871148629785208c3719d430d55518a1e122e237848aa9df192435048ff844a097a470c2252b2a0bc4aa8485980fa08a41c794ee8c37238447f861a8f9b1f3445f88592ac550961149424ab8f00c40d4808cab8b151c252553d844a54f22cec52b038a1672a12c3872849570e33c9554ab8302a42e855bf8c9619cc34f55bd8c925422048c7090cd20242ab3c6952acd53de3e794f70d3d56eea7b87ceab4b0704ad2456da98e021a2b4c56d0ad156e63e68313117e20eaadbc81f0c46219446a557780fe55da28fc51f0ba156d634484af88f201d425755b388f2020425755b18b162f1a472c90511c9214e1b78853011d1f6e48187da91db23ec47655af857a194426a86c2ab5b0684043551580c2064407d9514ab5752e418955a9804203b2a8ac3770aa25454aab5587844a561aad3c1c32b4b011405055a38a521672478c6df103e219447855598cbe55620adc00b02b556860cb9562ab3f114c18a55598a56556242dc91710b60f523f6c7ed11de1f2aacec22505ce0004a638258ab3710fc3d28466ab33142c01f8122aaab0894aaa55978e121d22acac67b09ce128aac9c36d2aad564611494248a7f06d4050453b8a7616dc29f558f881e0b52090c03b01f6142c0f28120ab1b1a1ca32449588ee1252440c0dd0fbe2202ac5c5eb03e156261f48300ab0f097418a94b9a9722052ac2c6290e91560e21c839107b211823f4c9030fd1560623b804f092555fe1ab852d0e59023e112808e9a4b0ba469246c38d5a1b0aabec70f07e955ee2a0874caaf303ec0af55778d12517aabac4fd0ba155ce3198635005555c61c183f4aadf11c41bb952d2aae551eaa388828ad315a42e8547b88f21a1ca3d556d80c2553aab5c1af0001234648288d10c4509f6114827caad3197c35554d98eca3d32048c53306ae1cb2047c68129b1000604780010121559e1c4827caacb11bc01a848aa8e706dca39556388a60eaaaacc4772ab15586384876f0e4d530615683f490e75304439555f82e22eaaaaec0352955556e112868106ee097aaacc0530929555e112868304bd52163459484a99308940cd836d2992023aaaac2e704b9554e17080ecaaa3220caa3825caa9f11c433f854509495536225954b8c160812a98d531103d5526007801f0cd214a424a5547917e2072aa2c6470d41550e31b86eaaa831a84a9fd4a311ad54f6174825ca95711bc32a8509091515e623c94aa8aef15dc2df8578aa770204a2555398e1219a432155378a16122aa56c6690a5252b29edc47727b554d60ca808caa670ddca8b553190ca238434e552f833a)) (q (ReplayFast.packedGroup 6 0x479c16c82b903462d3ab1dc1eb00e6036cad392451a5a0cec19b93ab2532011ca65c66b04a50b8e0f5807301b644e489a828b05c61a2cad392992a4649149d5833d1a5907aea6581eb27460a2ca4ac68b2a4507ae06d94cb295a4d841968073073a192c0f59299008e0a0ca4a937d096e542446e8857014258d6983818d08a60eb20f5c64b00e607acb1a54cb865a01cc1ce93ab29964a641b186572c47588cb1ad44b26f9588e03980db2532588c14593a3008a07ac9b0852b092107ae02084b703d608d2b12d62511b1588ead380daa9970a0c02380732c4609f413b862504a203d4a65562381b60e74141804700e60c7cb11827b0c4a094420a95a706c1588e18f8047073a036c22084b1072952fe41c959ea92b0a0c02380730d2e5644258827b063e11041ca4d39862652fc351419f8b6a15d206dcd39033e01d406d9299008e525412995fd8c4a514aa4ad307033e01d469c80db2532011ca4a94530d2e1a3c96593a905d203d468f94cb0c4a0942a65c41527fd52560cf80752c6a067c03a8d3901b64a6402380a108f24e4c26093610cda125407a825304a204e420a95e305b613e41f494dd283b05940854d3981b64a649838283051a0a449659337274621860799213100f114cb19419f81b64a649c9937d033e4e8c25d8807013e0a34a659336900f4e4c9be819f274612ec6a5469b81e6484a0cfd37d01b64a649c9819f096a1876a349360833f036c94c819f0522011c3308253082a4c1c30e921300de03bc05082db07c6501434d933708a634e234dd1e7033e10549be80db25324e4c1a981bb248a07bc934857703ca151c630461da26a44e406d929905c64b2c0cf8291008e19841298415260e0b9c07a93ff1a3d0bae03881bb01410b8e148804700e658ba0cfd37d01b64a649c9819f013e0a341489337274606c425d8baa844310ec9e5419fa6fa036c94c8047272609443369361096a352a06dc0f301b5056ea33869a81b74c1c909815b24d201c407a91e700720ae406d937d28c24e8c45f8809101a4f5c41c952d062e4b2c229819e81b703d48f39307057200e406d9393044257f49d142218c9a22fc25d81eba8ce2364a8441e991be1a8a0cfc2df266d056e0a59213045e4e4c98380f523ce0b6415c819903f603fc922815b013e070499b8453193657cc687415b965a2d54101860916be16145ae40ff81460ae401c8063044603ec0f280bd0fa21f643d588110c3a527a07ec0630fb61fa40ad80d881b74d849c980fd0126588c9b0939301b649142858041260e507415c963a81b703f40e080da81fb52549349361045e4e4c98380f523ce0b6415c8199168e0254b1e8b5481b75254934936100821964237822327264c1c8999137266e067c07980f52426479c03180a303f60ae4229949f101220343ed87ab0faa201c06d80d901fe03f405e80c10442132417582e303d607a43078860a92b4d84a4a963b81ea479aa4ad3072c7601c4020865927260ae4a4f880d10221f5443c963d2c6e122c9228503036a52540f180f3017a028c909563dac464e4ab1dc22f27264c1c02280430136026492291e705b20ae40d28b46ac7301b4341953cac6f142c2455635a8c24e8ab19c06505ce19e4ac342cf859e0932458c8b126f958c6afd9360a83b1964a4f941d0915588e26084b52c464e8ab17c68b0cc258b613e827b04a64fc4128562b881e1184b14c3e305b51e0ea748782ac4f19b412855b5ab6a4df2b12d4670469588ea30937c8fcf1f9c4075621873a0e5c1b68d32abaf010424582350a06575ab0fc7c70f8a519c9eb8235293e097447f840106660a8c21687b32c3b212c1be4487807e121aa9bc2ff0d22511aa7cc1012a6e53e2293c2ff292d147e293851eaac701acab146b3876e1182166c2cd0d66029a1eac82707a92206033959505da2202b0dc73d11722372b0cc2ad0c85585ea0c86a2ac2b042c015469b91b21a6a677c1fb0aa233bab09c6b7014f029c15840df80c6037ab08c43d08cd50c632880a300760af406094310911037e0fd80de890f142c243560f888a0fd2b06c3db03e90e0e1c18186ac170d5c29a56098d1e50eab03c6770946192caa056058896580e3058206ac03195424555ff91fe551c25255fd809257ee32f8492a97b0b9ca5e55f98d0e1aaaafbc2010886111c13b55f588224eeaaf9c43d040157c6190810aabdf1a1cacb55ed84521a4413e802b064a042a352c493092219a429c46a38d4a186435153db8a664f6aaf1c07528a9573603a9476ab87182c1045593a0a641542e854038882500aab7c8ff0f6f1edc40e5539aa3e192c01f88d9284e122aa97c677094554b603295c2aa5719e412e551f8c961a7aa8ec06505ce0974a8e80deaa33199424954e1818600aaa65c1b1175552f606e951d04b9525e348827a801b1f9c00654818d2a5382a26c05d29954fa6032951ea7cb017ca8c53bf897e54aa9dcc1db27d1245e33c94bc92170774ae648e18cf62382429c05f10a504860d28120920b12f4a97490384525132480c761277123f63b093be91f712ecade48f380b6570a477c05f2aa9235623b953891a701b4ab748cb88e254b2464c06d2b2522fe11194808b4f1d5c2d348bd8eb6525a3b6c7570ed908de11182368463088c1184235844608d20f6c1d503d912162378484890f11bc243448d88de) (q (ReplayFast.packedGroup 6 0x36c8d3805d0a464ea406f93a30ce659749c99563033a4df42b08593095a4d822c9d52711be4ea406f93a30ce65262256c7cb28b219b402a84950a06148c2568592acbb549c46f94d12532148c9d480df274619cc34f951f0c8a19249b093ab0a52595602a8494ac6353dc04554d181be4e8c32680db234e0174291953d23ce00bc04587c728ce22c4983452381be4e8ca6892692c624a643268522ac63036c8d380df2746131430e54d181be4e8c06d91a7097e4df426394632725148ea9e91e701b6469c017805d0a46157e0ca80868a47036c8d380df274613149b084c7272612fc9be953d23ce00bc89c91350f8e1f14a3393d7046a1584b1885230abe514c312862f29a1148e291848f291a19a4922833d2755158606f93a32752020403d8560ac63036c8d380df274612fca2a937c8ac34b2cb2a92128abf15842af85d0aa7b037c9d180db234e54f425f84c7098a4df49c99361009e5604a3484910c8a189433492990a0614aca2f93ab00664914934833d032203ec3f3c7e7046954f69d480df274619cc06d91a72a7a4a6432696310d3e596e46f9527000158c6b18937d01b6469c0d781952726518c934565981b606848d3553daa7a49149d480df2746036c8d381a10002549c46f9482ac5f0a0499b553dac5e0134a9e930701b6469c02d93a901be4e8c33982ed01161f24a93883911be0c4ca8f869f05664d84324950506b64eaab2ac2f12a55593e16483f4ac634ea406f93a30ce6036c8d396312a7a52dab18c4e72c5f03c490955d38a565232a9ec0db234e00cc01a929926c223ee33695808d3714cc9c988fb2755139632f958081bf037c98393a901b6469c89c91352ba64df403084e50d3612f425c91e727264d840179559248a58bc3e387c528ce4f5ca5e92cb0d1601e4b189299057222c41188657066e4eaca9e9336ac5f556492280db234e479c01795ac89cb4ea4ae9937d0cf6036c8d38061260e13949b0865f2c5e4b2c174825d103a549cac0964d811600bc8f3562f89ca4d84ae9937d01b6469c03080df227244d403c962f2c630154a5f562f8cbe56048f3930701b6469c94c803301161f1ca3382d9057222c41188d110cae0a249d59337066e4914aedc05327b513969d495d326fa19ec06d91a700c24c1c8999137006a52dc04584e309ca1f1c3e2942728ce4f5ca5194bd094a4b2caed92990cb222c424584890bba13d426e888d1165576e3458661050a1aaaae9d64901bd54f61449522a97f0a14b1754bd8cfa54f206fd3072752036c8d3921305da52fc99b94bd27ae1f6cb2692cb290a49a406f84e72c9d52f6a5f93372caa036c8d3930700b64ea43e2808b010e58c48f380a32ba64914aed819126fa49a433d84e7290a52f496555d381b6469cb2c93610972130cae9937cacb3197cb2bc053092558c634d937d2bb6491402596310d364df406d91a70986574e9c995772ba5595606d91a7005a00cc0189299248a594e14786612ca30d4c12954bf81b6469ca5f802d006600d494c93610cc2124ab27d37d01025182b26c67d11dd591e19c9646a97f4c1c9d482ed01b6469c02d964d297e1f22b26c0db234e022c04381b30336069c9c99269248a55dcaac937d09724d82b25c07f28c159263448366ac8f195c11a5645835e0232b21c31f0729215642a83a88fcf1f9c0915641835e4e4a34dc0db234e1a6c25c804f26c134c612b933724d20e5c1b68d30ac7f1a24a91563d8116531c12e563b8cc21aaab11c6890d55576e06d91a7032206a4934957727255546aa893aaaba7065493455b58d2e09ea34dc0db234e12e4b1842e381b606548d342cf869e0b3a0e1c0730141036e07a80db03864cdc14392cb260e0b8c934806905264e8c33c828d2532479c01c82b9117e20249eb95550d35036e171926923ce4c1c0799213014607ec06d807500e64df496584cb8d064fa206dc0db03864cdc0e380f324260b8c93491e7260e56940509245008e03fc94c42e3a3ce036c17195d326c200ec03881c3266e4c1cad284b1248a011c94c82b90cb222c440687d501e6484c05181e501790b8e0e19337260e0a34149828725324e8c965864d116220249eb952d0d3507ae17695da838707ac96582e32746070c34195b48387132c0e148b180720ae4a4f44cb81b622c494c86570cb2132a458c2e3274607ac965839d01b60a44b1d9269072e0db469b41c385c64e8c0f592cb073a588c934839706da218440b946703864a641488d3683870b8c9d180db03864d84a5695592756491419d88b0838707ac965836d01b658f492281c3032e2e42b11c2e327464c1c0f592cb01b606f4abb937d00da03cc9099555102e519cb1193612c764a64b1e8041248a08d40228101065a0ce40a3852d275558f601f8337046958ee02382910961588e17193a301b652b4aac95d327564914148833b253222c601e823490c301a41b688fe89974d84a5693aa85c707ac9658861260d07ae17193a303d6036c2be9133226e58ec141929904461934b118339066e4eac92294ad008a070c2969361028e010407c810124d222c42378677096e01aca84960711b2235ca1387b12946122424584cb094a177427a85fb0a2a58d645088b4ac470b8c9d1963b05064a6432680732c6a588c9225635ac760a0c94c82e3274607aca4d880f10ae58d494c930701ea) (ReplayFast.packedGroup 6 0x47c17180df03d20dd4965868308e2036c8d3805f006202343e387c52946534c252800b06aa4eac32493be801717ec06d91a70062509caa880df03d20dd4965805f01a61b54899913704a60154026936123ce192c245811509ea002c266411f85c6037c0f4837525961a0c30e80db234e017c89c91350a4e34c49228031011a4f943e387c52a4e0b84a1387e527ae528c46f95512aae12941b4854129de4eaca36864b26c201541298251065a0d341ac811f0042484c0ff818a823f036c8d3803103d244e489a80ed28de07fc07c83f5023e0b240f291e6a8db036c8d382e30a4e34c49228031277d484e00880ab28da094a698c61d03d2036c8d3948902024eac32493bf006a00bc9b091e7014a51ba171c0db234e0b8c4e9c1ad266d0b8e06d91a705c60d4c0d0924485c70634171926913a63286b2c924493a7187406d91a701be07a41ba92cb00be014408082530c8a205230ec0db234e07a403b9269032a1872479c66d26c200d49df461d81b6469c0f4807b26fa59849d184bf01be0dd4965868300ee49a402f861d103a555c00087c5294612940ac80e519411336a13805f044a00d432587b10916122426685dd09da1efc459461d81b6469ca93808d006a1872293c0df03d20dd469892ca86eb01e429341e9acca55ac06d91a72426016c4e99361006a022c3e293d72cc607a4965837525320144b2988f286eb036c8d389d326c200d4ab5921300b6022c3e394272cca598cb2e81c5272652acb3881b724d206341ce9467021a07a49659133226e527c11a8401260e0ad4ace837306ea59de42d883d068559a633c86a0acbb07a496580db234e484c02d956b13a64d8401a808b0f8a4f5cb3496652ad6036c8d3921300b6274c9b0803501161f1ca3394272cc607a496586190d0619e49be93a32cba4a6498388b123ce012caeb801b28c159d633c9498accb4cdcab580db234e484c02d89d326c200d404587c527ae07a4965930705ce54b4b3293a2ace710442305671aad6036c8d3921300b6274c9b0803501161f149eb81e925961864b34556b81be036c8d389d326c213149d1868509724df4255854109864e4cabb926903d24b2c909805b2ad61f143ed87e9032a07eca92800b01b20b9c983556b93a64d8406d91a709724df42619393098a4e8cabb9269006a484c2afc05b0abd274eb3189d32ba64e4a9edc85b10420b124e9d3db23ce274c27293a293a7036c8d384c713a6036cab591a693a707a496580db234e484c3e293d713a623ce9d188f3260d274e4e993dbacc6014c0f492cb2426036c8d39661274619e49ed93ab0c9259c49c984c70f9559c6ae99662acdf07140a256378062130cb1b566d809a0942b35c2e7061d59a6aaa9306accf0cdc118566583d24b2c06d91a72426016c12e82590d060db49be964b24d1598e922966127464c1c0f492cb01b6469c018921300b6037ca96881d2a4e021c0458191035212fc934939326fa1a3ca2f56618dea037ab2fc657067a021c4058234acbb0144b2955d78cb2575ab2ac609040d593e007825293a713948f340fd83f603f208ad42701b6469c01795510fa6093c12982b300aa02f49b0846f0c96122c08e811513a61ec2aa8c6450cda19acaa89360ac5f01f41c3827ca9a3037c34880db29a2469aa44c0510cd60d6c129461f9152154a167c04f092107a606d91a72426016c16783812912187c9be84bf2c824a64140933703d2036c8d3805b2c824a6402a866d092a036c8d385290a564eac92286490062069c9df41e9a72607a406d91a70116000401981b32c5e4a62b26c64d116154f63369654a913036c8d39361098a00d4b265471887250129d7c0a92911187e04080df0d22514a1c0c2f901bd0b3e909930701be0b3c17cc6f527450b3e06d91a701be1a4402d82cf07020be4b2f929885f3037c348827d06d2036c8d382f900aa01449b09245098a192c0d394710dee4eba17cc0df0d2209ec17080db234e06b406d91a705f2593a1c0c0db234e020403e937d24d212fc0cd82fd83d2000217cc4bf0cee00043e495271072237c189869f0566191412842cf81b6469c06f869100b644e489a9337070209e4ac8827d05fa0be49be801b001e590494c82cf07ea0d1c195862904a50e0699b80db234e037c348805b227244d41c38385070249a4a9e82f904de0fd4b2e802d2cc24a64026805500a2479c9b09245014611bc262864b01f6022c3e395270f62237c30f869eacc3036c8d3965fac82593ab2ed337059e593ea29937cac9b022c0f4d52703d156ce41c8312859f036c8d3805b2c824a6416795b323cd590633b84bf2c8154f61c0838501be1a4406d91a700b609ec00c800f01024df425f86772a7a4a64b20c0330c9a58c2a9ed139226a54f4ad991e7059e593aad9c67701b6469c25f85232a4e237ca8f869f26c21914249553d849a09441a786272a6b0ac41fa54f78d6e0ac2a68c4bf2b664df2a41c0350119509631b86270e594ea6326867302b622c23e5d4f70a4700bc02d808a895b04041a9814681bf12b4a9388df0a464ea406f94832745164e1409424895b12b4934852301b6469c2c9805f00c24b2c00087cb26f951662b294388f971a5c06d91a728be59022c9c52301b6469ca9e964c8ac300bc04544ad8a46036c8d3953d23ce00bc02e95350f8a528c9eb94d12532)))) (q (q (ReplayFast.packedGroup 6 0xc1a1a2ccdf068a30a4b314dff8d2a09e2614cd4b1b560f046ff96d51df610442068c289df70f0423083e11c865a1c0f981312d1207bc1ae8227047e0904393863d013e030c0e881c90b2e0594a9b4dff878237fc73fc79708d137fe77a970507825c1c6ff842308c137feb8183c12daa566c3598efb1bfe5a4c73f57079dea5c1421b970307825b543598ef71bfa39f4b49c2a306365a4ab82c4112d0d5c0e21d9406ae03104435956ff882650a29e7c605086e1ce49e756fd80f209dab7dc0bb05895be693281fb241d5b0eb61890cadef10dc30287869c8310fc3d18464985330a41078e40adeb04c40f756f38cce094299bc2f5266e13b2b78c43b28095bbe20393a30e2a1fe448996d0addb099413783c6add71c3428056e9870e01f4a2256e7881a51b2a72d4e50f114f3e0ac8789279e07f2b31d66319bd5b9605896dcadc7199c12756e1866607b2a07d6d1281e07b2b6fc4dd0b5a185ab6ec10d03dd5b6e1318302adb315f40e856d787b60f5c1ec826306061e2c1c956d58f4e11a2b69c66b0cce1deab68c6bf0bc61db2b67c41f28515b362f185a6ad97107c0f956c987a60ad41a054158e2a5052b63c10d0a255b1626484dcad87228428a56c184de53eab5fc72b27395af636686c70c855aee21587848d6710e435956b9880a1c543b44345868a337ab5bd2cb0aad5ad61da8460ad6708e4190835cad63106c06681ef024a04bc049809f29ba5a42b56c0cb2d595abe1528449060d5ab6062802aad5708e414a485f90be2442b54c26907215a9e22d93ed0ed55a9693484d6ad470df4b50d4e50f095a7e26484d6ad3b0c6ca0ac405282a1da2b4dc66909255a663748449060601e41834345868a5a5227ec4fd02155a5e13780e706015a5677a82151d5d0d162079663068a10fc2308467280a0edc1e087970f4639f477a96952d0e5a460669690ad2b0a84721842f06363bdcb49c1d70eae1764202885b120e1da438a968703e63bc2b48c1ef05b60b54097968aad1f180c06b81fcad1b0b54b45c66704a50d161a28ef8ad1304c41b0568384720d7ab3fc40f28d91f3627c8572868b598c207967f0f9a119c23483e3077a0d14b4385ed234d0d1677b83450f323bd21a2c3452d0d59fe3d39663081e5a0c1db83bd07825a1c21b877d03ae469c06685d303de06dc0e281c1025e03dc37e82db27fe0b64153825301da18a4312807b0e9615dc6fe8eed2cfe3bbab42c0cd282d5a0e3cb8ef72d065a14b43cef5041e318ab42c40f08c210e41f1834583e63bd473e8e431de21764066831b080a1c540f782d50ed20434117890d10820d12b41c40f1dea083c63181312d0303340f7567f8992153c779567d899213b2b3dc13906c159e603c802aacc7598c5d556718d9e50a2b32c911111e185ab31c2131de94c1e1469306acc301fca2247ff8ffe13b2b2ed50b058552263ac873906365222b2cc41328d9226634984aa8a9f035c30187590dba13b444988990f7e2174401891d03fa153c3c456538c021324ad456018d761372affc6dd0f0d5056a0a8342ab531e1c44b84ecab3b0d941f482d6aad70f8c16b5551827e4eeaa9bc16f0055534e4538886a9a3219448f54c390be247aa5ac8a10a215226a748788a8db10ec23353e588760c1a9e8c49b0ab54f2639c8784a7570c6c42d53a38802177405d9393823a07b29bec3c108d14d860748306a66f20cc44c5307808e0282965c8ab123d4a6634984aea4d32194488525f8cd6093a922d20703f6497a909c4d10ba1479e35f85a70176243c44684dca34f03340fa513980a6546289bc1e5245d44ce21c83af279134c6296872a9943014412649d384c60c0242ac07f28a91f3621c83b708c91a6e02f84bd0d060234a5a84a48b27196445845338cc2149e023825086eb591c19c885486b3016c04340df90160002005c0df0dea002a1a6c07727a107a6341825c81b7530c458400b83d2037c06d91a727460dd494c800b00ba017c030926925964df42c982ff29a250dc99b930706d20d343e680008017002c1ac937c80170dd494c93a301b6469c293803500624d84922869b274619dc06d91a7097e149c01a93610062491429984a511ae237c9eb952700160002299c0db234e4e8c25f86771106237c299469baa7a14ac34d453386ea4a649d194ef275614cca9e48f985660c3a479d4f707e9187603c95368a4f4e8c06d91a7097e149ca9388df0c3921ce03b95a90315187606d91a7274612fc351400b8a820dd494c800b01b6469c30e887324d223cc14089d291e7036c00592cb053a555c1b49473194121ce00580db234e066c0aa93372aae0a04965461d83d201e403b92cb24d20554aab452781b6022c8d34375a7460d649be837523ce036c8d38061097e4c1c1c0c033298659321bac0f103d10d6606f868f06ce07a21a6c1e900f6037c347943b01b6469c0d9819b2726159493442f98116549c46f950880170e0400592990c9a0be406d91a700164a6401980df03d20dd4965805f011603c43e3930723ce519c45842f983d2037c06d91a705c64df425f838085c701ecaef400b81be036c8d3861d0016577c9be84bf05f1002e30e80df0016577c9be41ff8062571c43988f88017002c1c0411f8a1e580208ac54106d257fa005c0db234e0b8c08f800b248a0144a4483532756094c32488f28017) (q (ReplayFast.packedGroup 6 0xf9413d86950f2a36dc36e8dac93f30af47bc899d20de09ec34b868b2192435c25f8d10933b0ba468644a380a2011c0f081df28de00b411f84a3057a26747bc901113f241bc803c2e90cfa017c18994b904b927e60f081df28de0a0414290b121ae069c33989f92cb655124fcc3e507d612fc26390c921a250dca1c869728be158c1ca499d857a076c26a86512b5e35bc6028d7d11d20ba443c8489091a04748038f61050a131480d44a38d5a014402381e103be51bc0168faf1eb23e7c328815b1f4e0a147dd86732a71056e0f081dd05d219f402f825d102e206440e942711da549cb1b86df1f6e03b47ce84e706b23ecc0c894631f41036e1ee83ef05b6077c1f281e102b6036c113822f28de128c4ce802b08f227e4ba682bd2e923f0c7d78fb31f4e5d1c18182e91f760a447ac84b914395d3623c83ef03b60f947df912b21b643f4ba6830320fa0ba451280bb12e15d3633d803b05060a147c5911b09720184ba949f987ba0fbc16d80db03c2077c113802b0c56095425181db07ca07744d0975912d9036e0ad83dd07de0b6c0ef83e503c227e4ba280db060608a4508802a81b75d140ef81e113c65d5cba8912b20be0ba483e822900565d3406d911aaea3278c0f081dd01da077c0f08fd9045200ac23b9750aeaf278c0f081dd1f860bb40768f9cae8b5d5cba28fbeaeaf0ae415e905e9fb33f6417682e721013f662e785c50b7a172c7ec974f85d23fe251bc1e103ba03b24fcc3dd07de0b6c84f89f91f51056e1ee83ef05b6056c84f8fa9133a27e682582bf03be07844fc84d52e9e423a4cecfa9213e0f741f782db03be0784113946f094600ac847847909aa424c54884b70972426c1488f708947077c0f0975682b7128c1ee83ef05b6056c0ef81e1133a0aec15e8fa3044e00ac15e84791f6607840ef82bb1f4651bc7d78fa707de0f94bae83011f3a28dc17386bf14495d76036868301e63d6401a84b92c7928de7d383ef07ba0f942de83011f3a0b9c37b9429146d58f60f081dd01da0b84b1e575ba98e022ababc251044e18ac015499d87ba0fbc16d815b03be076c1f281e103ba2674bab8227005618ac4d0896d139a0954bacd3cb041a27cababc1df03c25d5c01589fd13995d5e4e589fd8dea0a624fcc1df03c227e44fe802a933b077c0ed81e103ba267401589a112da273404f820b126926760ed81dd133a25ac4e5809f041624c2ba8c1dd140227f44d080d71fc213547ce574f88ee00ac316849289470f741f782db02b6077c0f08fbf20fa128c01582270c6a417ca2990fd2ea2205ca33964d2e9d5d460f081dd0d0601b4ba844a387ba0fbc16d815b20fa3efc36a81e103ba11dc23c90db21fa00ec341806d0946417c15c8659293e5d5c40444a3a0fa11e487e806d0d0611dc86d803b0c5607840ee825104aa128c88d82911f1612e404587c52eaf4f5cba8d5551ea70974aa98ff4894741f423c90fd00da1a0c23b90db00763d4c1f781d303b60f9425b864b2ea25d5c43c88830916122425184a50bba134c27a85fb10ba224c27680d305ce0c044b880bb13cd5d5e40e952d2eab03cc7fa575188ee436c23c90fd096e1a6483e806d00763e2c14e835306aa022c80f912f0f8e509c08f415b83be0784114802b08ee11e4315815b1f7e436c87e803b2ea2417c1288283050a3e2c88d84c500c219dcba9c64b2c615d4615c974d2e9f1bd488d40db88ee436c32c82b9007611e487e89cd05163e2c25c80daae9b11e487e847721b612dc4fb415b88ee11e4ba482bb0ca627f4ba68faf1f66010437a8fbb0cee12dc0ad88beae9b11dc01c84d52e9a1bd486b40db80c2036aba6c2bb08f211dc86486530cee22fcba5d46711b21a72ba4c62b08f211dcba482bd13fa135482890c904a20a0c1428f7921ae12fc4fb574983be076c7d78fb31f461944128828105060a147d68f591f7600d426280610cee1a7c46c88df284e549c245808d0a0606340d381431f3d5d1e7e18fbf0c8e0f741f782db1f52077c1f281e11f4e0c0c17489e305763e8c113946f00563ebc23c8fb300da12dc48b49e383be07844f389e300555d1615d8fa2ae8707840ef946f1f5e19cc1149539005611e43158fb304a212dc141869f1eb2237c01a80612a4e022aa9cc1e103be51bc7d7804700a23d647cf84c52a721a7c28788df1f8e549c3358001034e3eb41409740917b17a420c88bcae830d54127573f84c60ee414e573d8cca198c29a573b8d6a1742b9cc22b04520c02b9bc5eb015a02942e883df03e95cd6a0b804b1df55cce0ba817b00555cc62fb875903aa176c42e572f84d60a62b96c35b2e1d5cae1558306ad8b175cb6257298d961b1432157278e3a1c84321417d888618240be8204ae4b17cc2fb8edcae4718c4312872cae43110c0b48200ae3f18240b58202ae3b13acb8dc7bf11595c66304816b04095c5e21a86dd27a55c56221817904015a4e2ca9692ae270854497571184c60c12b4ac41f0eed0d161a2969519bd5b3e2f696ce9df717b477d570987f60c34b84570f8cd60952a9bc5ed2a6d5c36132829486130ee41348294860b0c241f18304ae1704ccac556f5882e5bd22d3c5d72cca169ab84c2a305895c1ea4e8500ae0b1ba4b435693826614dab44c50511355a1e2248792acc7246c3c2553782623bee20f93ba85eb1b7417a4c2981e2) (ReplayFast.packedGroup 6 0xb4244887510f61f543e78237000b022400280be846f0144805804703423dc2088c0071f52427c26a83dd07de0b6c6d940c1a8c2424a003c0db07ba0fbc16d80c11f7e127486d80071f16011cba282ff2eaa43f4023905f0cb2088c022901f08de00b40ed80a300ce079405e80990fa21f6458887ab1022044411b448783ba0d1217fd5df0182036c0038f8b008e417cba283dd07de0b6c24e90db1f7e44ac2c9880d107227e4baa400781820f741f782db01b6127486d8fbf005a23a482f8051000e446c26284870a4643f417f912b2b7e0d9c46b869727ae128c83e42ff946e0bfc858907c8a4713140f081dd00c219dc045952701da58f446f907d2b7e0bfc895448781820f741f782db01b6127486d802d1f7e23a482f8051000e446c262864b203e3fd402d852303fe1f14a93910f27ae237ca96907d0d3e19d433b913521fa158ca1c4007a1b6001c25c946121f9001e86d88e920be198480f86190f8e1f143e494270fca4f5c41c811f225e001c24390fd16aa41f4142868b04f65d04170959f21792d560f081dd0d0623bc7a944878cc21a24243947b0d56002c142828f20fa023c85e4487a03e436c0ed85bd0b96443c29b84870a16369c05d8c5e800f1984003806100be017487e907d207a1a24142962f2aee093c85e910f065a069cacc46198c321f2c045910f207a0184abb90fc91d3164c408952711d2446ca3090fd00c212e404548e98b262044a9384c50a46022c9d48ff500be44ac51b82ff20f9127601680550092014cba2905f1f16407c24e8619221e1f2c81e88e9223622fc40493d716aa000404384bf00be43f4a2c907c96ab077c0ee818d034e546c0c190bd06d215941c390fd2aae41f2474c02d0f9640f4abb90fd00c256b23e5c05d0322021a30cc1a900020d6425e84c71fea43f4b24911a893b3efc3e387c50f92519c9eb94a31072527cb2696670c32191432b911b217a44bc24f910f093a43f4b1f828920fa0c4c02f955505c228dc7fa449f8a52123a24ec061097a06a4ab68d11094a2d5489a83b90a825632060c7cb07ba0fbc16d80db018223a415e849d09aa077465781db180a083c6d8449d87ba0fbc16d80db01821f2c80a88e91ff23de40298f612bbe3df415e81db03ba0d140f280f7146e301c17082ff093e12747b6825d27b208ca80ac8e9057a076c0248045202a40440f2809b17e5405615e905291d300b47ac8049008e3ebcba28fa311d2194445f946711b2577c7d98d13896e54223e5c0c10f96344caef8fb29a271f2c06080db005a0be4474c6f51f751f2e06080db005a0f741f782db1a26405403087cb05f23fbc51b82e105fe41e4341825d2c7a205c25c946721ae08cc02a905a85f3018432384bf05f11f2e0308471057a00b405187cb11d2435c02a805320b6406c11182331012203440887ab0faa549c05e810f010d23a625c88e88f97191c25f86770f95405601695df057a43e4a1887c7102e20dc18982e12a72014c80a8a371fce54b41ac90730322069c3489447206a0e1c85a5539a19213542628da4a863191c2e781df0b8a16f42e581e1284e519c119959328de432426a84c5091142c602f86792c79414e26a8db29a271bd406048e989aa50c2381c8e910f21222246c7030f5903061f780c105c2036c1ee82db1a2600b424690b11eb201240238faf2e8a3e8c3289052a92b519c41b50b1857a0c4c41b88e528ce56bc1198ff99ff201540248f689ff33de40239050891b3f0c7c782bd0092123486f4d1387de0f940608303060e0b8406d802d1a265d147fc865320a7527c69cd5b31019344e1f783e501820c0c18380db07ba0b6c02881e103be51bc170802d03ba414c6898d39292a0af4189883710762394a9395af010e40440c68191034e40c485883872a3552567d784b92b7534e60f081df28de022c3e387c9284e20e418982bd1f5e3e7c328811f1f8e5d0c7dd82852929344e1708fc321be0af426a8d13050a447c2628d38a0a707840ef946f00c256eca9c9053220156ee8298fb2aa730af4189883711ca56bc86490538d2e0d9a7fcc02d0b9e17142de85cb2e8a3e8c8318ff9062620dc41d88e52a4e56bc8288053200a54e4043806120a554e60ef81dd031a069c0c8904f204e0e1c0c0505386ce564a7fcc6710d2e1a2c829905b00c2191c25f96309b5b56ec04540c1818207840ee8d6f81da03da251c05f2979056e02e81912af103061ee83ef05b6036c0ad80c12e8a128c7d18653005a527c406883901e627e47ce44a381b601241ee83ef05b6056c0609745094608cc40688e7107256bc4fc80f31fc127e6176831289470124828848d89aa026c68940c1ae8a418c0608fc303b62fcc246902100a6437c26a8d12891b07947e140c18ca63f0c0168233101a20443ea952710f2030402480531f1e408406ac5cf0b8a16f42e581e103ba06841ac80ed1ff103067e1802d03b6077486f84d51ade30146578489091a03047c78045013a408408c8b568183173c2e285bd0b9612e426280c12202447c06a96491ff1056e06d83dd07de0b6c0ef81db03c251bc028815b21be3f0c81084d5057a0794602415b83c2077ca3780db00a2011c01683dd07de0b6c35684a313f23ebc7ac8f9f0ca2056c7d3827b0ce21a2ca9c8fba93f307840ee82bd13f213546b78dad01da3f626d6cd6f0b8a))) (q (ReplayFast.packedGroup 6 0x1ec605d8113143e288c3d847bb805e1eec3e994672c9a3f54051805b05da02f44f089e51ad6044c3d847bb805e1f1c41b87cb13f20c4c7e994591fb11d462e785c50b7a172cac9875122011ed631080571eb23e3c7b487518ce61934ba5964c8c43121c0ef81e128de1d447ac8f8f1ef219cc25b84c11efa3e0c30d8f5d03c2077c1138479005601447b080a328de3de401d864b08de35a4a31945528a63e547b285410d2e018c07d8f6d0d3a0ddc310475183c2077ca37822700ae00141f785c507ca131c26284bf21a23ebc86f90c9005e11e401580512022186c1838fe10146016c17686fd0f2643bc23c8d6928c643a4818877f0f9603ec51e8a392915186e1f783e503c20774076945106cd18663e380868a47577c86442ffa8960a6212fc69b2061092e31b86d283ff1a6c7d0419380c259020c1c06d122d050e05184e71101037e22981e517ed02fe3788004816701842524057800a3ea406d909b00ae02cc84680bf1ee200bc26381b300021f1ca93942728ce237c06f847708f2423c84986772931037e06f908f0c9652acb3a9499093a429c83586710ce642ac33187090452574485140df83be0784a3780df209600ac32682290d4219e483540bf81b6426c02b8005090e13043a887ba8167036c84d800500ae02cc3dd8486816702cc02b857d01b6426c2e285cb0c3202fc8358143030615d424384bb2872424a0c1d0ab031a06ec7b884c70a4600020a1c1dd10fa3dc42638344817f1864016818d073a3d440e9867905fe40ac0dd81b71ee2402c263805f000207fca93908f11be015424e961f209502ce02b80db213600140ef81dd0166060c0c08369070e0e2c83590ab02861ed430c825f093a017c46c8f71284e02fa0a1c5cb0afa17142b88479215619e42a081df03c207743dd802b044e412c326825f0c36019440f8fdd2aa6096a059c05703be0784815824b028611dc059802b045241aa0a1c57d03be16f42e581e1211e050c80585370a16064c4a9894f0055050e0ef81db0b7a172c0a1960b028102ce81580db213619e4002805704961eec7d483ef03be0f740f0847728de00ac16a904b007201a411281db03ba251c492897b13ea26ac059814d02a255ba3ddc4c12a32423a125d02b00ae036c84d8005049641ac17fc2ff0f6b131c2608f710ea3012484742ff8cf2186435088d911be509ca9380bf1ee20674000424ba056426c1258049008a21f405f908f201642ac43b84c10a16064c2a487b48497092c849869721361864016902b0afa17142e58f71098e067417f908f0ea215d4a1d4751aace0a04000904b0f8e509ca3394ab091608d48538503065a198c3a842ff833a01742638619005a00542e283e500aa014c825900b01f6571c3e395270fca519c46f8235067a429c24e90ab0e120e24a7f88d50e961abc3c9424ba05615f484d85c50b96126433b84bb2ac615cc43f9427017e24147b840bf80920114847886f2015022617f908e80af036c84d80890c32015c01690971f5200141f783dd0b7a121c3dd8f71098a12fc847909300aa014c16a904b2016123c294824b046a2044a9380bf0c5e1b4c37e87768f770124022908f201612dc84981e501e63f7404c81db03ba1a6c815818f03f62c3234dc1df03ba15940c146198c96193484780552095148ea9388df093b19d4350448d848a0b5206fc05500a6412ca4d900a80af02240168015002e425c06d909b000a07840ee86450c4a19943338663211e412c853848d1ee2015c262849d0a0650fc245887b0f9e1eecb23908d0116017c02e80de893b426c7b884c52096076c24e8811046a591c196966f21191276a93808b00c20174849945f20551236853904b211e0f742de83eb0b960114805853d06ca143c19e809b1a51022684b80db21360014a8c908f03c2077c044848d005502260029519211e06a406d909b1f5208a48358487096e424ca2f95df06ce40ac8518fdd00d20222246c47921260bfe25b8486849714ac294900b067a429a11bc061036602320d4c1df03c255ca088c62f0da5037e81596e920d5036e37d8004811319f405182f104ba20643ef80dd09ce514c84940078a8a1a6a002c0db000e427c7d48005211e022402a80532016012401680df2136412c11988112a4e3dc408880bf2126018425f808a817f517c05f4111a136412c119946711b2194c338869c81bf0154825909f1f5208cc408952710124f5c029900b00923dc40168015002e077406f811121261a2c343806120d642acaab9515011e0da4815908d037e546a088c65f2096427c11988112a4e202432982232016037c84986f508e2427c2e785c50b7a172c48090a30c861ab433d848c81bf55dc05fc7cb205502260248f71212e022425e84c7017d03064058086811301247b880532016425c0d480552096037c1194005800e3ea484f80db07ba0fbc16d85bd0b9611fc32884d502220afc825804700a23dc48058005212e14dc261850b1dd50016028900b008e3dc423f802d03b616f42e5808901821224438887510f64f5c3ea87cf046e093c33590a70a7a143c7238c67022e001211bc0512016011c7b881df03ba00040c68191034e40ac846951b03060a041b4856520d6555c84940c1898a12e405fc0c1213502260238f71047e092c04484c50972426cb1190928113014480580471ee2) (q (ReplayFast.packedGroup 6 0x25c44a988e921b60014007809501b61394249897b8cda0a6206dc00512e2025406d497181a6254c83e83ef07ca077484f830112df0b9c0fd8c9c92a7121c47490db000a0164040807300fa43f47c5903d097e12f488d910f09ca197c34595592a923efc80f912f005e064435582852cbe417a4a7d75b11dd23a60ee834511d23e2c25c8035098643f4887800500fe40f400f800f120241f46b4800b124b1a04a2648e9800a01bc039807500e23fd483e90fd0d0640f483e88e901ea3efa474c1fb01464fa484f4005800a249488d83ef03be0f740ed81e103ba03d47c58345098a436ca37804f11d1251e9ec949e924b24947c5946121fa077402b84e521b612e41a2492581ea0012482c0f500ad24060ef81e10452020401548e985ae034246ac19b000106a60d494529163003c0764881841e334243fc07901d921de69e8bf9041a329a43ad09b097e424a437c56d00ea3f8425b8fe68fcb131426390d08fa30204ada45cf9a725932091c05700b23dc47ac80db1eba01e409185cf1f160af437a8f6d1ee2172c7c745cf8df6048a2e5c2e92b5652f2091c05701b63d7403c8f6d1ee23d6409182e91f1e3e1c03d83ef07ba0f940ee86f105b63e2c15e834503fe1bdc7cc846728d2116414c8d0e82473d7403c8f6d1ee23e1c03d8f7d0d060164007825d10324f5c41c88d70b8a3e2c09195192a3e3de2091d51903fd003600681228b8b0af418940db81a603da05ac6fd08cd015e00280b50ada036c04d80568b7b3ebc7dd84b71f65050e2de8143096e130487a45bda192435c25d90d0828721dc87c4057800a1bec0a181e103be16f40158479000a02d42b680db00ae0f741f285c50de21bf42e582870506118c2e787e510de0ae482d904f20ce12dc22a8a6a8b9f1f444f945cb87de076c1f2830301e63f644b889e3017628922e2c1e103be16f40158479000a02d42b680db00ae0fbc1ee83e505660b5414185cf0b8a432483786f10606437c07982e90b963f822e7c6f108f243e483c83ef07ca0c0c88f80f305d23fbc2e5c4e7144d171623c83ef07ca1bc418180f31fb2287425b90731fce4404a9694b913f1050e0f081df0b7a00ac23c8005016a3ecc2b68faf03ba1bec0a18fba8b7b001405a856d00ae0fbc1ee81db0b8a0f94113822905aa1bc437d86fd0f260c0c0798fd913c6286c51d896f14421f9405d8fbb1f863f2c25b84c10efe3ecc7db83991f9115b6332849f8092124a06dc0b500ae0fbc1ee80db044e0b544e5849f057203cc1148fa707ca5ce47ce82e7139d127e0ed8967044e3e8c05d89da81b7036c05a80570b9e0fbc1ee81db0b8a16f42e581dd0ada011c02282d510ea1f9424f8fa3200a07945ef80f301323f541a281fb096e130481395930d36415a24fc0b50ada0f741f7804705aa21d40228057093e0ae47cf449f87ba0fbc05a856d008e0b5402b81db093e3ebc06d80b500ae0fbc1f281dd01e602647ce8345096e13047d98fb72bbe1a6c7e183071f420bb40c78b4890eb076c0ee8c9b17e6082c04c8b46893f0ae424f456d83c2077c015862b016a076c1f281dd12d2266c2b682530142501410689d48adb11e406d805707de0f7416a856d0fca21bc25b89d881b721d406d8fbb00ae0fbc1ee8227002a0b5482d82b90ad921d600286f110e921de25a910a90eb036c7dd80b500ae21d443f80db223e015c1f783e5060e3fbc176887690ff03cc05a487781b6447c7dd80b500ae0fbc1ee80f32b6a09ec7f790f90352139c02382d520b60ae46b84875a23e0fbc1f2907906060ba40ef81db03c22fd44e8802b008a079480d47e58fca3eba438c20f14fd21be2e785c50b7a172c7d982b92b25202e7f782e720f11f9615c90508fbf255c4c4820b137515b60ef81e113962734015449f83ca2fca0a1c4b70689043e0d6800081ab022ca6394bc817f017c2b694bc816b02d405f861b01ed02d606a80db1f0e015c7dd80bf000a0fbc0ef83dd07ca078487c8061021e0b841818229028611dc332946f00560b5482d80530572406c05a849f221612f4adc95c6828743e47c390d70972121a087c0d501b63e1c05f911f1f76015c3ef8229021e435c25c8143146e3fba087c0571f7600141f781df07ba07840ee84770cca51bc01582d500a602d424f910b097a050c0768fee816b406c82d82b904460184238802f07ba076c1f5912306ca195c19e965f116235f45ff810f101202d43d547df817e035406d911f0cf63e1c03080571f7600bc1f781df07ba078483c82e904ba2074a93808b0972435ca3782d520b60a6415c899c8fb300bc01a8fae8fa3114c22c90c48f77083418747b58f6a12f425c90d08f6b432426190f48f6312e4aef90f88c430144b96461995e2263c10789c081ab001437880d48a47577c0ff84c5097e148a0ffcf7d096e3de206ac48700ae00141f783dd0c420b543da84c7098a12fc06a8fb71f463ebc7d980330cca44e4247861b1f3e14a47ce8fc700b6597c0c6819103fd03561f783e5005e1d4430d83070c32418c86f964d22722044810952701a9186630d87bb0c32415c3d88fea8f7741443d88fe08c33186c1ee83eb0cca5464029848f0a520d9430c90051fa21ec615c964d292a27e230cc3ef07ca186c183802f0d32076c3dd82b91faa028c02d82ed05fe02ec6eb87b1022e186217fc2ff17e9) (ReplayFast.packedGroup 6 0x190a7b6c07304ed3da605582b09ecb091416c4347868e0fd27b0c60b08961e527aec7410c85287e2f58a1e9eb31b54a484f5588860fd27a9c8272e113d4611c887506b93bae15486b89693105c5a44e4785562402720c865105137ee20b93ba9baf10541238da7854a0b5a6bec6e30dce190a6b8c9e12d6128de5128a36935710ec4d547b1896e1ec20ffc68303fd35ae0ed9736846f12f411b4d6988025b2269cc4b72c0d34a6334848e92a717cc4a94d118c921272089c65702250c2604b830899df13e4b4947cb80621f2a657c4152d050e0e083838298bf0194aaa44f788ea13da4fcc60513f1278e21889e283d301b40f44bff8bbe5ae25fac4131c81047e261955c807f00fc08f4bf388125b425aac41b234d2d262f59550968f11e46b448cb80d6232a597c4e70cf60bb435686de947b10440f942d38cce0b4a02ac0552c4d28ee2f696948a670a442994a3980aa541251bc60b292223bc9ee868d0e9d289621e9718944351a4aee82d4943f4eec0fa80a5288127e621b878493eb098ca7d49e38bfa4f224f0c0cd2de9276e13386e72825274e3d2846a939f3ee47db85d093970f8c1eb82d69377105c0f9400d814600dc00649aba7f6118a4cec7a7285d254e2bf93f2920311044e948ef8c16112c3c848e9899217742d948e182d2110c1c8487b840e0d1243ac3e907b208e416b486f86060c1c052967890171124374878e8fd3152c42e47e584720a7a3ecc44b2b850b4e02682d304a91ec601a864b277e19dc3259509006a236446b94272946122c2c180b284ff09fc10243cf879e0f3445947518bf613d4b8e85548b7b00cc32693be8a1f017ca954487a84e519caeb42ff80e204040da818683ff558caa388608353054c0aa8ccc8247158c3a64113867a08d2048c50f067a34a2044c07701d900b61068eb8800b06a400283ef07ca00b43788306805b001437d8113012202240d48f5d005a3e0c7b88123000a3e1c4748f8f05da19cc0ff8f7d08f22404aee804b1ef252ec7b041ff8976139c6fd4113812202240d48f5d005a3e0c0028f6d00ca3db40918f712bba1bc47bc8f8f0226192c26089168353024404480f10245036e1e08294805b00b4044c08900ea036c0d4402d8122001401681138df63e1a016c09102460014aee8f791ee2022423c81db03c203c47ae802d120203447b682b305a654b47b488170082519c45f402d8122048c00295dd01e23d747bc864b0d323dc404483ef03b60f94007802d00960134aef8f611ed23e3c18382ed05fe07fc11a81170226121cb1983151eda20d434b94390fd2517c2a095251ec9121e22c86fd1f3107fe0ee8809101a4f5c41c952d062a3db42298217041a50dc3e88f7507722cba044c091000a07743a88089024657740ff834481131d4424380050ada03d402b87b10b7a022484945bd80e201cc2de90731f6640d42a6c6790a991ec603781dd10de0d122dec07100e619dc0ee8345096e16f4837854d20611d46243809121363e1c87c80f500ae3eec039806f00e241e47f790390d371a0c2a6c0a303f64fa2291c06d11c113360208659293d121e37d80048123001437d809084bf007ca6a41d384360854586415f841e2c620abc87b0f9e000206ac2892c450246042800507de076c1f28091090e57744dd80d5097e13143f290c902ae003c016804b009a148c808905121be186c183864d1fc2016c17682ff03a6021c05f87c70f8a41bca3387e90d2e50e4a1b823528be15041b4811302be40c20e9c18d0322097a0abc479000a076c0f0890101a241bc07882b305a619e47f0905111de00cc9ec88be81ab121c04880052bba26ec04283ef03b60f940f081dd21ae00d425c90f908f2035448080d120f203c4169830110160a643788bf5193a447c10580be81ab130c88584b921f200d41f783e5001e012c3d8901b223e186c7f7830700b6035404380bf0f8a41e43f48697287250dca2f854106d255e481c40d5831a064434d90388123001402b800f00b226744a9807911d21d440488fa7005e022ca9388df2a3226aa048c05712a601e44748005133a1d4406a807700b219e40ab87d9005e00c47d48fb31f42273c7e18f9f030653243248fad01223f1a0abc67900ae0164007800501161f14a9393d711be54ac0ab82e92a32547c847415780ae016433c808b0f8a4f5c47f94a30f8e01dc069800f000a074c88090411eaa11c4a5b84a50bf615340ab9519099a437a06ac05700b2426c7dd9079223e00bc06a475180ae003c3a889cb10ea43e24e7cfbb1f423e9c7e484bf11a521d626294692191122632584888ea3015c0078875139643e47d986f10ea1272e25f84b92a32435a4ddd09b098a423a4d5d079210256fc837499d80ae01ec4a9c08501ed23a6378800490e321c41068215131121c643889788fcf139c67740db801e010c02b4005800a003c47490db090e036c7fa807b00de01dc87e8f8b207a12fc25e911b221e139432f95592a923efc24a901f225e2674017850301f6064482f83eb8cae0cf43f340db92a641f424388e921b6001400783ef07ba0f941f580d301b640f4038807f1f1643f425f84bd2236443c27295592a92407c897899d20be0b741b2833d213e0c0417397451ad52676aac84e507de0f744ce82db2c4d26761f783dd07d60a3c16d83612a0925c6336849281b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1e483756a9882e076c7d1d4011f460fd295fc2ed05ce4afa97dc2f125f5416e113822d20b549c65a0858d19ed416e31f862d20b525061098940a37746ec15f927085f300bc17c5695882e076c31b8f691f1d5a4e768858b1d5d5a2e5d1858d1da126864d889a12d9a271ab43c5d90bae175478156838afe3b42b3ccbcf0b0a2eaa7dfd0d71f7d59d62c3858d1e5d59be37f8298acdb17cc2a94f7580323dd2b33c63d0c661d3ab2fc5eb16a9596e2ff815903f9590631e862b0e5958fe647820b17a958f616d80512d1558de659820b16bd58c62f4886b0eed589ea05876aaa1f0c6cacf4ca1aa1e32840f75623826607da59fc1f30e591c4659f8710ac3f19ac3945619892614ea677c5eb19dd582e2f581f48e5f19ac39753c9871a0fd259fd3c9167d23ce010832511e5581e22581db0eba107ca00901eac07033c09781eeabaf0e2c1e2438d871a575aaffc6070f253dc69fa8f710ba1575e08395d6847f0efc11f809d0529575e387832aa72717a4a1445e1880617849c955d184ee3db403e81c8ab9f034cb9055c78cc61cba17dc16305f5233e46789e2a9cf0ffc1cf8bff27db4fb4a53511b876e11a27d7c159299531fe3048fae85830754a7382c103d91d9e218911a865f045c63f42b788020adc19c832f0ecd570e92f96e30ee956ee0589416ab730bc495155b587f20d0aad9c2252b6e096aad6d16722d212ec8b254a98d2652a2ad4c3c12da9567e15184010f651db6202876cab3318c4aa155938c1a1742ac6cefb2e6a051a19ac41f2c210b0e41187b3066a0b0aabcc4112c2155ce11e82d8a0af1aa482b556f87420df2ab5c42d2755530636794c10ee9546676f95191d3d559e086833eaabb098c2209412a9cb10c4a72837ea8a3514474f43298ebe0ca41fa4f1d8bfa180478e555588725ad288dc5fd223531fe08d8c7eaaa7089c114829686d70dac1795407887a501aaa8c155299554e633c88feaa5710f4a92c40f08cd54661cf8e608f6f11c43db5511884a10ac7504747888a1d1a1eac6890c850d06389834086630f641ca42c1866e0cc41ea82c0a9cf1004a73550b8e125c8c3a55505887a2672a7fc33305811ede03687b703d127d618183b907d227d217dc32513e902ae17d80aaa9f70ed423454e78fde1fd442d882729cd53de18194f187b61182a73c3d3065e0b02a6ac1692b05532e218873929ce278a3b3c86312261d9a829d72102d2414c47054c984de0c021a0c22f0681531e32e8728a9830b6c16b94b7809a532aa4dc47d08ee14d2a45c04d00960d72a37c7a11fd5516674f8f4928a31ce479e544d88762672a25c64d046950e63a6933ea02b08fc80a543188321c8c2f4877aa7f744ac023835ca1b704c486d96f48b1f163c5ea4fb79f6e3b7a9f9c4db24d25b329f7c40d29ad1f76a3387dca7cf162476b53c982aa054467c53bf8c6e18bc3a751a7ad0e1e3c30386950e9d44e603e8304a26b08ac1148302a25f181c3ca512b86ba435c1285123aa160b1a88fc2670609446e39c8788a21f1d84a60417982f205cc015510ba20201f41804f8f8ebe3e3a880c30706021a4413e50fd881a566a849d093147502ae05594f6a1f343e47a3501f8bda076cb67901f0d5e524287ccf4921eb1e6c76f50ef8e12504439350e989fe174280dc4170276406a86fc5fd0e72278c2c184f502aa5ada86dd0d72cda0d7286bc35d0cd60d82820c44320813d5618f8f54a1a30a5c14f8073288d43263048208a18b17eca1588a7217b13b42d78556a16b1d3c7b050b1887a081a855c6930e95429e34a874aa14710f4a025053a0a60e5284fc43f0f4a119284dc5b50a6d425e30593f4a1270d5c77d508f8bda3bec1ab877aa11b1804ad4508182da5b0280fc75b11de5244305868d203d41f6ab58462a0f310f423250738f4e1b3c380506f863e0e42835c9130ed9419e1028077040d418e20a813b019e07ba82fc907122a278a82dc72706bd415e353864285df0dac17750538d2a01e413d47838d0e1d2a177c42d06de0bbc3c15051860e0c04348904f80e609f2825c29f052e01cca78504182f25aa26ebc6cd1bad40f62c193f28b1f3bd42c78f349bff37fca1b827700fa15da481c60b0896240a81cc60b292223bc10282070daa1ccc0a580d327cd40d61ff87688e8f1d1c3ca503182720d8a815c23905b1409e35d82c4a0431a14321501fa7ea052280dc23f06b9405609a835ca0231b543998f60a0171804aff5005809e14da7fcc1bf04093fd62cb81d09fdf08b47d14feb8dd25242138c27128253f9e3b082a907e93f860b395ce9fbb112c06996029fb3058427e4fd58b2a13e4a884fd383be0c849f74fd18f2e5b327e5c22f06b93f2630593dc9f8f17bc2e84fc39e7a160c79a4fbf8e4e0d827ddc12b027600aa7dbce9f07462f527d9c4f511d13ebeb998204869710541f4834b05a9240e48180792c053e861f483db07de3e8259fcbcd02b22cfa7d6c3e907b60d7a7d4c12700553e9e10293f7030d1c465c78e9702a6332a191c3230e213e8e190802a9ebb1d147ae40eb84ca03ac1824f9f86063e7c1834fa1a80258641fa4429885210946654f95884e3e527cfc07904f93e761e48f9984720a627cac4251bc53e3e19183f49f1718a4312874e9f0f239c4064f7d80fa240a123c24705b13de602784949eeb00840c34f718e1a) (ReplayFast.packedGroup 6 0xfc41ef95a10cda3ee485b909520ea441c1b7856d2b02118487f82db1f6a114c15e8d889f7312ec83b90b9222e5ed403697ad011d20d641a95a12b663ee484a84bb21315686ad084b709764352ad0d0f7098243327dcc0470c4a1a34ad083f107ce0c0c1ef84b7097641dc85c911321aa0ba42b695812f6a118416d8fb908a60af46b655a1a1ee130424990cc906b06f42cf4313862620d441c93d711b607a434e86492109129ebe1828d05060a443ae90bb20f64274be590fb00da1a0cad097cf06d20dbc89397cd0d1a4484a5e881d11061d342a084a709ce5eeabe6c75f0eba56ccbe68752af9f427485d83df07ce5f3cbe8c46108a639d2be7d07b21f60fc41f383ed07265f3c34683032242427417490bb07be0f9c23084531be95f3e3af875d2b661d24be6d0d90ace12d488655a185220a0c83d97cb21f60a3485d903b11920db440d8857213a568485d57cb85224274141907b051a5f34be5907b217640ec1b683ed07ce0e441f897d105c60c0cbe757d1a0f642ec81d836d07da0f9c1c883f12fa55f36148828320f60a3485d83f107ce0fb4259912707260dbcbe697d12fa70c04be7d09d21760f7c1f397ceafa35f34148828320f60a3485d84b3224e0dbc1f683e7072642741f883df05c60c0cbe7c46108a63772be6c291213a0a0c83d97cb85d20b9c89082e31fe15f263498366af8f170c1f3979aaf8b114c6f457c381e65f062e183e710f55efe34786eaaf7b114c0d18b86af7703cc7f857b98d1a1baaad9c7610ebe089c23b866d0c85551617486ad2b6544c6aa294ef22615ede33b867920e95ed62b69110af6743ec86c84b91f115ec6325864921cd5ebe3418c5f23b34f6426651cfa3b212dc8e75495a92a0c42bd6c6472a61527e15d949eaf575eac25b84bb238d5eae8e284c123a15ea6a98952ca36b0aec8da57a785765e96bd084ccaf47527cbd0d495062d5aee3ce96ba9a27192c689579f882207ba38cc5090caa1c62bcdc205068952de1aa94b6aa5300d433b95292a3d14fe03880450a7d5e66bcc979b23255e7697f92f5096a4baabcdd34d09864dcabccd799233e12e49ac5799896a12f48c254b980da0ba4a5e94b9062156be02f808aa99f1a0ca67470389aa00ec38195aeaf2f4c9425a931c91ef23dc11a5171a6d61d949b75165a63e4c4c2619170a2c7458c25a9164af2b12e493f57938822582a2e3c5c70b7214d283ec40f20f935262408d48af234d549ac876526a15e3e8cb919f0eca466abc6c4130ee931fe21e8c7eaaa30c6caa8567b863e0eccb3d578b881e1aca22dc39f08b55e26224878eaef31a2425556c397fe1c54b61565b886e07f2b27d779098a12fc970427784f209dc312964ea9ab0edca6a501f883e407a87ac79921e9186e171861a846f00cc11b5135885e596a17dc3b905f53c762fb8f1ca0f3104483c4fd982523f62805c4352015044e01e811287df0fbc00286bb07ba0b6a40ac06d102921be89a886ea91310c4a44454f886e153ab48c41b2d2158860a59620a9f301dca7c496588623772194c1df065124bebc38965043224babc3c20f042624a2ad8c21313514bee5b085871b9148262c895b0a3db4a7c8f6920905d247c294fd2bf25f64a7a495c21d1255250610a8940a9d30a8ca74578587ae0e5254acad3152e15fc54a57838032003c0684ad38b0a162c569578198c616146444321824e0c82438c8711352086c4b2577f8436336a67fc5f70bf217cc67f4fadabb63eb2bbec6970c851c9629c85370e4a5602157c2af0d715dee8b784b722e15de697284b925dd5dde98b84b926415d9ebb29195a2f65d9c8ca5169a2d2458c25b9164ae875d0c29e57758c4a50eabb9c13103a15da61139768aee317b43bd4f5583ba3d52a18c6cf28615dbe23e863d0c661d2c2b8576d9f764eea7c3cf870d815dae23e863d0c661d2c2bd5765aeca4d3c25c9368aed308ac16b5767896e461abb2c4bf098a4d02bb1c5d70baa3ad2190c4ff06410d8ea34848f291a19a41b142f9a1ee3ee47c2911105f24432bb0c079288d5d7e32e866106bd5d762fb85a6aeb70eec3d4437f88620dfab50c7391db10dfeb50837eaeb35d645ce85871d995d662c6857f173d3cc6bac8bc90b0e3cc2bacc58d0afe2f42babc9e31cdd5d562ed85d70baa319aba9ccf70afe33ea555c5d70baa2aaaba8cf430afe3ce2ba6c4192e4e1deaba4c36f1a6d092e314824aae8f076c3d494f30bda1742ba2c8590ae109fe34a885904fd2f9e1138be6ae8751a41b1574189260054321541d8c5a18ec36945278cce149a190c321283904463128110ae73083cb9bc21518b15cb666d971d84362fbab74d4692dd131be2ec85db0bae31baa6fc3e129bd59e6b3c85870b223bcab74c53706b614d25efcf61089612cc1024b35966a085410d8bdeab3b17642ed85d519053ea654c858b15b12cd659a8c9e97ef012c7d44be784520a52440cbe71102313a5f3c21504362f9a59ac20f17ed074e20a959c82bf074c0af81d3166a08645f241d3843a074a0afc21302bd5b8e332848e9ef319947bc56d187c20f5c1b24da5808a3ea40504c1189aa36921a7c3fd07f60ffc6084347869e0d1ab07c75d063e583a423cf8b108d5b26b3a8bcf0afe2f1ab60c3e907b60d92b5cd6831db15ade2c685911de15ad6a9e8364ad631984afc506f80ee)) (q (ReplayFast.packedGroup 6 0x36b4ade41238ebe1d7434a87488063129c4b8825900623dbca349071098a048c83a95cb11b2509c0188259094e3dbca349071098a25c409190750f6241dc47d9085007e4024028808b0a0607141a98147020240a403088df2a4e0654a4144ad80a212b2091c4c50a1241dc47d90850a1e421c68888d9284e022c28181228a1f1d7c3ae850e8a1311e426287610b9a0fcc2e185bb044e142484394a90cd64214b0b811e8a13131432580350ebe1d6c33a849d29762364804942706a6022ca5585030e5e4212091c5c307ce047c01f9077201201441a981c5028e0404bcd4031894e096433c803112e23dcc35088d727ae1f3c1b494a311b223ec7c9864902463e144a78f7f0a121304a8b45099f260da47e28f970e0a11e47c29427044a1d843af85bb0eb6172411390ab2b66190c7bd85350cce11bc2848f8d11a23cdc35e8484a1573dcc1f883e70d1e0c0c7c882e91bf93f163af875d2155253e3ae806d0976553ca67957b1f2d048e12c84a7006225c433c8f730d42235c9eb952d1ebe1f3ca5188d9284e048c7cb95331ece253c7bf806d1f8a15042529547896e545a7e2cf7f00ee23ec7c9836928e63d8c7e29517a8d23dea7e2c4b7007d253e03b85652c123dcc1f883e70eba0c0c7c882e91c521ce470d47cf84b6555c17082e91efe42a47c8412382460da41c595171ecd048e3af875d024650347bf96391f211a8601884a712e2096433c869d0c9223ec7c9450f8d26158c3a4408b8c961314ab24031a8d225c447d803127ae235c12c86792f621a72018c05f04b200c426284bf011651a4848408ba97a51a4866904521c100c64b8875f0eb61f3c12c9469129e237ca9397dd00be25c412c94690d42237ca9388d7294652f4a96867911fe0da428782e121c23f947e29533206601dc85490cd299e1504a39808b0062404a854c7610eba5efa7e2d0e10ec21d74bdc90ea929f5ec4b3446a18cf2017c848864b11f642a4350864b11b2237ca1395272aca00fca418503201a06340288353028e04040ca902c91f71d7c3ad87cf86aa587a2b0c0f11f890966a3488fb2a8e25c414784a71f1241ec02f909d0ec20fc41f3875d21b200d412c83011fe21bac338894e84b325c414784a71f12436401a88fb2a8e41ec2b08259103a549cad7425980be1d843ae8259224e1a0412e88ff05c21bac34790fb2fa622143e795aeafa7533cab6910d037e5f4a2b0c8fb2a8e25c414784a71f1241ec02f903b01e23ef42b087c527ae0964aad912684b31d843af875d0d1a5034375836905c2096247dd54712e20a3c2538f8920f6017c84e9121297a2074a9388fb21b25f7601a95ae91f741ec02f909d224252f440e95270ac223ec7de57d38a8201dc3ae83690e7251cc5ed81a12039551e4b8828f094e3e2483d909d07e20f9ca3490d92f66130c886904506064484174907b07ce0fb4a318b4720760e6c89383771bc941163b083f107ce1d7434782e306021baa54bd0fb094e022c04397b3097a069ca9e97d3221925c64b884a7053925c635382270cc20f544b897df152e129c3b0875f07ce0fb4ad986432a8e41d4bee97cb2fca0e4c8229106afcb1d7c3ae97e8afbb1d7c3ae97e50e921d2c2b381712fba43dabf2d07507ce0fb41c9910706de2962aa3d54709722a72beec1b312b9551e3af875d20e21a0cbee90eb0e921d2c2a0856706d25f2caab954701655f76bf2907092e35f74bef8a97094e089c7c4866112e256ccbf349719ede3dcc1f883e707da1a1c34283931f2e0c0c4b88f90afcf0f547bf8f6f0ec21d7c3ae86432fce3e5c08a97cb2fd3159c3a441158d0601b43af875d0e9204543a557e79ede5f961f383ed0e660dbc1c98a6687ab1d843af847907a95f8e3b085cd07e6170c2dd90eb219a11e4a5450198366069c80c57e18d120a72befd7df216656ccbee86a721755f7e253829d094e3ddcbef90b70972089c33086a70ec21d7c54e8642afbf1d843af822708f25f7485d866107a95f76253869905395f6e2948726afb351a48385483898a520abebc5630ea55f5625f84c521995f4e295901cafa3191c34e4a97894e0a743538a96a22f0ddc2a89116a05f0dbc81757cfa1e212e47cd502f8eb61d7473a8ea30f363a9254bc22707da0f9c1c884a7053a1984bde87610ebe56cc321847907da0f9c1c88a97218640bcbe6cf97220e12e4875502f94ce0dbc1bb902ea1873dbc83a84b920e141161b78a66952f170c2e484790af60fb41f383910eba296454b8aa30e72430c843836d20895f2ebe58f8521ee12e486a57cbaf963dec25e90ccaf9712d42618f7eaf7b1d7c3ae8782af7714b4393563f8aea578a88bc2e91bc1129e1f3828d094e170c04f80f301ea08242dd83df03ea0f9c2308fb982be20d6b1f8d00894f20d4a3197c3106a12cc03884a7051a0a0cbdd911720ee19e4aef8fb8a22f0fb41f3839307be13048759071216642441b797d09f7341dc84c90b9222e444c86a836f05d2192ca98825a92e30dbc1748de4906b0a0c023828d2f86129c41a897100e20f7c1f383ed2b4206f42b397cb07261184a2297bd096e42dc84a9075220e3ee480b57bd87be0f9c23083ed072643ac83890b32122404c7dcc36f2f7920d61f383ed106a0e4c7dc81bd030a5f2e2e183e701e6081abddc04712e15eb62b682da9f730fb41f383932f6e) (q (ReplayFast.packedGroup 6 0x26000804701420634001876107e217343af83df0b860f9c2dd83ed0b92089c01580f9001203d40798035065a369408581bb02c64fec86b910105b6190cae8856d2b42003487b910d2132273c86a8fed20ee1a1495f803b014608943db400d806241d47da8fe9219a405c112806508de142c0064031896a3ec47f290712122404c01b80a3044a0b9c3db4003800600c4000804700ea028423c83f10b9a089c07a80f3015e00ac01a83212bc500d600083f107be0934129866705b5002625895a70215000e0048035000651a486c40038012131c0879469000243540d390e7000641c4ac880810a5e0da4aef85410ac6438487586730d3a1c14b0d40038cf2017c34e88d727ae23fc1b49463000640cc1bb90ea834f11e424c80010ec217341f985c307ce16ec1f682270cd623ec01f94a92fc60e4c859974920e1043e0048479093200043b085cd07e60f7c2e183e70b760fb411386450c8e00fca5497d928d25ec4bf190dd11f61bf41c990b321e2118c848836f08aa34ba018d517001311e43b083f10b9a1d7c1f985c307ce16ec3ae83ed044e11bc004864b098a043c01f94a90c8619c4347803100b201fc03d807509523d9c1cd830b1ebe3dbc7cb8f9106ee0bc41128de11bbe379c13086d70e6a56da018c009098a089c087803f0982069c7b7875f0ec211e4321868f0b8616ec2e683f329523e5c7c2800107ce0fb4a318f6707360ddc7c88f6f07e20f9c18180311ee5069e113875f0ec211e4321868f007e00041f885cd07da172402382510566069c25895a7021600acb5681b981e602ba0d3d11301e63fb484c907700ca172a0abd5a7038e0d82087c0090982131433586670c4a192c23783672bfa016403f808100ea3d9c7b78f851f1a3e4c7af8679208a3e4435682f1021e143c7cb410f844a1c141bb8623103e0982004c03500123e2403a95fd000200d40048f8900ea011c23c8227007e094c83d8225065a02840c6846f07e217341f685c901e603d47f88fbd015e01940158da501f2042c80e800d0962142c8864035844e19841ea4009898600041f883e7221a143c893946320760024ac8907b06ee4114890909d060600c61748d1c8013143c1f383ed2a760e6a001c75f0eba1a4cbeb4001806254ec000800300620a142538f7f21f61314a3490cc8003000c0188281050a002400090b7021e43ea000c031050a0a040048227007e19aca3480010d2e090c12080352f8d043e08786a2806b16ec2e4945f0a6a06e401a90bb224a44340d38157295506e601a81b9218242e4b0b94aa83730bf40d3c18d29ea4062000d4690012000c0188281050a433485990d90d2e1a8c46f9527000223540d9903328be4352087c8df2a4e043a01fc7610ebe11e4bbe4009800600c4253953b1efd000e0188281050a129c3b0875f07be170c1f3875d0b9212640d38f891eee3dcc33b825900063e1435188d7294600247bd84770cda56cca6682670d2a3e447cb85710a8a529423084530911002625381a700620a147c4867700063e1414094bb1ec6014412c86a311ae528cab18f6700fa089c00486fd1f1a3e147c486771ee61a8c46b94a32ac63d9ca5d8f630202192c37b8f912b2a1c0c7af8f5b014a2a7401540099eee3dcc1ef83e708c63e6c22a8eae800709640188285094e069c7c4867728d23dec325954100620a041ef83e708c2089c3af87610006129c0188281034e0a147c482590afa51a47bd803f1ece1a847cb864b090a00243218f7303723dda004cf7b1a26237442b88d70c9619dc7b98f7708e20f7c1f3875b0eba099c13586911f22118422984a12a5e5294004941b0a961774765877f0e7239dc1d583a703465b0a250c48909422a3473c8df90e6e1b643d644a18e721b746ee44899dba1b746f844859ee63ddc3b0875f07be0f9c3ae854109421214321826708c2114ca668f911bea1b7477344859ee63ddc1ef83e708c206e62298a84807f09640188285094e069c7c4867700d6232c2528f970a82048a001c031050a129c0d38f8928d23dec32582590cee11c4333866b048609047c68f9322622364a13803f1ec61224252854100063d9c46581231f2d000ea13803f1ec623d41c781b902023e5c0a387050a061c5c242848b0d7a000c46844898cee01ac0048f670a0606e4a7a425980620a1425381a72a8e3e220d3c49900620a1425381a704b20d6ea3497b284b351a40188285034e0a04030849921b200d412c8031050a0a0454b90ba84b3427485d87c50f92528c41c8259224e0d6c89084890a130f7c1f3846129e5122684e90bb07be0f9c3ae8463225211543bf8ee686b71d843ae86910dd60b8418a84550dee44a212cc7610ebe1d7434a81230e96150413180b30cf61bac89041a7a8d212fc33b806100620a040d390b32a3e00d46d641a784b212fc33b80610eaa142401a87b106b63d5c32481a709111a862b381228c9312fc030952886b701843af875b0cd619241ad86a129061f1ca1387270a06022a350c7b1006a12fc33b80610eaa069c7a784899a2634e446c88d7284e528c04584890166177427a8515099217ecb1a46498ebe1d6cb0f450984b2439c284818d0366069c0cd90d5202640cc29688128a1312fc17e438f8ebe1d7434a838f0ea5096625f867700620a0412c94ef11be549c00081ad2165096625f8061006a) (ReplayFast.packedGroup 6 0x2f4b9082e10f76266a330d28d05764e2a298c2b923b9129e319862b0d55126623b8479094e19c431586330d56198423b8479094e19c43da97cb003e005c37f86f52f321c5c24c8719051e52fc35084550a6212e403092a926a61a0c33ec2e92b0d14c623c92b326da017c174867d2b0d126623b8479094e19c438b86ff2f321bec33080330a620a24350845509321b6425c86590d3e4daa36cc47708f2129c338853105121a8424c87170dfe5e6422a80330df619849a886530d3f0aecbd082348a63129c019847708f219c438b86f50df6198429884b900c24aa49a8869f26a514c623c847726824acc9b5936d00be0aec8ec94bc89330cb423b8479094e19c438b86ff2f321bd437d866108aa0ce419b8531097212649b5936d0ec61ab436c45318c5618f423b9355245e4d4439685310e520aecb7f9429083a27ca38cc661094e11e423b979525091c5e33084a708f211dc35ed2e309724bb2350c661094e11e423b931f09724c52330c4a7098612f423b84790ce218cc31586fb0dea4d1497093470cc24594355847908ee0a2414792a724fa017c019869f8ca60aec4a394bc8cc3198423b8479094e19c437f97990c6618ac0d986ab0d7a2bc2330c4a708f211dc33886ff2f321becbe586608ce35d9425e84c709864d0a253c4a70dfe19c434f44a788ee11e4be597990d42129c33886fb0cc311ec23e8af10b0a162c5748add0bd250a4b7f83dd150a17443ce8607160d129e350876308f211dcbcc97cb0c6618ac00f80170cc245ec8c3869f0df61bd4355919722ce466433d86ad094e45cc22a86d922b252fc8af82e900da561a36cc65100820aec7c3949e894f1ab423b917b0ca211e48c38289051e457c8ac84a70576238c360467188f211dc33886d7896a12ec8be46a195e2277c23c84772f321a842c886bd960225743cf937d15091a8623c84772f3218ac31e869f0df61a84580879f0f322a1458383bb0d47103484f46a18e525e3c580469f88f211dc8ca467389362b0a2c0cad315c6160456b4671a2f219b626091888cc311e423b87b51f05195e2fa89828c9318cc31e816b2169188e22382068b8b0ae4bd7456380da0ba447894bc8a971fcc45085128a67112c3d28527881a119a24cc62b0c7a1ca454e808508f211dc261979922e22c021d6c6fb05b10e161c295d487570dbc174825a86b7195c02088f70e310c3e03995a484ef19dc023853301ea03cc8e392e323ee152c954830f262a114c13b8527049a09449a88625057a413c8998d0e861f01cc8fb849905d621f492895f726ae15dc0fd835a84ef0acc0238073014247dc05192e3073a114c13b92512bee07ec64f840f2bd21acc7b6427788a6011c03980a1031a14fc9179137006e02f43eb87d310ae20dc1d683ab061e0cb41b482e104ed152e051804705ce54b49f4881903f620e492885c505d64d4498a96f308a623e2299d2e3051a4c5414192a901e6201c8fb43a7865a0e9a271c1ef1f7112a6326869e894f4f5cb1c44a1865a1ca2245c41128d91226b279168890b1c8cb3d43a98822287a0d5c1ab07510fce15e85ca86b71544652430ba4b207ec8fe42fd966a21da130c0410915096617090a8848354ec8224225a9565064a4c400986060022104c0f503e906e603981a7870e03cc8808f6c82af138c44d40f99ac603e2001c75f0eba1a541c4874a8003000c0008d4a81f3350c69e87991a8100d6028965080130ba468f400380020f7c1f383ed0006002401a866128d257e4be681570dea1bfc0d397cf0d16430c07c8f910df63e340dc8f9311f60e4c7bb8463205d06e63bf81b881f30024a348157006a000c37f97cf0002198437a95f92f9a12e4870877f01f2439c37d81b921b903e6004946902ae00d400186ff2f9e000433086f52bf25f341ef83e711f6118c07c41b98eb61d74a6c41a7806a0004b1d4157801251a4001803500021984afc97cd0ec21d7c3ad875d044e1bd437f910322121dfc0ab868b0c86548c37d8b0b220a1d9487f4157801251a4001803500021984afc97cd0dea440c37f91090efe430c88183f107ce1d741818d252129043e37f846681f31d7425c90e1212242cc3bf84551a85037e7bf9103200e425201ac0350012000c1ad40358012000ca348031afaa3dfc25b8f7a80130f9c004806f0b8601c41048073000600041f883df01ea00c401a84b701be03e4bd6805481f30f9c1f8830120e23f944b7909081bf51a4819403580060024037807300e203d41f8801f07be00d481d85330df60b6a01ac03107ce170c10487610ebe1724113803520f63f6c33086430d0e1a142bd90870fce420a01ac03107ce0fc418087610ebe170c1f685c9044e00d47f88fdf0cc2190c3438685073615ec7fe91171ff500d63b0875f044e07ec01a82e705e242748528661204100d61f383f1060200041f385c304123272018c3e707e20c042e1820900023fa483a903712de4252004c047000600041f883df0142002423b862b04a2094c4f080f505b600c4ad086fb221a43ec25a90d8806302841f38633280a03cc07a83df07da12c4ad381c702ae1bf4a918031006a12dc85b90951f6a037c80b40358b860f9c10384771fca4244859903303f6114c4d440318b860f9c1039129203a42ec81d8fbd1fe2427422a81fb03ca2f92004c3f10b9a0024006c0f50371)))) (q (q (ReplayFast.packedGroup 6 0x18c94380f3013e4bbc8ff89d504a658b4b7892b505ce2742090c43b2965018e23c80390982018c01b849902424ad43198479003e03d404f92ef23a6275413d82b92bd22732031c0390982126423c92ef08f203cc07a809f00c647fa090c039098200dc24c84790242203441c92ef01ea03cc8e991ff057259aa090c4790072130424c92ef08f2164c07a91d281b306c44ae40378072048425d80d9062211dc01b86ff08a64b9201bc49901ea03cc01c8121097603641888477006e027c0ae8563050e4b948fc91c92556028c34193e9042208544ab4037862200e401b815d8dfe037201bc017003e1264050818d01ea03cc01c81210976036431584770ac60bacad292e523f24724929923100ce028c2a381fb01f6079407f803702ba4a043f582510fa65762090c0d9093218ac23c801f002e11dc09080a101ea03cc23691c525c247d498982eb2b4a493c91681e501fe49f412996f5131d048623b80d908f204849a18499062e4c4c146828725c249f4953867901e603d48fa84a723890c5e23b80d908f20c5a236c47908ee0c5e22992e08243036423c84770ac64b84229931281b30c4401c84b5098211e406c84530dfe4bba06cc0d90072130425a847925ae158c97740d9893203d40798039098212d41888479062e158c8e991ff0076028c031828d050e4a1c95a82b90b2601941738809101a1f6c3ea80d9041a02f2031c47923a6028c01d862b08da007c00b80a105d6569492d92370242018c07d81e501fe1f8c94387ab04a65bd4491456389320a4c2c04317898212d423c86ff26410c4601c847908ee0c5c2b1858106210a4622b82908ac7115432385628b03126400f95a5002e0bac01c86330c5611e423b95232bf214ec2bb85808c8f130425a84790c8e115218bc039093211e418b829308aa158c25a84c10c8f1164977456388f211dc2b184bb08b24b822b1c45925c9115623b8454862f00e423c847706230c4418b84532f39115622a84b509764d7a22ac47908ee4d34260937a862f11e423b9796862300e423c84570622116496b431188ee12d4148c45925a903f6329949e81bb11dc06e84b509764c5a06ec47908ee4c842609312807303f401c849908ee0374188829105160a4c2b18317262a4a949949279062a01b440493d7297a1bd499543178ac60c5c01c849906220a4407e864700da1a0c328929308aa1bd433e92908ca303f4323806d0ac60c5c18880dd08ee19449ac9395062a20249eb94bd0dea4e62328c563062e00e424c831105260a4406e84550ca20aec542907d142119462b184550c8e0c5c01c849906220a4c14580dd150a1bd44d5939105d228ca323c563062e126401c831105160a4406e8477255249bc95e92c505760c5422a97a08ac70c5c01c849906220a4c96c92ff08d2115c54243178dfe0c4218ac2bb09990c4606e80fd0072126423b86c3062e4d3c903938b0ca20c4437b938d25ee19ec35684e705da2cbc18a856311d64aec24194670506527c946431181ba0c5c9c586c3240e11dc9a780fd007212649c78647257603d435091db057a1a0c62f881910720b9cbd78311251a115414693268c8f11dc9a7803909320a1c141932725ee4a3422a86612f490c5e36180dd01fa00e424c84770cee12dc8fb93510e321cbc9548287262a4b8c323883911da2cbc9a986f726b2115418b464788ee03f425b867701ba4d4432388db0d391cbe23b92e305ce56ac62f471981fa12dc23b849900721b0c8fb80dd26a21c6493f82bb25c51c66323867705064b8cbd492a88dbf111cb8c46c381e612622b1d38b0d5a0c5436f92bb11d60a0c47286610d850c5633d856281bb126407a80dc84ef16d49dd40dd81fa126423c847701e61bec37886fd0d420c5425b97ab04ee4d4c8fb927f00ce028c27382ed2c9a1f7406e4315a3b64e349c7920708b2019c05184e705da037418a87e110751c5e49787de81fb11e424c803901fa4acc145936905064a149768287263e03d48e886d988a60c2e15c97a12c9903f623c8039093203f4942830b263e0a4c97693690cf203cc07a91fd23a2129e0da8c5e861711e407e803925da0e7423c928504ae11dc9a0829708a6196402086f50df64db49b582e905765254a4f41b5a7b2593207ec47900721264148936925da0a3498f80f3100e47f201cc6330c561aac01c849908ee0c2c07e8277269d03f624c8017003e11dc18580f301ea00e4000862b0c6611e40a1962d01fa0284128825313c212dc95d91db0d06481c051896927d2079492281b524750c2e00b80390002007c315863308ee11e40a1962d01fa1264050825104a627849b492b30cf225a407a80f323a247f40f280a3246a4fa40da830a81fb11e423b84a70d424bb201cc6330c5611e401c80fd0d564da207ec47900724a1423b93410082005c00f84990142063431980f501e6474497691fd057259340518809101a4f5c3ea952d017a4acc0f2827d04f648d41b482e1036a03f492c403988ee00e425386a1a5ee12dc97140398c6618ac35580388d3f103cacd4039802e007c24c80a1031a18cc23c847701ea03cc34f84b72f5649fc8fb803901460ae4b268809101a4f5c3ea952d017a4aa489b827d04f606d41b482e101fa494234fc633003e11dc9a7928d23b6481c02080a30572164cbd7880d25761f5441c827d04f6) (q (ReplayFast.packedGroup 6 0x11562fb8454821f44ec15d90ae807318e43ad862b0da6139c08780f100721d6c23c847701e620e454889f70d7e2a82087c3df07ce043a01cc75b0eba2bc401c86ff0ff244ea01cc47721ba11e487f8029223a12dc01c44e78eb618e431586d30002113c23b88dd11ca236c47484e71fae3f94bd38fde91d30004014847721c24194bd390a491cb00a41f883e7060e44b47fb90a109ce0bb451348dd88f243fc23c800120aa3fa4014910307e20f9c183909505760bb44f348db95962a9c35f8a0090770fc441d48d594ce2c1c39c8ae8805300a45784871a8165b3208dc5df09ea046cb6148138afe185a3f4c27f11b51f7630488128f771f6c3dd87b50fb9190630b83450afa00da253c813125e1ed4b2f864112c11266bdd835c88ab17d4567402984fe2c1c25386f70de2126446a86f50daa17dc01496f7123e223c10a861708aa29aa014c5f7094e00a437b86f10932235437a827f0daa11e43f4887102fa182446e8787123e223c30b857d2edd2376215843114a921c64388813135a5b3c4f084550fe51fa62fb84a700521bdc378849911aa1bd43f4861708aa2a1410d897d16922a523f4c7590daa2304461891528561e1c3c083d1085629bc53b8a7309921fa42744717881a5842253c029081a239224cc7db2d9e1eea014c8dd00522a1410e895c8053237446a86f70052005c2348717078e23941eb84130822536c2538499034a2572472c6f704fe18e4319946d0dd51c5e014801708722674233841102821c5c253817d0f6d237637b88dd11c711a41e089de91bb235437886f50dee2374542862b0c7a1ca413f82150fbe198454e80370b2e1eb44e0466188ee11f4099866091bb5b3c3eb87df002e0094068847908ee29bc4bc89f3017629ac8e791e291ab09fc46a88db950a1e7458348d584fe18e431986eb289a224243ed18510fa464a468c40f280d188e07486229197589cb7b48c781d24402448c27f0ff32c1c3cc8b008fe71fcc2ec8617118624243fc89a10b4e08544f9487d896e469243bc1c50a7921d651d852d1df520ee00082d6907300c4bd94837887e1e8ca17481981d25812409c8132e262512409c21d2b611fe6537821513611fce4e3821515151f8e44688c68f57126c2744641ad9a24d2185c79f206909fe13f86410fc60c2c3d0901f0fd50c2e55b830b0fd609fa185c7db04fe1f8c0ed87ab158e132418546a188921a823f5c215138119262d080368617112c2f585b50bea0c2c10e9605040a034c4ae8add27ba5c643248ae90daa15fc27687e79122185a3f1c27f0fbf086c4c747d7883a1dfc36793932c81195e9ee865684ff09fc0fc8a85087e1e94a1a801f002e0094234952501a21f7c88d87d70dd203b407b87e1838e00dc1a247df950a10fc3d294352f0e09fe3ef8a85087e1e94315801f002e18f4234952504aa27043058feb292223bc51b87d304fe581437a83c701e60a623efd0fd15091f762eb8a6e8fb717642eb8aba8faf1e9421f89d30f1e181cb33454f8a9e263a3e9c4450c160814477838b08d111961d784648f9f0ebc35147bb8bb6175c4bf47b792ba161c57447b58f4e28ec38996cf0d9e107c315863d1df6122c086899d08d255e4acd842308720e74849957f006e27dc50e8aa314b229044d6840105461d6418d81d72ced1ec6315863d0e522d2439347ad88f218240b5817d2ed51eae3ae90968eff107436787748eab1074b3846478c8e5ddc8ba47378052005c20d80cd0e6b597c0a381ee8e5f18ac31e87290e5a1c662f486c38f4e1b3cb7f46a18dd20c1a33ec41f0e5119ce20f81f68cc317ac29e46578c6618f43a7874b0ca3112cb8c4647aef612fc26293128b270ef4234458190ea32ba2b1c31f075e10e41c844a78c7218ac00b80250b26126425381e50b02034436991e90ac6086449a86bf12c1158e57b86bf1415129e4c48993094e25b432b85a68933164c31c862b0932264c25386d312da1afc92344998b26005c01285810ac6034410c84992361164e558897f0432252a253c7170b0254ac49484a71311160638b858112ae085ca958a7e8b03086c10c952b128915be4ae821915e1158e5058017004a2ac406880bb2361153e10c895c8a8f1afc9b144a7843a25e224cc0bb1269082623c910908ee0f7c10497ce88db25d44cb89e313090c5e2fb96ba86171e7c58042518f0a06c62b7861682871fe447440d98992153a01cc00120c244748968fc12752428201bc039006e161406c8ae8806f03645718673006d036601c80d901bb2bc42c8895c81b3037401c8a2515e2162c56e89c1147a083c4c74063887a595201bc0630ac600dc54286ff08d1018e23b847900c6126401c80370286036206ec0371509036623b847926864334319862b003e005c07980f525c247d48e280d90142037493e82532c5a4a9c17389d52de2274206ec47708f24b84319801f2c9a0ae44ea8809139a4f5c207952d0d6609f495340d988f211dc07a91c525c24d0c06c830b24f9036604f828d01b20372031c037007212643158479003e005c2608063014203cc07a92ef23fe474c12892b505ce0c44943828d264206c44a2893b2bd24fbc12a4311857252542c9425188f2474c977828705064c8494381b10572251449a840f08c205761f182d480c711e401c84c121f611dc0a18037093218cc315801f002e) (ReplayFast.packedGroup 6 0x45242bd83710aa234cc73d826d2f9e12fc12f865f2251022e3af875d214d016602c91490116023e7e29108811701648a49089218e1d843ae8683011620740f4886105c2411c03b900105e25ee489f408ba1121a0c02c9149218e000483481ab1f3600cc3af875d2a4e21e411b911901164514b23880927ae07a4430904700ee159c800875305e21a3489f408b8eb61d7487795492f7a140c878808b225101668448059218e000483481ab1f3600cc0478817103a519c4419647228a0db403b807f2002442414585230cc244fc37a829a86db431c000906903563e6c019908900b2023c40e9527208e066c043428b9f3655b4be79549223106ae86383f10b860f9c1f685c9215e06ac037807300ea01c4800830121124424823839105ce0db438191490af615446f041aba18e06ac1c78499075600041ef83ed08c60d7c340828b1a591a063af83e70eba0fb41c983910d0e5fa2231c0010ebe0f7c3ad83ed08c5126600090690ebe1d6c1968339298e45121d5c38f035600041ef875f0eb60fb41d584638cba1264a6343abaf7a4524863800107be0fb41af8d2d051642241b78e3287330004834875b065a0ce419b91451a6240921c7d12903560eac1cc91090cee0e3a1d5d129229219d41c7d0af000241a4326974b000241a4b26825981ea3f3a0d5c1ab211254ec3af85c30eba172412c94810ae1096688c910903fe5f1c1c795c5229107fe00b82290ec21d7c25d84b5225243c4345865f0c8506ae88c90c70356411c12c9109119207fc40b94670e5d09661f383ed04ae0e447e2904704ae446400090c70b8617248a485750a9251dc14b96208357095c00090c7215e0f7c1f3846307da096440d88b9035612cc8a483930d020dbc1d582971a6d0eae00b87610ebe51dc34485410e7a1c148a2865d0c86114c52941aba18e42bc88c82591036215c40b946704ae0f7c1f3846307e244240d583ab227e0c0c17497c50e5f000483484bb096a44a487884e50ada3f3c119913a8e0700043af875d1a3a1e0c82541ab84ae4464863800120d2170c1f383ed0b9245241c9857106de0bfc812833703550eae34681150976096e37a912884b31d843ae8259221201b40f494bd011e0b8489f97b92291096625991490d020dbc1d5825b04b244fa33ec68d022919861f383ed0e660e4ca504657a1e244ec000906907e20f7c7e782dd057e3042324c10527ee0f5c9dd463d802e0b6c16b80a527a9078600b8441054a0c7c9f88fd303c20fbca45802b20de5322319c40b0176503a2e7c3e907b60d72253c2b90b9d11f600b80c929c10cc6bac833088ab3c4c3ce8eba86633b3c76b8583174100b64408ce5005a31aa01bc03717c208645964037841e084c588401795e2005c3f584a6802f005c3f48ac708fa00dc19887ad08aa129c58396bb2016235430c8a3288fb00dc19887ad08aa18cc23e8aab123e223c54a86168c672bc43ef84a68c575b1c77d461981d25c822a7c8a1111511f65a480370c5618f40f9867d0cc1055e2fe875909ea175430b88c1122a229c3c287810aa60f440ab447b81d2111ca1e427fa08e15448a44209888e4d8206ec6090c4500de54e801715e21fa401b80dd0c92167c13f854f006e005c0ed965f0bd621d410493f50be218243f9427f806e167c578827f002e11ec23e87bb0fba5d1a273c4450f25129e00b8a8488f3182c2b7447788721eda014d1f32b724c2a012c43b2825007e2079702802f129c00b840f005218cc359801f08760a94b818f9e803f2bc413f86330c7a005c20784a70d661d2c32b801f08ee11f4a238025087a2894a038461280a235439786190b6a11e427388770a6911e600b82b3089e00a423c938527624b44a5c930c8c333fe401b89d8804b1c0c2538017003e009430c80ed019a5e7c07b86fd038258aa381c8e3094d195e25380170f4e164c3eb4655819a0b52253caf10cae224413f8017005218cc23c863d08ee1eec066941f0f621cdc899965f0b6a1d2c32484a70fb65dbc46a939726ae4bf49cd939f23be195438186fd00151f6e00b87bb2cbe1682253c4790afa129a3ddc54f15e1195e00b86cf0f4e5bfc2f486568adf1e8c23540398f325b3200bc039131e005c2b747b7875e590a3dac43b2ce500e601c80170caf192454e44a7aede1eda01cc5eb169218ac3da8af10fb6076c01c93f50be2005c31e86570e52526c2be859f0c2e182446189c11212084c253894a8caf2244578464187060fd231cc57f03610cc60148f610c16195a00bc62b002e0cc404f937d07821bfc14f86392de2095231cc3310782027c319862b003e005c14f829d04aa51c4a23446d887e1e3a198c62b15e2113c319827f08aa1eec3558331144a11b43cb87a70c82230c48487e10c7200da3f0c9f715225b34550463991b62bc2236ca2515e209fc01486390c6618ac23c801f002e18f4012911b08d21c043a586d30f6a513406880ed01ee071c0dd857686632bc422787bb04fe1154319863d0e92237407987e10ff22a7441c8037147a15f40de81c70c2e57cc46089c1122a0cc4107846c8fc3104c3d384692c221f8246ec01f002e009446e84130f4e1ed4a26961101a235ba46ecaf104fe11543fc8a9d006e236e2be8ab71422169c580483995e2165c54a803713ee2a442d38aa089cf2c04527871515b90cc621c83310d65))) (q (ReplayFast.packedGroup 6 0x8d2040c059225200fc88480071a8e0a2484490af00da533c442881f00bb52f437a913e80b300fc88485c30b92016488c84bb011a001c0019089007e442402e913f00b2446425d800120d21934040405d807e442402c91190ebe170c3ae85c900ba4224a40803f2212016488c84bb0b861724046d1490ae2571202ec4bb000241a4326806d00ba452424e953f2a9d017625d867c80b300fc8848677000241a43268699000e1d7c3ae80590006422402e8f9b011a12dc878856d0e0250341b495312aad023600380590006422400090690c9a00fc88481150d1a44fc040c183215d01760038059007e442433b85c307ce1d7425f805d016615043a6838b2f35017600090691106237c2544059807e442402c8f9b097e0004834864d2a1212fc000906900c200cc6d64059a292001c1f883e7038e0164038805d050e0e1c2588f6d118e546a02ec03f221242240368007000241a432690af00ba245c89f808101ea1bc432b408180e2071c00090690c9a52b48a28d11102a236408094670102409202ed089007e442433b800120d212dc87894ad0ada03d489d8fcf01e60afc80082e7062501668a4803f2212000483483f107be170c1f383ed0b92411c2bd855100b242241cd88d306ee12dc878856d215e0b5c89d82bb1b1d016601f9109000e0a1c0398d47014212dc02490f0807f005c02c9149000e1d843af83e707da00fc88c805d011a44a434495770cbe5564ab4904701aa097c3219025052642241cd9477002a3e6c1bb84950322165449f408d80ba0004834864d011a4094040946711b201648a48675000241a4326869c811b017401f95d32231022e2338fb881030004834803d0ebe1d6c11a8113065a53f48a2405d807e446402e808128c6411a040c5c307ce052cbcd405da1e20004834805d225213147cd95e1227e03d47e784af0d2e422485782e9094d0176000906921e2010401f91192aee411c02e8f9b2c921bec800913b215e0c5440895270abd017634490f1007e4464003800120d20f7c2dd83ed0b9201d414995a72a4640941b291450a7a024201fc0592292170c1f383ed0b9215f401f90f100ba411c2ba85490a5e42241cd83771cf6130426191292b9a3e6a02ec03f00b2452402e964b22510176000906921e2196402080070ebe1d6c33a84c1044a52eca4c9145204a23641ab8101036e509c24382610096140cae38656807f00fc344868f225201742638f9b0ada1c0202ec059007e1a5c344805d000241a4894864d2112452424e808d11b2235c7cd946727ae022a02ed149211215f42e183e707da17248238575073615241bb8e98807f15f402c9149000241a42e185c900ba44a43268081093a235c9eb803f208e15d4a99852f211100fe02c914900ba44a400090690c9a020424e88d727ae2364a33808b1f3600cc45f808d211208a401f8665021d02360009069229244a4326849d0066237ca93805f2c89022e003800120d20b7c84490af2a5a593480080ef1f9d020602c914900ba44a433a857d000e170c2e484c71f3601d4aef856d06ce50ec89f913b200215d4be882df11ae42249eb82f100ca097202ec7610ebe197c12f945280b3170c1f384b32f360164894850f22321a4c3d787610ebe01d412f8f9b0cbe130c87840598d2601642578f9a80b312cc82380070a1e44640009069006601740ce84c7011a1f149eb80031f8a42241b49538800f431c0d58f9b00b2001c8948081011e0004045906881034524003912900b206ac7cd90c7000241a40409109023e0a7cac8411fa18e0004844829b2e9102063268033097e16f4a848e7d07425892003d0c7000241a40d58f9b07be0fb404091190366047c8a48007228a0d7c19c87051c86292c429835b097a422487891090cbe00fa003c017023e45240d58f9b218e020488c81b3000241a401987610ebe19740cd864307aa1a2c88480072111066e08f914903563e6c8638081223206cc02c800120d208a4844836f10a6295c19b84c3204a576c878411f80b25ef2040c05901025ef48a44081802e431c24c8059035600043b0875f07be0fb4231835f1c8638cc525836f06e24224823868b28be190c884865f2f9d01660d58f9b00b244a40408229035a442401f800120d2431c0198369023e0dd48a2866921e2131429785c307ce557cbcd411f810206b4884869703563e6c863819b0366411ca2f911880b3020411481ad221200fc34b8059218e000483481ab1f3600cc1f383ed0cba197c8a290f12c8e204443c811f223251eca2f8394835b005c04082290356431c00090690ec20fc43af83df07da06b4894868b0c86197432f865b2ebe4514be7913b215e0b5c19c82bb1af506b6000906903563e6c863808b835a16f2040c369218e000483481ab1f3600cc1f3875d07da42241c9839109664424aab8817103a519ca939647046e451488c83990ace08d4af7864d22510166863800120d206ac7cd803307ce1d741f6805906d2022c0409089072205fc03f91092aae205c40e94672a4e591c11b9145223257bc1cc944b2251020602c81ab1f361d843af85c307ce01e4134808104ea442412f81e9225212fc43d41e9a18e000483481ab07be0fb432e865f2ebe4514be783391a4d022e1f383ed072601f41ca4059a18e06ac7cd87610ebe170c2e48059010201f488490470116) (q (ReplayFast.packedGroup 6 0x58dc606400d800e02cc09180030062017437b800d1f2e421c89e811f00da172a006c007001a02cc001812300ba1bdc25b875f0eba02043a586250dfa53cc22780910306064406a94b88323127c8384183893e4382040c0070166000c091805d0dee1bf4a79844f076a0204048cf6f1f22022ca5c4081800e1bf407a80591a31017637b808f20ea0fc41f380908063001c059800d0246000c1f883e700620174040808f0dee0246181910305d235e2047c00120aa0aec37e90fe810302cc003811f0976001c059800300ba048cbdb800101024164047864d0e260242040c0070246071c040412387be1bf441d411f8dfa035607a8058811f568488a80492bb6023a048c75d1ba612ec23887330b8617242b891152b42372438297b50e72551437b911281032d8400385bb29e6373410c8c0f01ea507a02ec00107be0fb48249075097612dc83b9071038e1684040856d012214ac83f8365210a402415d833d1b050036001803f2f86000414c8d4a800702cc0038003001a54ec06a8f97006200047b585c307ce5e6c43d83870c3a3e449d48f5b023e0174aee8f7a823f00041f883df05ae022c6d540319efe11c433a80011ed61934111803109763e1404886f70dfa3e4c7c88f8d0e0a5f4435693c481ab001c059953b001a000c00080d50062131c25f808121ee415488380910446193433a86f70dfa441488190ff0e0a0aecbe886ad141e4f1206ac0d5000e0f7c1a2811f002e000c1f385c32f3601f4091887b04520f7c0c185a1143e2eac77a821918c5060e2e185c90ae23bca091c3df07ce170c2a0887b0166001c01f800d00020fc4091859f0dfa0b5c07882f900b259e46d4412387be0d1406a8007023f501ca7940d58166001c006953b0006170c1f385c901aa0e1cbcd857b0062047c0408f971efe3d9c2a88d150dfa022a06ac5c307ce564406a811f10f60d1407496fc823f000425f803120aa020437e90ff022b0aec68c40d5ab22352c01880810dfa022c68c400d802e0fb4143830f0b920454085807301aa000c11483f10b9a170c1f380f3001a00ac04c811f0fa215ecbe0859f2b41047e37b8306822b01cc14383f107ce069a059c03f000e0fc41f3811f20da02cc7b9828700e6069c2dd85c90b860a1c07a85cd061e515c80683ed0216005c816807301ea3eac11483f10b9a03cc0068fdf2bee00ac0fd81e5031e026458640d5802e0a1c187807304520fc42e683e707da172402481b9001a5852059c003215a19d408a80d5030602cc25f81228167170c1f3979b095206fc46b859f294615042b280b32129060e8569099098e127446b94a32ada048ea9d9094823f000412b811f0532047c7b981232132131c6a54123822a047c7b980330326425428790ad030606fc0914183a15a167c2b28123924a40b208fc1150cf2035437e869d21422364a33823301ea3eaa08ac00120990356000864d209902463af875b0cd25f6a047c5bb0b921a92046c5cd0b8616ec2e482e72e9d022e0008f6b05763e3202cc00101160164830408b85760ae47e0408180020fc41ef82d52bba20ea02ecf9100023dac32587610eb656fc46c9467099a0acc36986631f26023477b4059857a3e92004d043001240fa01fc6ff000d002617482bb1a19001e0048059225200fc88480070eba01740409119097a3e6c1498d668103001c01f910900b244a40048081000241a41f883df0b761d74aac9025215e13947e782d503ee0ae40f28c128103000483483f107be1d74be782930df642bc16b913b0576346a02ec00900b244a401f9109000e000483485c30b92020434380032f7a035484483690716555c2b9881700ba519cafc95690cb65f3c89d823304b102060048059225200fc884800707be170c1f385bb0b92020404785710af642240df805d01225f3c29f80f501e607dc103808a812301b4ab48685227e1bec27290af22760fcc7e7405d807e4424036800900b244a4003800120d20a4c7cd97cf215e00cc32f95592b0240947e782b9012220249eb805c81230004834875f0eb6044c11884a1228902068a4808100120164894803f2212001c0489047022a446408f8289052642247cd97cf2a2a1674812411f8102357208ad04722920f9c1f684bd03fe3e6c844839b05260ddc6994091810200246ae8059225200fc8848007000241a41f883df07da0a4c7cd97cf215e12f432f9119037e568c2ce9581228a40941b28fcf05aa0cf415c8d7e8103002402c9129007e4424003800120d21504040908901aa45242a285510e72024488c90472aae0a4c0df88172f9e519cad1859d228a044c81240d58ebe1d743438748812300fc88480090936355a040c541290a048c13f400980b244a4003800921120a246a54009802e016489487610ebe002489f868501021aa454c86428103005c02c9129001244fc34280810a8200fc884800120d21d843af875b0eba275c6a68d4f2a46190c8a286450cbe43c404688172aae0da439c87532291002604886d504ae0fc41f38009215d024600b86d504ae0164894876107e21d7c1f390af06060ba450d905681030164894803f2212001c0408091227e19ec06a8885103e023c844806d297a42ba087c6dd1a89023e2e185c9011d0356a6784a5211201aca4290468123016412d408fa90a000c2bd408d8082509ca3382610e2a) (ReplayFast.packedGroup 6 0x2bb2089c1132449009e2b3859e803b17b43394015803a00541dd89dc802b089c00a83d7003a08b41ae835f087a18b431f96d50e4e04fc09c8023937a2564105898a803b277400a843914c6005421d8a2f0666008c30281c7003a1d5c00a84231496283418d81d72b3e036c3fe884b12b205441d0837905ce07f2011c015087e2c0a00ec1c70ec6008c00a8439087e10f431a862d0c7e1d2c394930d04524a8400e802706ee0dbc92592dd07820602199c3330029071e00a81c7066710f44de40db813e036a15ac6dd01ae4f3a0e3c2b515da083c316863f15fa262c51e872d038d0ad64ac821315d908c636a802905da0ba48f741178fee4e8a011c7130046005421e89bd15da045c0e3c7a71475008e00a8a0d087a10fc54c802315d9002e31f86350e962acc35f800b1606298c39c8ae4804706940e38a3d12b2164457e8ab30046169c2fb8b02838f26f408bc20f1315005600a83df08ce1e5c00140238f322c0a00ac11707560054011801d045608b420983f501a2015a08bc117141a121c20881c712b2117c35f8ab2838f0ad419e8487082210342318a0d022e18ec31a862d0c7e071c3948333034a08c429d43338c5a18fc394822701ea0cca243c2b504560074116890507e9118e00a80270382050219ec33d08c1117e4c8821915e50cf620889dd13160fcc576821912b10cce19982bf057a49ca199d1b7057646f215ac117056a0ccc2348411081a0cf44ee43a9a61e0aec94d433d8c5a0054013863f044e036ca6d8729067a28344ac83a9243a0aec91243a987520aec0d0915c875306848b6433d889e089c19e845f0752089c243846322b5121e15d916b08c706844ac445fa436488c8a98653057600ccbd1433d8eca2bf2199c467056b08ac11682b507ea076c0ee8333067326644b3820f15d90cce15a846103b6077400a801d004e036c1da94db0302400c4ac41a595fa0ce45254117800a500408b81a4856b117c5f389dc834b069406d89dc83cf03a418041a58822079a08bc0052802104420686350c5a069408b82930d55079e57689590432262a08bc9dd000a50042068411034a113c00a8027013e0ed4a6d84630c5a18ec1138a0d03ce25644c581170da648620f3c63b0c5a005401181e7067a0ad415c86d301a246ba15ad41d2441079e316863f0e520014a0083f703ce507498241e78c5a18fc394822904560ad415c848701de0c0424e83330932249c4af893f126e07540f38757085a218c835449da482487cb1991ea8933045c4c54487a83a479219bd27b25b60ae48e141a588d20054013863f044e06944ee9553013e1be4a638141266a49ec915833d08c506960d2955313b9069623486350c5a18fc37c94c7034a027c35541a5802a009c1138141066e0694231c973127a08645234337844e068c49e833706764a5a19cc71515b1069691592430672486206dc229044e036a0ccc199034a06540d09216834b06648a8818f22a906660d281af033245321f9c09f17cd0fb639c838e87ab15c42b9873302965a8a1d5c1db0eb6107ca0043a993d224c408b896a873317e430286031e510e4e54083918f3e2bf21c7c31b2add0e2e362838b0f2616d42e0942907b61ae21c5c3d707c650a42dc86b88703066ca3f43758e860a6a04ec09d04760a521b8c6e90f290db636b917886cb1d5c2ef885c86b713642d78512869b111c0748200862b0c34a53426184c21e4206cc1d701b10c4e070801685f3081c833819285bf1d0c39f806c85870b0c3b642cb8fc6135a14dc6070f190a2e16582d107e90296052804b002d09fe103827587ae07d2130c68d28521abc040425f80f6515212ec4f50be6155212dc74f2c1e1d2212cc04f1ef21254334877a84831ac411bc0a909a1005e00b834c846b005c1d44233802e31fa118c0172e81089600b976c8447005cba641ff802e3fba0f4c0171f4506e600b96a88367005cb1841ad802e2fda0d5c0171f7505e600b8178834f005c7f0419d802e3e820cdc0171eb9064e00b8a1e8323005c4374183802e5af20a4c0171af9048e00b9732823f005ca1f4115802e5ca2087c0172e4d037e00b944081ab005cb5640b3802e35c2048c01729f1023e00b95ec811b005ca6e408b802e21aa040c017029101b600b86428057005c015405d851e5ac202cd461001e57ea01fc4f5006f177cb61400d80921242004c9152015001e00b8be720ad000e0018509000d000e003803f000600247c480f3213a00247c4800120ba0fc41ef85c307ce16ec7f880f51f7a0b540fa8207057200c4000905d0376070481d80ff2039002684e800120ba00cc37e94f3223a113c15d86532f45000e01f8007000202cc001800d010a0a6400486f70eba353c1f883e70606347c01b810f210500de000805f011a0ba483283810ac1002604284bf006e1bdc37e94f3089e002483a808f01bd002600083f107be0b5c1f383030a1e0024824811520fd002600083f107be0b5c33c805905d244f4832946300662494004405980be561a01bc4bf098e000482c907721ee017c12091130b960aec37e9110801b0034003803f0166000c120803707e20f9c181800107be3dbc14c8f9105d21bf416b808b1a1900de00380b30b86172494c80370376071cb1f403787be170c1f385bb01ea07d4079820707e20f7c00082d500621bf402c4031806e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x227c33a846f04262be44c38a7d15ea3bec3d1810d14761c4c28b467582a6075c33a82130d031774557466188de11d423986608cfb0a8c99b46778daa1ccc33b467988ea11cc3ac85fd113519de23a847108e617ec274971b0aa5187e23a84710c3d19d63ac85fd0c7d19ce34f899e8cc3177432fc4d90a9e144a32ecaa9147a252232dc46f08e6178cb5296cc8cb302c426c463f88ea11c431f4487ac0a0b8c2434657ae3613c232ad7c90ae5190e3ac847508e6190a329c46f08ea2ffc38a94b08c9b1d94288461f88fa187a325cefb15fd1926b1a85128c8b1d6423a84730bfa530c4f14643a0161804a61463f88fa22a42aa463dad9a1afc31dc90f111a137a31ac8a9113e144a319c6bb0ad918b64a18a752d9625da30ec5ff03ae11d4239858306ca22a428d45a5a96a22d228dc47508e2054c2aa45178a2e169428d461b847a1aa414f45cda1f217343cf879d1e99173687c8ee50f323b9a2e4c31f0762406c820802a8ac315849af84b926f5158626284bf2699127636787a12d9d11f6239847510b90fce36e908c8757106c06693fe87430eac1d083a31c790eae5c0839f17450ea6779858b1e5d0e460d6960d015d0e0609281ac86df398479a87151e8d0d7e2fb85f91a110cf60b497210392038407280d48667076c32485d086271aec3cb96ce85f3159417542df855602ba141c02b0282051c063960a846b106c0fa423386365052116c449282508ae074830483870a0c0e14005800a1582114c0050459089e002831281b7001406d40a5800a0292112c0050701088e00282de83c3001417c41c7800a07820d9c0050c7906b6002847c802f001400b41ab800a08d20d3c005046506960028224833700141114193800a3dc20c1c005036505e600281ac829300140d5413f800a05e2091c005034d047e002819a822b00140c94113800a060a087c0050291037e002812281ab001408f40b5800a0452048c005021d022e00280de810f001406a4081800a0242036c005011501a6002808080bf0014036402b800a00aa011c0692ab500560f781f107ae002e2da8204800b0e440058005004600541158227093e071c05a836e80472bb4002800b13ba0e4400a8333004618b4002863f13ba0e44576833306be1ca404f818d002a04fc114822724ea4a8c8b6930f0066017c04381a50f8e04cca338112866700544ac821d1501008e01187a881df10d49e940b595020c345174005801627741c880150452089c1d5841f08860014b67849d0dfe0a5a002c9dd0722187400583ab088e110c77d9417002a08a411386fb2aa60a641ab83c501de28ec5a486ef0b4200145768fa907524a7c8f8400593ba02d41c8800b0756111c2258015067a187400283f3066629ea1f9c3a9061a2a021d4ca19043a24da005c391001617321b7c9ef1426281c3cf8004801727741c8800b06de08a4113809f2cdd0dbe30e862d0c7e0d7c394836f03e63f541eb8635045218fc11383f3013e0ee414c874f0dea1e3a1b7c35f034a18b431f8729031a00541148227027e027c1d48298801727741c885cd07e618b44ee83910c36173430e863f06be1ca400a836f031a18ec114822b044e0ee424f809f05320ea40d28a0d1faa1b4c00585c9150d0ea6114822725a64a6c98791ab000a00cc05f83a927661bb49d6461b93ba0e4400a85cd0c3a1ea22e6c0150c36173230ec62d045218fc11396cb2a6e1cb42b68a3b0df2027c14c4015802a08ac113849e804718d431f844b0c1619449ee874f0f221e84011439187222a044ee8015081e089c11582d70452187437d82988c3b03d411582272b1e005230dc61b136e17344a0821112a90cf6540833d15d9186e4a0892a8b9b26944a08a7a8b932bcc10a89c28b7b1024b6686bf2cb90dbe1b78a808b671764b328bfe87271054b07435f882e0d7a09fc393027e29ea2d7c05500a214ea023c29d008e0a5a2ced2c10ede4b1213bc277040915ee2f184c90b6515be35f93f28adb107cbb84275840608042da82748acb004c00781868387011c0e1456183be03541f7455f8f3a1e645d24551821a07b22a4c57d0a7115164f0969084bb15fc12e428b80020a2a291c5e50c65143e25e86d68a130e84aa8438b8f420e2a1b8c44906e1121620c8484861f0a1c18744ad836e12b2266c65d2a0112c6302965a833b0f8c0ce42f180f6186a15fc42d20710ade15f82b68583101c16042ef85e20bba254d0671f4d129e0ef88f2894b11248d344a18bfa5222112c4170449121e3058bde868f00041a34339877e40520cec3f103390c4e30382df0f21098621c899c845b181c209843f0f4609842b740dbaa960c4cb024005844e08ac506849f0722001450640b5883a121a002c0051501008e31a82290c7e089c1f9809f0f520ee414c860b0e9e1bcc3ca40058456089c20797690d76001424f80230df2036c21e80b481b708ac116800307ea1174aa983388047089c115849f2a56277406d8022846308c490a82e7259d0d7e1df835e893f106c32a449d8bda1dec316863f211e2cfc1e24499873e0c6cada44878d9e5da21abc3570789118e378830488bf06fc1e443919316086c576436f86de2c0a1afc22d044e0d7a1b7c79b15f90d7e1ae813920b50cf63ce8b02861717641854333940e0c3451541c7845208ac22381e6830317dc3c3413f8722) (ReplayFast.packedGroup 6 0x1b5c0918ae12be6297c3ac8a750e721e7403a45559df6505c08680b108de11d42388513113a228c453888d2cda15544d794931365155677d8125282e02c4b9a846f0c3a1b5c2aa873914b6524c52e455588de2b34a498abc8aa73bec092810d2e6a11bc23a847115aa26e4289861d0dae227457c8a61114e17f439c855284bb19843408ad480f301e42e985a30b525a1c9f586ed15e901e6237847508e201e4086812f024a09744e28af515be1ac436b85132c0a29a444e8b09114e1ce4b36425d80f20494097810d08de11d423987570aaa144c44e88a3114a229c44687c304ba02c4066862d135e1a144cf462d819a030c05886b1024657cc33986a50c7e2aba12ec131024a04bc086825d1372292436b82750d3a1c5453081b70f2e126483c8a7c84bb0494097847104ba052c4df82758d6209d22aacad5136a1ac436b960514be18d4570873900e901e623a847100f22b5456f89b5155217cc316979f03de005453a841b02961e7c5018555115e5b32316c0c9018618b4339407980f22bd455789b90d320324061863f0c5a29f234cc46f08ea5bd40f78a4908361c545048511295e2fca31fc46f08e602c406480c3019a048c504834d0d7e28b426f8e412e1101e6237863f0d5e271455c8a890df202c406480c302460d34aa68a3515922c2403c86988df311c423981f103de00542da83d70296081c069875115911abe2f9847508e219ccb7a81ef08361abc4548555029600544d389a30f3e1a72357c46f08ea227c48485110e2a290c51f89eb0f3e5b32339c7570be602c406480c3019a18f4091834d2a9a19cc5368abd13f6288c552879f00ea0a8c36e830d0e7203bcae78a5a8ce711bc33989f113ca27fc50a879f0d33524ca68900a8ce711bc23986bf09be223448796cd00721e7c547463d88de11cc4d3899f135e1e7c31e463faf3e032406189bf0c5b048c339447780de11dc3168aff0d3219842378475282e3bec12c810d0702144c31f889c8c5b18b403786990cc211dc0c6846f08e62b7c32e94171df6096405883810c7e221c26c463f8bfe075c23a847108e6229c44d863f0aa918b603786990c5a19862ea85d7155118b6037869908ee0634330889d0d5e11bc23a8efb021a144c10a862c8cc31a6423b85ff03ae11d42388473114e226c2aa86f90cc2085453646f9a82e1aba330c6611df61aba330c0b1021a0e0431f82590cc22b7a31fc46f08e218fa34cc4770bfe075c237847508e211cc57a8ad5155e505c77d82590bba0e040868513113a229c44d85550c7f432c0fd807b1fc511de2ff81d708de11d423987570d324facb7a89e10ba602c444d861f0c7e221c48387330296056423b86a5042a28243428aae8d4b11bc23989f10d0a29b223bc4770b26296c7e889ec8d331d8c3ab85ff03ae1bb4b4386a50c7e056437c869914991be6b808a5e8ddb2b5434c8a488d63039435846d7ae4213c4358c0e100551abe10a8a888d4b075c10a8a750d3228fa34ec5df0ca51a663ab846f08ea11cc2ef87150b491a5e46186168c9311bc23a84730baa192233cc1232a9901be037895a8ac713c422185eb0402081c0b985c1035a0e442bc44f181ca5c5203ac5f308ea11c4b36861f0f7a0f44b31406f931a13c4577807500de06ae10e8a8280f31e7c3ce8b0880df10440a9814b00de4eec2f58673136901be0a986790be611bc239806f136a26bc2f585d7283e02c403c861680df052c0a9856302aa57cc03781ab15b5158e208813d009626d40fa843d001501e63f184d880df052c00d807b00f201bc34b81470ac6297a34bc19508de11c48bc852b230d19e63cb86788c6b2b7c3cc8ae089e32bbc109898d0c6a1e5c2788679aaf226fa32ccb050f322bfa278c63515de2634109847108ea17cc2aa88ad0f7e22a44448797043a184c4d3865915121e645478f5909e119662378473282e1964536463580ea2bbc4c6821308e211d42f985550f7a231433c847108ea17cc2aa87bd12361a5c55489af282e3bec061808b0c3a0394b8a86348d2f505c05897351df6107c2f6847108ea17cc2aa88a91112150423784730bae137c35d877b092e51f486990cf0c7d1a1635f84de8cf317cc30b85d70bb22ae231acabd13c6296a2ccc0e10af3022cac5451b8dd255720f0c411087a078203ac07515dd096620f85ed04b2007402995db092a19942b640758a36140c2a0846f0cf201d42cc90ce80eb146c33c85030a8211c42cc90f300ea3e042ea846f08ea11c40ca81a10c6a097203ac0752eea15e233cc5d50bfa1d6423784750cf218fc44e86968ce710f400595f48ab317542378475282e5e7c4e2810d0f32144cab086168a37146c23784730ab226e44b189c90be608742ea89a7135e1a1426c84d70162505c4e286bf0ce51a16237847508e2221c44588a711421a622acc69d0ab2265457c821d2af22a3a2acc6a52a9a052c238847511de1ccc2ac88ad0f7e524436a868509e35814069847108e617cc10e84f114e11a96aa6814b08e211d447787330ab222b43df94910daa5814069847315de17cc278957913011a76577879708de11d423885f30baa185c46088c3114e227c34cc5550d2f063c2894685a9221b54477873308ea11c42398ac10bf6154c45687bf1fba13c233ac14b2a991876aa694171df60294b02451b842217fc28d861d1152)) (q (ReplayFast.packedGroup 6 0x13a410786d5292226fa114c6270c4a18a40d58797082608a40c1809103561e5c577800903aa2b6c526811d041e08643088649137e256c3ac8a37160908a6365978c83a717a4036877283572a0c577821b001101be00481d515de176c23e88a90f2e23bc399847508e201ba0bdd43b0966029603d87d880eb17ec23a847108e623bca4887330daa195c2ae406f8cea157200ac6e107150026577898d00ea0054004806f15be162c54f406f82f617dc3ac807500122b6c1fb806f150602944df81d70bda507c058846f08ea11cc2ea889b110e136455a406f87ee01bc330863e82f72c14004801500ea2bfc1fb85ed045201bc54186510c7d01e60d6941680eb005457f80092d9601d200ac009002a01d64ad8591153501be4ad858d15b50056004806f156a185430785d90eae11bc23a8473002a146403a889b110e136405881aa80eb01d430786150a3217640bd86bb002a075c03c83cf160a075c03c953d0c2a0b7402780c703a619e44da41d38bb218541e687690e262ffc526813103a50f3e5018a15133e15fc3288a0480eb183c30a85190bb200543ab857d08de11d4239852d01621364443888d11360f3c3b48713285a11bc03a8131201e14344f08a0280eb01d456d452d8c1e185428c85d9002a06aeb8596f5035601d4b858a0308361a7c0f78a75025e08544da80db8896036a28cc5d902f61aec00a875708de11d42398907121e226c44681d709b202c4b8596f503560b742968519136914b623787630b450b76b85953d05b906ae5708a510356285216ed6f52e16075c2ec82dd0a32267c4d181ab88365b740d5451988965c641fb42ddae16280c4da841b05ba55340f782a7025e048a24bc04f092d06ae23784750e2a2ffca57851880df002403781aa87ef2b9c2bf8ada83572b9c0d585850afe1e641fb852d042a156400a8a9300f3510c0f9970b00f2267a2accaa9135e154e0f9970b00f30f641eb80c9018601e2296ca7514da510c00a89f087ef28f456d41ab8b0e256a0bdc46f08ea11cc26b888d121e0f3c3b5406f80de1e642fb85d90eae11d4239817b147a07cca21970b1faa0f5c1fb80b10e265c643b489071136075c31e417b80de002456d86610afa0fcc0d587990bee17643ab847508e6226c0bd43f382620c84b7a81ad02de024c0e541ab83ae26fa0bdc90700eb2ffc526406f8012256c2c68adb042626fc30481e10355014e30484f90bd6076c101820704fe037c1f395c0802b1afc32d400980de26340bd8aef00ea2b9c1f980530012005449983d188365a0200ac053001225243cc975c80131e6400a80090bb211cc23a85f70eb2075c44d88c10c2d00262ec879907a207bc05880cd001218f21e8c411082e154c4d1869d136900560b597192e3e00541f083d70ce5014e3cc85f70efa1d64086852d0c96014c32e863b0d3a16a431a889d07a2075c48a87870cca04c409285591345199649680dd12721b744a6465d8bd604b4099865c8c970434325863b0bd633bc096813d0cbb250c10a892d0bff182435882030bfe09fa325c76308de18d43d490ec8c7729d44a88215025e04944da85598d625c7a296c10d0bb217dc3ac847508e600240fc81d7113618d4483865d007214b43408cef0ab114b6aed80530a5a3f542acd65f126514b624a953d1406199406682d887e72b9c0d5821300131764237847300125e7c05880cd01920fca004c5d908de11cc00480b1009603341f9c0c3034e26bc4cf86bf0c7600e2004d41f0bd617dc0048559136900262f585b5021a1e64239817d087a018c06e906701a603840a4800914be2afc514843107e5002634e85a9148a285c004889c80eb01bc573807515de26342968aff014a26fc109895a8a5b2bfc03a817b15de26343258a830f3a17dc3ac846f08ea11cc34285d70c2e2304461889b1112135c35d856d2bb6433c29685a08d0b08744a4464b9df6263203ac98d0c9601d4541806f15ce05ec3ac8aef0bee04344c68133144a1a0656d89bf03ae192203acaef131a01bc10a868115d65b2c556807515a11a0633089c52d9626d403a89ae8cc305acb8c971f07c20f5c33080150ce74eec06485b702161ac2330c12f024a1ac2329c14b096118d623a84730bbe58d42d4c46f08ea177c289417b95de01bc4c6817b0b522bfc31a8b048c7f08544df46358c6a18744df46358bda08a410a8a828c5b1e84b678a3b0d8a01b4315c6e506e902963048063087a505c77d80a5040917fe06180de8b5301bc573417b82f62b9a2aac5f50b4d05ee5828aef02f6085426f8a8282f72bbc4df87630eae11bcaa6817b02ea58140d680e10d6215e456d8ac50bea15540868053027619242d1ca4d0e561c5487145558bb25e7c0f78a83082e1e7c3298a4c8aa717ac2ec965f03e202c431e44df887e1e94a1a4477ad9a0c349f6425d89fe05d409595f080eb175c237847300ea56ec26c407588de11d444588a10c5501be4c6806f00ea28f4b65944303e65c2c1ec83d70192030c03c825d08ee2ae42eb8af488ef17642f18aae84bb02c4237847508e6097457a8aaf137228243ab81d70bfe1afc44d888709bd0976058847508e617cc12e81d715fe1d5c10a889b110e1a920b6c16302da06b212ec673138901e67ec86b10246080203ac06f08ee01e4a0b8efb2e6a030c092825d0aa615544da861d0d62) (q (ReplayFast.packedGroup 6 0x1d64437487b883202443bb48799cee5b346c448778bea17e466948758bae17545d8486f8546045a3ddc5d7189d1e0e20c87210ee9159e02280f6862b0fec18a44ff8ace085410e8b410ace087410a87bb10de05f427f80df0f060e841e287a900a621d45ec40538c1213e40298d6b01ca03c42bc48758e564cf43498b808f07159c10e87bb09fe05f410a886f01be0e845ec8783176a2d8413f8b6e8f0755340ba86090896419c0d6841b03de1e0c3db44ff8c3a13fc199486f8f3a1e7c5ed8b410c3a2f623ddc567099f087423bc21b164d09fe1ff847684bb021c9fc40538bd6182402980c904fd037e304825d099e032406186b101be080a267c60904ba04ec13a80df0d62133a39ec08705b5045e20381d50636045a394c1b12015159e2b3817d174617fe1098cda8acf2e8c2b387290f52084c66d86070432112cb02954d20ce03840ba80df18b217fc0d6857902760e843c683c50e56168499647298ace2e8c109821919b6316430e84fe8acf2e8c394873d0426086466d8ee70c1207743ae844b292223bcb02954d20ce1ad42b380e102ea15ac06f85d118b206b42f5968b02761e3439587ba8277105c09d81ee8e7b2e8c109821919b60ccc62c4729974608641098ebb0bee1df42eb8c5919b613fc19985cd0e06246448f8909111e185cb458ee52cbe5b346d047038bee1ca439e45ff8b223aba199c6090eb65b3c2f694172e6a090419985fe89ff18240ed87a929e617b420f94171df65cd42ff812b29c60ccc27f82410f2919be1098cd0899f081c1f1870304fd0abe26782ae803b0954028804d00390126121866f00920a623e8c7d12b920e1c2bb486ba86e5d12431d44700da19e2194d46914420b5a063c9db054a0a04132946b1b4e031c194811290731b8441c423197b21e645ed4029846200a2147c40f0d9e0a3c83948619ace1e646b2483b8f3220ea147c28f05ad21762f485d090a71aa402f483b8432325241cc43f044d207ea06868d2a850b5614694eb05a920761e0829c90370a9420794ed02421bbc14082d6868f0d1c16a481587d2042c04647478c0e1d1a408d53d1f59202621e8a2502fa0f1c23046298c52504235cc5c70d7115ce42c8572836702340d9423d847a0a623fcc69317b11fde2e087cc83bf077ca2e47f38bb2175c5db419f8b6e067cb3085708ccf0b6c33382d48fd700ac06380ae8d0b0a9c34247e9802a088c02f86e505351f8e75e87991d7d1f8630397048fbf10547a847dd84460a6a3edcc630b1632023ebc5f5099213aa3e3c5db0baa314a3e2d53d05b119560b586090caa544a3e1c1df21d11eee1d083c526591ee62fa967c8f6f0b6c16c805101191ec67b082e30fb11e56a12856c8d6b1ad405684d087431e541d08e748f5f1bdca4747ad8e561e349ce479587421e520bbc17f02ee00aa3cacb910f230e94719478d9c7a3b9438a8ed08f07112c36386cd0446089c3778f608597132416547818162524a3b7c41b03b60fd47f382a50dd51d4e3a98cee833f16dc0cf4753ad363f523a5c31f07351cf63c38ec70e6f1b746fa472f88561ca621a89648e3f4c748bb84b9264915862b0887c8e1b10143b447058dfa0b62381c5b9015d1be6a9d82e3282513fe01084ff24251abe00881470039025e1df8239012e5c32067c16f0d5d031e06380ce8ddb3af475a8bff1c691b6e1f1906701191b462ea85d719c11b2638a8ce08d871324b4484d68d5f059401546a59a121e64683469d88661a6606b846c8d271c545e34685818e02bc2dc8234870b0e1431a810f06051a0612095928cff047c40546798036003c0a341038042040ca9a4677ae1e0b4c2b6463d8c7a2f3a1c5c38b060119d641183f9084e0a8ca7f959e819f033c01541098e1a042428046738da21b2402f4665ad92166c97f465d88825b6a32dc5f50b651966089870084ef058409282768caf521c380464ba0163c7a26cc48109b1192620d96028c8b1e94b824643887a59ca31fc12f019e5e7a31ec3a51cb918ee21584251d3918d63af94788c3f08e49e3460f821600aa2d4c8e70b5116be646900b18e9002600487b88b53002445b45a3a786402a2c6c43b081e0a94ab895e88abb1b6c3c0867f09d115662fa8c748a5b17d45de451987761f9212dcf8f04b514363cc8f42896717d4791447d8f323d0223ac44b0eb6077420984790f4628dc055957d11dd11ce18f905288e31afcb66846fa4d25b12236c6dd2ca511ae21c83b52ce50fde2f686c287bb1e9c1e7d09308d10e2e083838a87970f2c1cb43cd8f4a55e21c5c07d030d0936126925f0b5d0b763d0875482f71a4c0bd41ab81a65c7a03ac60709f217a43ad877328521c7c1eb83dd044e5cec3c9406f883a123cb7186690ee900260048aef0432086c1078a83137e256c5128ae7158a01bc582954d2c0a052c06987a500e901be037800915de176c0ea86450c86299430c8a3080df01bc0d5800915de083ca8289be84530f8c4ce406f85ba2bbc56285f503561e5c00485db03aa01bc370846b08da181c39993bf15fe1d5c573861f0b0e446c4ad406f83560b7421f8ac504521e5c5778009044e083c30a806f15d627144778677292101be16e8aef158a17d43ab8ae700de26fa16ec65915dd08a657786150f2e002457785db03aa11d4238847304522b142fa8aff0eae1e644598b050f7e) (ReplayFast.packedGroup 6 0x107c2f681db088613c40d6808b034a040c3628794895b10f4b399579019a2d54b2f979f0b6a08142568704903731e46078555192916367c7810e82430d3431185c301d2111c0ee952b2bd20484a1e858d103601f4373827c920b230448a8df51dce402c76348ff93c6333247dd00b1d1923e63258e1a91cf1b7463c44b38be612ca333ccbb0dba33ca0fbc2ab07b617ac0fb88e701ce022a01ac001176a00d406e82130002339a03ac5e92e7a01d22afd6c51e5913feb628ec6870b17d42fb8eca80030004304862300690d4e24c86672d8900060008b41041e08540008035070a1e5c3f08353289a2e8a1a9c79706a6122c2af8ba686a70d4c3cc8b28870b000401a84ff070a1b0a27fc001006a13fca2686c3842a2e8a096c13d025a239a27fc21500022e8c01a88f90002237c27f85f903ae175c5ed8bd916c22f1c3ac80390d7e169c483890f111a1b0c5df48f9842a000401a8ba3041e031c59348dd91ba1e7c64c48f78dce447a47acdd30f3a3682478c8c3111223c2479c5a71a0d199e432884484e709cc1824001843a0002138c44103b6106c15280cd27fe199c31a8113021e09c2478d6c519a5000600085fe91db04f4096c12d11d7038c073802a91d33994b668d8291cf1104182972b04de022a46ecc5b0f32317246bcc012d9a312246ac21918b1234e684879d19b5231666e85a7195922fe15288c4800300d446484df04263424a268d070bee10eca1a87970bae13fc9388001117e185a063c2a5068e031c46248bf887650d43cb88c312123314b6683471969000600084ff24e210eca1a87972ce60cb41e380c709ef32d41d5c55519e5031e21d9673286a10441d580c70dde0092000d133198a11ac208843b2ce60004a1a879709ee21ac93888bf0cb6328a45fd2710f2e32c42aa8cec90d71044bc994e3035913de13784f68c8b5b346e94347819a0d1a27fc43b2ce650d42088b492f26538c0d696ed09ef039c18ec6f70609000606680008013002418e84f6870b181c3224001854a51ac1f7866700020e1201ac4ff006a21ac0be87a5117d22e65b78213197521ae27f803510d6137c472486b89fe00d426f88c88e331df434f88b90aaa2f8201ac035176a086443584ff006a1c64636486b90d600d45da486b806a218e1098ce68eeb175c44788652dbd19ce1098d088ae75b1465b4035806a13fc2b987190ce62dba38cc17d10d655e2339c213006a32ea2b9c57316dd0d562c585b2806b13fc01a950511a613fc01a87a7133a11a421c88e52d9e28ec77d941721261b14061826d2e46218c33c86eb01da00a430a8672851f1e9c209877f0d9e1c6416d82d7296e19ac1aa8775051d234e10984ff006a1e9c4ce846908722324b678a3b1df6505c84986c5018609b4b91886324e219e437580ed0ce716848f6403589fe00d446a867300c6034c4698231087a50d446b48d389fe19cc03180d311aa086421e943511a620ec64b46738ce62f6c3398b410ce608c447346738426342410986a5006a19ca46ac4ff11aa23740be886a91bb237447448e397220c6c5c048dd89fe235446e88e310d710f4304820502ea419c85881e10822037c35881ad10125e7ca0f809b00a216dc37f85a110d60a62471c213006a342410987970ce7341c1098cb52d9a19cc48348dd842623543cb803509fe05f42358d07195611ac0be8ca3201621c465a48d58f2e00d427f88d511ca018c06988d7977e11b45b28bdd1656231eb66873d8d7e02ec237449f911a5b121a9cb2b041e2d1201ac4ff081e1cf4a95952508d20f8c46b80cd2cbe127cbcf866700a20d4c463803491af54ac47282130d4a2374464473d89fe103c46b873d16aa0334b2f85b52f3e238c474cb4117b61e5c473c69d177d23965a088df841e2c9a39ec8e511ae13fc20788df087a1824833820500c611840ba86b1010e1cf41e382450e09237e5a0879711bd239646b879702fa2d0446fc20f16561a7458f48d789fe103c46b8b55019a597c2da979f11be238e21e80df040a202439e94f491bf1e5c46ec2132cbe49c467985d70bea236e30b88c1122a23668058d0891af13fc46ac7970432232403180d311a7325c2368c789193084c10c8bee917f181c4e98839087e240c102806308ce11a40ba95e7117e1ac2463c679028e0a340108d6e918b1044066849f2c7a5e7a1fbc4350eb2543a136d6cf0d960fdc00e8a3b0d8a01b42089435087211a4a0b94e3078e06b4353826d012a0a6245fc09b04861aa414c48b999ea137c5f448b79c4e5b346bc48b5a9ea07ba459c5f50bee33d2123c6cd048d1cf611d87048ce724548058cf2872f0e541cb83e9064a0c9c135826902261cf22b9c21918410926043867305b60b64154808d0492017a2b8c5730ae122beb5b920917551fae04687ea9153220c763446d886a11b217cc1bb05f115ee3ab857a8fa31f446ff48398f4a20e23f4c7a10fd119de0268676914b1054b59411b8b06046a1f5c43107d52286152890087db0eec3954347abd20a9421d83ef081e0d1a1eac43107a90afe22582be856f1d5c15b42ef8eb20bba0abc57f02ad0fae0aa83ec807b00f41f541c7882a071a448c0d301dd222e20e86cf0ef50c8e3d0801506451dd6acc872c8647106443d80910b6e1dd436580b504460c8a442c79f1e21220e3cf8f2a91032e5c10c8c4c90fb)))) (q (q (ReplayFast.packedGroup 6 0x334465f8509133a10e466446338c66338a081c75b2d0a245c08146419d760cd63d383348c67541475b4155843a02040aa8f128c23020478941558ac6184404080351e123aec2b180810bee155c21e93cb22662d2474289e302aa1ce448d87bd207a3542308c0810c22392c10980810a12339c7428081022a3c44310c11b1e01184601a8f0888cb103423245638102158a2ffc2ab0055158e10c8c6c8aaf218c040c21d010113ce069933688f31fbc45389528353132444d408188f21e5c01a81a90eba158c0ee860b292223bc36a8733010217fc30e82190c221854b02954d18aa314406986b502961ee444a87bd12a6155c62984f310b9074ea4886e50dc223bc367877f0122074c384872d0cd60b6407896048bff06a42b1808108f21e5c477873329221b5430581dd0eba00d410c86110c2a5814aa680d30d6a052c4548ed90f7222543de89530aae13cc2e88c590bd63b42246c74f29221b847f588ef089607743ae87090e1e1dfc1fa82b11ed21232040c3cd006a11e43cb88ef29221b94305844b0eba5414b02954d0fa61ad42b28081095251943db45638352232426f85fe894f089437284a7030602d431a96130d5e0ac21c4d46d08d20f6c1c4830286af055439c903c822b13c42b180e1022a15e404583d9019206b409f84fc8353190423c87970c661eb4b678a3b03520cd477d94170c4223e41ab86fb01ea0a7c69f41a9806a11e431987970f5a28ec10986151df6234ca3e9435087206143a681a919f51eb623c86331192086438cd50518b118ce3cb85cd0c6655e428646db992a1e6464b450d90761b6a23ec50d08f919fe20d80cd046a1eb2320c64108f21e5c33f86cf2d9e0864a958c588cff11e43cb952b0b9919161f194c08c83190423c87970d9e5b3c46446418c6611e223ec47d1e8918ce10986a4868300543d0867f0d9650a20f4c41b019a07a216bc2d706821dea23cc21d08f1161e374847a89ef1c4c31996c4891b3dd43ec447989ee175c01a848d0432191423c87190c3a31542f985870c2e2304a1586408e3313dc3228035091a11e438c881b0b0e17cc49b481b8c16112c83396050bae367476d80e10d7e5b34761890f0992155444684dd066202c42bc4719843231546018c5b0b0e1554628447989ee0f3438c8587006a13dc23c821910351ede2f78f8b0b3e586238cc03509ee182c10c871919120784b3a471989ee00d423c8219079a24a464546458c8a1c640af9417016200d41098cd70b0e17cc27b87a12d9e1aec2eb88f10c2d1c6601a8213091a191466b85870be62312322c03509ee19142c384df106e084c10c871917e11b1e055893a8cf300d476c46418be61e84a488c510daa1324274849b189911e6305844b20ce5534b0281dd0eba104c23c8bf501561902246c48d0cf213dc46a821320c6105406681ef01b6336a33cc48d0426235420d84f7006a0334b2f968503de19e449e954d116a040608087b70d9a1b1c37e86f1044924f665e8cd719aa046c66e448d8d3e13da0f4d54d2c0a159404081ee81231e843bf801511de52443468090800b1d742248fd3054a1054350969901c60014043848d03d124ee9df8f60916b033420d954d2cbe159445a4939827e553212dc68d04b51eb68318b5503de16d409586b10f590696074862309e20d342da85c102e60e440d24235819a106c831823503de13c42dd812b011a3d522e7c0cd076208e49fc85cf054e052404a82692d5513de10e84f6926b24d46ba49379b42169c7724935ad9a387248bc0e90f291b6e10c8c9689ef13dc36d8ee691f31d6ca0b97350206030c09f834c8db700d427b88f91db21b6c48b47ad84060bfc07b4703ad4239d236dd7250b0e1b6c381834d01d21e543d694171df604040d6893180fa08ac497c4630dee5b3a3d6c5870bae3b1c30b8da11182155448a89e31ced1c0e2c387030f5a1d6c08147038b0e175c0d887028f5b3b1c29a8df70aaa35b23cac443040e08042da87948db75a1420d80cd2cbe2d543d481ef0b3616d42dd87ad20c604ac13a86b10db603dc7aa82fe922f13dc2ff48f989ee235229ac5d70e5113de48b80350a6a19cc27b8644835334240d48ccd0e0b1ce493044f78ce651341098d070b0e031c27b46738822535ca3680e90c460d342da87952bea1c14a394645842633ea29ac21311f219cca8284ad126214d47a684ad0c8914d6a828535125e2d247958ea31e6e24ce39c8156925f14d4a828ea30a12399229ac4ad0a6a2d242c385f3125e05544f187391232246c48487bd2d9a40f46e1492f9b2615547464535887a59cc2569579078e24bc0f085eb10d616fc00780e5012a57cc03e86ff0532167c51c970f0a6924c6899846b09e221ac49846458b0e17cc2eb96650c8924c66b2892f8b0e24bc2aa8dc30cb6360a497ce5302363c5a339c92f0ce617cc2c385d7042606c447f492f8872267489985870be6084c4978d072cbe169c65a492f9a0e33dc08d8cc491f333eca8284ad1e86175c2fb88f91232247c484888f0c2e4becb668f40925b03a4885834c922f086401a8917289a32242c388c90242206a494cc750aaa302a48bc219122e325c2c38219125124ae4f18923182924a62f985d7124f30840d88923a01631e248bc21919111e56278856302e606b49dc80f7008a07c2382c07d0639040ea0b80c31df6) (q (ReplayFast.packedGroup 6 0x45c42e87a1041a0a446af42c184f60e6a148cbd5065a340420e93dd052216d44454291888605f40b483b90c560e5cb91959683371e847a4411797aa045c160829105ea0b343be8e610626357c68086df0c4603a43a694510b6a23dc229845703364c42189cbd51abe1df41df831308b2340436f874d28a24b7a189c3130dbe3402189c3bf0efa1d34a28933f1a02188c07485b511ee066e37e86f703360ab410442f597aa08341ee42919b9a0a4417a842b0eb207541fc88630dbe188c1a694510be2052c74f831b1176212c42687b312360a843c486d504110bd6148820d059b3d24a378d0080d3005440597050b6a01a2148c32d2a320b341e18bf9065a5b2c20f825919420bd493b92d505224c7415d86fd26310bd66a48d58859b323c2f6841f2776505c1c080e7063a099423196ce85832f5408b82c10c32218a160cc8f0bda107c9dd94170702039c137892f0609045e7108dcd17aa0bd408b82cd1e920f7474f8e6108320b046af83130642083468097192e3e0f8419c86b086270a8c18683fd03aa1d642138f3d08ae278c48c891d1e4a1ecc41786dd06d50b06151830d084e08341608d011e4a5c7c26486010dba13ca160c30d07fa17940ea8f3d0bfa233c3cb88bd1e6a3c9426486dd1281045e6e683f905ea109c5ea82cd061a0a8c18985e5017608347a487590cea0b0443483150f2e1d6405d81d505463a7c680831b022e4f6c79a86bb0bd250a41eb97191e7a3c94242c6dd09410c4e7a48313090a1e5c1fc832d191e546474f85ed083e4eec51d95bb021a1c4c33bc2c50931121618683f9065a323ca8c8e9f1a02233c3308f3c86273d243ac82a3061a0fe421381d706261e5c6478e9f282e5b3c18d80b10d764f6a189c1d706130cb4a8c8e9f062a0fdc43442c585460c34421883f104e21a4162831306290bd65ea82cd061219dc6e681d5084e0c34151871b041a1d646808e6105ea4f740be8485106617c479e8f251f663cd238dce63063e0ecc1068d0509e205a4b90844320a61b2e070809f026a072233bcdcd0bca109c18682a3017608347a487590cea20b417acd012e42034c17a8f248ceb0c341fe81d50fe219d40f6462b813e0ee419e430997aa0c245ea83dd991e54dc7304309991e0cb42f6841f2776505c33b83810612357a166ce21059a373203ac0150f4201d2166c2cd07ba323c10680bb0bca0c341fd8f95002a1e843ad8d0103ba182c3289605089623bca4880d31ed21ad47c586d50dca541c02f8335105a1c3c3f883f503da1064418407580ea1fa411382230e36537a1eec30d1f2a00543d085ed0c3a5b2ca9b841f2d9e4eec51d94170d761b2c086871301625c24410882510521fec415884110ca0f746618e311ca2035c89a95070f5a396a1eec4991d1e3a2c26c8344859b1e8422282cd1f9223c46804335802a1d6c2f48f8b0325096e0ee9605089623bca488f6904b50c8e3d0862b0645062600a87a107ba06243a28334859b076ca0b96cb2a6e107cb678a3b059a18d4365872c92530a944a2854491234f74b9085f111211fae152892884eb0334358827502ce1faa04bc3bf012d251620d8649019a07bc12e812511d5229609781f0824f05b40e44097812e049c4524943818a021c0678093039d25063ac84f529861d9a467c42b119d24fe18d839f1f5d24f604380f684930ee420e8239063e32bc1ae871d024e092249bd42106f924a61a68619088e03a40b08167125a021c12e409d84c60bec45083b9013923c61068c8e91a707bc086969c918b116446248b5916a4c22462c45725b522d62299338910b024c015409d81ce038c04e802a85af107416b4097854a025a431c20d1a012176b428c8e84bb027c07b4135824e04d40154097812e097203ac59509f201d241dc5952bc920c6730811d1e69206e5868159162d200e39c8b908f7b1ef42ad454f8a9e145a3b9d5dd0a521dca3f1c2a3061a5c5a3ecc6bf0fb25b323eed05f2d991f667a9890e857f529c433882b10920afa26cc5dd099213621b9c37309610e2621c87a50dd20e2440547ab8bf613243d547b784ae0c120a1c1d5274613d40a147ad8daa1f7218ec0e704ca0c723c1cb170e722c8a2bdc8030af519be33784aa8257105c6fd812b0e8306b40fa46c7915620c233fc0df0cfd1abe3d081d28d1f0a747cc83c48cdf097c253436daece19c41b644a78d1e54ec182449da0162c7a1a0d6cf0d9612742f68015083e076c3ae844507ba0d0425346419c9a1e7c71a4621910a3aea246c48d11dd155e040821d1d76084c2ab862102aa020401a843f0ac6339c30581e92a9a188c8338f750aca07fc0a486408cd71b1c1584611810218422abc62102aa00d42ab844b0c16158c45a954d0c46419c7ba8565030e036c083821d02aa020401a8ebb0c83112c0ee875d08225e7c1fa82b12c2624ea319c93b09a118860aa85630aae04ec2ab81550ac600d4040861d022a3c2478886211c9504eeaa684f12c0a05cc0d6813b0d61184610e866e87bb1e8400a887b044b189411243358e82047c05a8782844b1b94112426d8f4e09b20aac61102aa158c040879d0f32084c1ee83350aad0f763cb87e32af233a219ac33508a905560408f1302aa158c040821d042618cc32083dd19a118ce01a8081043a084c319866b066a38d408185091cd519ae109821d0102) (ReplayFast.packedGroup 6 0x5a14267422f848a54dc11783978f3a0d3a117c2452a6e08bc1a7c21b192d08be20c83972a6e17dc10d8c6d181e311c18682a318f217f436e8c89045e318a122c2450f2e1e742b34245848a0bce2ab8bda848b086c2ab803516c22c9c5e7830d11f22d245c8874d2d92166c39c92fc81df113c2e680ef043609142ee8c970bba057463c8c6d1912402c36e891d0f7e1eac631424584360874077867f164d057620a81792e32032c122815c81df113c10e821b01de1e743cf88dd0bba2f72077c21b093a177464b849d0bba086c0778c0e85df16bc4388c6881df0a8c186821b093a17dc2ee834f084e113c2fe87a9191231e480586dd123a248444880ef105e21b4623874d05e6529c39c914705dd17f62ee971f01a65c5c63c449d8436087424e8b6517ba2cac06f8b4917a62f2c5dc857f0aaa2f0a24ec21b043a17dc2f385d9093a2c4406f8b4916ba2d6c2bf872916b112762ec85f7043a00d424e8b490bfa402c48c891f1212223cb668bb310262ec22fec0350bee2ebc5de8bbb0afe169a24ec21b043a2c74b668907122a12722f3c5f71652037c5a496871e621ca45e045dda7d65bd406480c3021516263cf8e648acf159c2c1c5632c0e05522c0cdc30b1636aa2b3c18917b513f63cf8c94899b1ce44f192cb12a5128660989e31801012e0258566891b059caf943838eba07741c1866b07e90cce0ee875d08965244477960506665532242c0d101ed11d637b83408737179c3ab840101760e6cb6689071222216c3e096e088e70c6c216959f2c39118e3cb8feb0b9910ae0e48125025e1b5a20ec4332d1d049eb858133024d0ff6374880b0fc21c047c593bf0da50f763d287d287371afc05d91232d990646b8581f3019205b41ed833f03210dce04c81c10c1d0d5e26695010cc61c02161c4050eae2424161418ba31a468c25b91808027004c007818a866702ac9e442f780ee51d404441afa34206bc9c54011802222c216bc2d71e79045e08b92cb0ecd0a3e9f38eac84d3032c7b2401d87c60aa41134007851e0074003818d2d0a09a2148c5652a1905060078140851f3b7c00382f70521001e00e841d17aa001c3d3825b26fa1914233419b91121362003c01d17aa066c0038d5e84530b6416d824507c60a9c0918205040216fc07281351029001e367861f013e0efc0038580833700745ea819b0fd60ccc76f419b9dbe39840cd8f0c84071e9c2348229051d05e6b8f83210d61042e09185b70b6a081410183e101ca1ac40bc810a8667218c42e801c85ef5a1400e4261886e1d6415186dd01ae1ecc1b982f684b71e9c2c941178bfa0d5a00ec01d022e1e9c1e7859304d1045e08b8ede83131e840c483fc83071e8412d4117830600741ee8117031a09841cd8fb7052222f479a877d031a0ccc3a694511e7a166c8498583265d0e6e08b839b0305098608b818d003a0f740c182611e920ff620c949106461b94246425b883200547f5865104b50f760c1801d0f2e1e8408b82171e920e6c6478e9f01be2d2479e90df1e690e6e10b88f9191d0e5e18f972102d213c41d980e1026a0cd21b5c0690d2a0c120c1c1831dbd0cd60e4809f27f5060e1b5818284c300740c48f48820710041518484803b0074081826080eb07743d080750c1623bca4896050dca1ad419a436b831a045a1a1d78301a20354802434181c65caa19fc325025213f2184c2a310b50b3630c8e2084c300740c68edf022f045c7864103ab52357a00ecdcd003a040c1308269aa0a20d2130c7a72a0a137ca1a85ed2bea122c51d846908460434389839d1e923984200831b068620f471087590546216c0eb8d00803b007474f41039dbe040c6e68efb282e5cd4061826904c203a41a694f51262022a130cd5f04c20b347304261803a09a430e941701863bec1e28fb714765b3c19986c504c21d34a3e858f1e92514499742cd9dbe09a43cb801d0c3a0f147db8f491c420c34845830884d32f5419f8ede84c301b404586a7012a0b3200ec2610039090e1868d20803b357c00e804d1f72090c76f404d84c603a411584f1069a24040b982ab0056026c07b804d13f9090e48b8183867e2f5200ec01d1dbe040e1488bd4803b0074081841f17aa505c0618efb04860d046f98cd91d7210d476280d70dba13241b5808b04d2025414c86a7030642321b5ceb91d8a13246f986dd19b2035c3028435282e02c476785dd211a13b43cb88932d9e2224b0041838f2e5b3c36281828683040c19fc2111a01090e7a487a1002a0cfc7dc96052a9a23bc070811f027e1aa41219502867f1e841a0431387ee246217ac4752c090b5e2c48ef4859b0f1400e829e8523085c647426bab120e6a00ec41f0bda5b4c00e40078fca0aa438e8006849313c418f83b3088611cc124826b11c108be3b388970f55074e32a971e83370fe41968117083a1b3c1488f9503361d543bf85e90e2621740ea820d03a63a7c7a488311e6a0c6c3ac8499107a211442d87c105424f342f041d383a634020cdc32d052254647ca83f917aa045cb4286cf0f2e23c464781d503361d6411785e91c423a7c18d82cd1232402c79242cd907e0b343d9422f8bca0754196951907f2388474f88311e6a340418d8f2509921b7480586011282246479e883f2e320cfc11789ca859b0a8416b4291822e2f5442e82910eaa16d49ee88628523))) (q (ReplayFast.packedGroup 6 0x43f42998215058e2e8a299cb41058f055487e861080030cac077867d00020b1c34f853304b611f44f08cfb041e3234634869d18e914ce34f8155179d0b1e163952104b602bc899847d19f6083c6058c8b191a310c204826118e90b1e206959b058e0d721b2c3650426083c5914365967a08645f5435d88fa15ba163c7a7079e158c5e740af947a14ca000c67d06561c5c00083bd2a4202bc2c98797000207241078550815f0004a9083bd0642103419580ef04b61a9423083e107c6108c163836509f2165409c93df06ba073404c96e9019e250c2dc80af19e6034c2368d0886cb0004a90825b0d4a1d144598d091a0e33dc1b28cf28e8b00041de81c917dd0b1e3528001077a07245f78d09196a1d640ea8001077a175c20682a30176101c68396cd058e24422a8cc970d3a31e2163c7c10aa25b3420486bf058d1c5e33e8717006a083c63683bd03930c8409896f5018603240d680cf0126072238dc21311bd1c5e0778ce68da722cc6848cf719e6162c39446cb8132221218cc5f70e510b1e483890f10b6209c18c8fcb058d19f633e80ef0d96085467d46cb8cfa3b62283c55717650d960ea85d70992402c394891912120d9428393e08cfb19f410a86ca8ae350dc2b846cf9e02162c77646cb8cfa00d41078c59064204c4b7a81ad012605bc0e483bf1a7d19f607786750cfa1e7432a83231a1119f633a832b01de086c33e8bef006a105c09881ef19ce033420b813103de02c43ec8cb48cfb341c2a1971c8ceb03bc66d426183ae402c48c891d123e20bc40082608cd73ce42c58ef88cab336c3cf8d068c8b0264015464199b6083c62c46398aae2e7a2b7c557179d150ea9b8034865709a46ed428b813e5aaa0b6c31f082e04c4b7a816d066909a613480ef05160cac65d820f184204c451e979f13c2150c7028e15016235e42b78481068914cea0283e1077a103429990db013e165cbb945438f2e164a299c3bd081a04c4bcf833501860324067432b81de32ec10a8df4851709a40778e272a6e32ec1078c2084d303bc45c41ff82b249820bccdf50f3e389a077c0ef02f207fc6ed90a31be908a62ab8b6e83ff05e411481ff0a66376a114c17902aa2dba0ffc17901de37d20bcc22903fe05e40778e3d0f4a4df4696424989361ef2114c1ff045205e426f826883ff05e412482292a0a07fa124c24902f203bc2a1827505162344696428b9c7e38d461383851c6e175c14584c920161b741958e388a8705e41148e672a0a394c8058919121223a472544cf90e2402a1c1c019001e024c07284848657246448e97310e521efc2a1428bae3e133c71b426984d230d2124c17904910916195828a845305e40778e3c83ff399c3cc8e6482f303bc0bc844b03fe5014114417b82f658247b042298306240c11440abac0a182c2258f6901564ef47b04229aa9a58140708123047e34fa0ffc17901de14cc5d181ff0cfe23520ffc44b006a07fc5d1844b006a08a40ffc40d279644ccb0280e10896182c833954d0aca0e0c06d81ff225508a601a88d50c3a5814070844b0c16419c114417981de09148518ee70bee060c2ee81790c82184c3cb85cd1db23b1c45e8c591da239d436e8ebb03aa18e2320c1790bba19042ed87ba8c83190419cced90b0a3aba0bcc1792e320f841eb83391a7d19062fb87291d8d18e626489408bfb15fc64042518e0609422fac8c11186245448489e310f239aa24ec5851d55091607782450c0a12742fe85f4893b12740aa8b268bcf1ce4623449d8c0a05545ed81552a0a179c3f984ad093a2efa307c5551735091607782450bea17f4302c155174517f620c87972c2117d63cb87170b9916be26485f4848b16bc12245f5ae62150e2a184e88b5f08645ed80352016247c44785db2cf214b62fa8616893b402c48f888f123224242fa8617006a4bec01c8bb4869f278c5c3424584322efa077c24501de376a122c0ef069e0914b0280d3084e113c10d852d0f2e1e7ca4886d50b5e30d430e82751caa36142fa84c9093916be320861d185514b610d954d02c2112c30590670ca2392c7298c351cba187413a81ad1cca360cb8585550afe3962122c0ef048a14b22b3d7091c825b12296c34f01de086c72985f50a5a159c61a8e671c963974b65900b0bae18e472c45679ca6159c8058919186a392c484827511d1159e29685f5186e393c72f8e6904ea361c2d385851c8914b6330971f186e30ac267c0d308d909d61e88b550c9204942dc8274893b0c3433e434f81de08745c0426984322e02124c155170109163ce8e6681df03bc12485dd048909265b780811c09091610d8c20845f0e7413f422982760524305844b20ce55342b281ff2c0a105c5a4969507063efa0c1c443063e5c841d9816920a613c4365415d8bee17d463d40ef81de057411480918122060a114c15d0c3a133a0aec15d0f3e08a42ee821b192908a60ae879f043a2f620aec60b0896057420a822f2a9a419c0b0808704521bf43789490845f19fc267415d8c16112c0ae85dd2c0a553483380e1026a048c04c821b192a31e46078c6d04fe15541ce96d882bb155c01a821b176a2f645b08bbf164e15545a496c8821717cc29640ef81de08bc20c86cf04d205743cb879d0eaa159c11480c5021505761179685069e50c4b4282450492057410d8c47190232244998c78848b) (q (ReplayFast.packedGroup 6 0x60439b8e6d10de37b20d8ceb31cd6365c6f581a58626402a0cdc01302da075436f8eb71b3a3b0c05d93a309921fbc3fa87f11136223446194930a0a185a0b6c0ef0dbe38e20a1cee70336004c0b687590afe17cc0a186170e52230c7598d990fe24e8a0a1cdeb1ada050c6f6419b802605b43ac85f3069a18640a584cd1cd639b40a18d8882db03bc30c8e37126638aa0aed75500260f940cd8a25034a05b4b9080d3081a05742bf85b32a0a32520b6d755033606940ae8a25036232346348c1f02da31d20d8c15d0afe06c464b41a582ba0d3430c814b034a289464441a58afe185c46088a712a6179c64b419baeaa066c0d2972102fa034c1f3840d991a31a460f846d18e90f9e9ee85f107ce325a1f9c2a30dba11b4448830d189d0f9e2bf8926834b5d540cd83e700260f940ae8c9718420fcc0d28c3d02da30fa1f9cc07180a302c0d5c1ab08d90696baa81a507e610340b6d00b08da247c069888f2e3e05b2206c31718a10f9e00983e50afe17cc0d883e687e7100460c8c4f187a0c341cf94a687cf304c6258c5d18460bee1cf82fb0629066ebaa86df07d203a430c815d07ce31a463a80f7016205b40cd8c6087cf0574baa857f01ee02c430b88c11186245444483e713c630f461f84d918750f9e6388c7b09b231921f2c0ef186e1b7c30c8c31185a24cc61243ab8bee16ca0d8c1b112550d767a08bff120e2454325403f8afe00fa1a8c2a3061a239c4484349861a539a18bc39f06290bee270861685d717cc2ac41a590ce2454491416d8c2e1de42bf8c608027004c2ed85d50bae05b42ab8b1d16922ec20b6c0130ba64fac2eb85db18d902a610a972c802705b4054855716820cb40b682c7006a155c05481dd088e2064311834d01d216d400984171692069409596c90b360e2c13987ad00fa01fc88786f7258a19942c6887b26e6483434187052a39004e0b68557002609a65d1855708ed087610d821d062e2caa10ec21b043a1e0c595419d8b2216145cf416d865a05b407786230b8616d42df80e907d21774223971903ba004c0ce857d04d2086c3e0813927be14e41a4835107ea0aac1a180f684d30cb407784472e320ce20cec32d02da03bc40c84472e3212cc30c85dd0026185c46088c3122a24240ce826905d6086c3b382fb066b169c63642fb9916278c64c42eb8c2e230448a8ee50b4e0bea134c8c1122a09a410d84a1181509a66d185f51b390676196816d01de111cb8c83e901d20d3442a80f70c4616d420c87990eee1c8c38e8721059e043c104822b033a23dc345836d1a9505b60548269169205b42be83f32ea505b60b682692a6e02a46838ce701520eaa134c0a900265cb212dcbe90436334a110c4d11f8d004e1968013058e096c06e867300260cb4163825b01ba44cc1a680e90aca08847ba840d29ae0bac242425b865a004c163840d015244cca26959b006a0d742ab871683ff155c5a04013a146004a057c9e31881004e0579521081a0ef4359940507ca0f84b7883e700260cb413480a90da60d120b6ccb50153083c109821504b602a40ff8b5316322e945a4803502da2e6215ac5551d8107fe10a80a903fe2d2415a8465066a3aec2aa8ec688cb15f43e94335842a02a46d042b58152096c10a8ee48337066c46141ffae7202a687e80a882db5d6430740a9815208541098ba304b602a40ff82b5169208547728ed102da08546d08e7502b23aec76c8ec707e615f42aa42b58152085477341ffae7202a612d80a91692084c0fc832d015e0b1c15a80352d92166c0ff835c856b10ec1d7866d08c902a6109820f164e103412d820f03f20cb41de854304d20004a0286b307c20f941f3878900260ad46204013865a00042a0813906c20cd4009912b013e4f7c292851d0c1a21cc2e880f70152121215ac20f190a0ad46394789865a0004107871b992e05646234543877a19b4234425b842a084c12d85430e36096cb9c8543865a2fd43d183bd2cb20b1a0acc1590999096e12d82150426150c38dd5371745150eb9c825b842607e4196825b058e1c6c2f68b492266150c09581850e9a5b242cd80e7179e15ec93081fb24150bee3c48eb6847f0efc18f826305f6420411f802b01c6391a400c58518c51fa646088c3122a24243f496cd1992338c4f18cea8fd3333c68589e319f91f4e1f996b882db0ecc0b6436b8dd21e841b597888f8317f464447bd9b9215fc6e147bb8f524cc2336d3ef0f5109f6ac8866d04f9044608887008f5b01dc89c43e9869a059c0b0861901d2111c04c809f07d11e6620c87770e46165a3c4cebf13c639aa3bbc7770dfa1dea3b3c8d718791d1601a8bce83ff1d340c2857b03fe2e4238bc671168a417c5994705806a2ecc5e8855516b91b9e5d1879f17b119f621b842f172919c659b8b432d9a2cb2336c6950aed099604a82650105143e2ed85d716390db6bb3836d0ce2143c33644b38bee12ca1a7c34f174d17fe3ce8bda8b1b15043a6857b0bfd105622381dd054a375c20a858d08f517fe2cd96c9273d15ee4018bda87d317fc88042738dce09ca1c5c3e90715154603f817a858f000419580ef058d05260a481ee8a6715ec20e42c7858e15442dc87050a66083c59591330cf91c1616385510b7215045a4859b2d922d045ed9133030a1d345c881590e0919f658b82b5163d16e63618b408aa3) (ReplayFast.packedGroup 6 0x154c0098425058a1ce44f1891b123a086c42687bf05ea03bc18d839f06f605b45fe83f9119e0ba41738c070f7230120b6c3fb02da308217ac21b0e720d340a588bb18690b1610d82bf806e154c64b42b78dba1ca415ac5f30b5d06966448f1f1b9207540d242778b0a0c62119c21b188508be10d8c8883a713e40e9415783aa040a01bc03702ae55340b096050d6204bc225860b20ce06b4bcf8099033603bc1198fc90ca2187470a8f371e0209dc2be87bd067208bc0e8427784ee0ad41cf827f1b850ad674485551b1909de15a8d9a846709dc077803702ae55340b0844b0c16419c7e496050ca2187435881ad025e5e7c15b82331e823c7c32d87bd06720d2474c42b784ee03bc2f9857f0b6600dc0ab861d1e5600dc0ab861d1f9209dc225860b20ce55340b081ad2c0a1ac4097979f056e15fc2f980ef0baa052c06982be856f17cc07785d52a9a052cb0280d3056e050c70842bf82860afa119c5d51bc238046f88e1d1c1a35d41cf8233126a132435f865b0a165a9215fc5d50c2e16cc4668db51d7a3a1c4368316856f15fc2f985b31c0d09de40c815684a323bc0d5c6f71ec1057671387291e55055e01b86610966066c0ab815d0356094470a82771e02370c79b84cf1e2d09de21e841104ee5cd403c86b109190946b5c97631bde1ca476041ab9e72057601b819b01de19840ae81ab04a20d74128803702ae05740d585d50cc212cc2bf87291d8e1044a038d5684a3057401b86612ea23cb40cd83e701dd06ae0cd86611c36066c19d80ee82bb17540ab80370cc212cc77d9735282e049406186d70d62048c10095f308465ae41288ee682af00dc0cd80ef0cc212cc0ab8e1503565a1c15b815d0f7a1ca46dc415d9e5e0a8c186815d1e2e106474842b79e76371478d8f052ea215520d5c0370cc2066c0ab8e1501de12cc77d9417021a02c447c82b703561ef46dc85351b5d06ae0d58e90856f37140d58e9482af00dc0cd80ef0cc212cc18a82b70f7a055c1898dbe82af00dc33082b70f7a0c542ea819b01de12cc77d9417021a02c447c82fb057e372439c81571b7d0afe6e082f51b6d0ade18a8037033603bc33084b300260c3415183e50e560adc16282bf1e3e1b744488e98857f5d4420642b7889e1ea4151830d084e17542bf82bf081a11943948f2b0e2a09fc3ec85bd22820ada232ce851dfe106636e8890881b3cb41f3c65b1e990f9618a8037033603bc33084b31df6505c08680b111f206ac74c85d50afe3a943948e8c862b00dc0cd80ef0cc20c5470d833b8afe384432d8e26862b00dc0cd80ef0cc212cc77d9417021a02c447c8e1b0baa15fc7028e1105ea37920aec30d07f20e7c0ae8f3b04fe3c12189c5d50e52196c6ea42fb9b2a1ca46c542f58c2e230c41f888909ee1262162c30d073e539c18a8f450b463c8215fc57f0baa0bea0d5c2a3061a0fe41cf82c5062a126443487131046409c2b6419b8c460d3407485b50b82059c0b081ad0722229401540af802630d201bd755015e2064b02865101c200dc0cd821b01de3c040ea954d02c23f240d582f51e6e0afc3de8e151d220bae151842d07350afe78b85551b8506ae077840303aa55340a5960501a6182c3ae81dd0026366c6f78e6f1d8202ec151831b085a0e6c76987a1002a0ccca4888ef09a21b5439996eb0f72174444988950ee21fc4acf884d03da450c19d837c833700dc057881901de19447e48c67181230746208c730336314c17a8c830f8215520cdc401061a0e7c13f82bf0f42320a01bc0af2c0a034c40c80ef0ca25d540cd821b006e3c240d582f51e825bbc6dd87bd0cb506ae0778d9d1d864e8cb7787ef1db650ac3dc87a11eb100de40c80ef023a5534b02814b01a617cc2bf84f5006e06ac0a18ec705ea3caa0d5c0ef023a15fc27a80371d760bd4788419b815e206407786511f925d54175819b183e310c6348c0b0356315417a8c8b0f82169a0d5c401061a0e7ca7382bf0f42322a0cdc2eb2a9a052cb0280d318da31e40a1c57f0992185c460942b114e13b48088952815f050c057821b033606ac1898a251e5d0c4e75a8ecd2e3e1b7c0698def08da3b020d5ced5144a3cca0cdc0af0436050cbaa8f391e02066c0d581b18b0a3bc20d5c1d5035603bc0d88db91c1610d4151839b2a0a3c620d8c5f30e5235cc2d395051c2d06ae2f986190c2e230448a89e31b1a169ca828e9283373b0424e85f30e52185c6f788c10c322454bab40af82865d546338c85033602bc63e419bae3e1b7c0698c1d08da31ca057c0af18e505b6186815d873e233a057c5fd0bee1ca430b8c1d1182186448a80ae82875d540ae821b02862894259816d035606c40cd858b144a3bca0cdca2503360c4c30b88c30fe24e8c6dd87291ae90c4e70087291df906c651284b31b963c2c9d187f111865d4430b41ab8026289472e416d944a12cc2bf816d033606ac3ac811d09ea15fc0ea86171182230c44d87f1113e178428984d31c0a1ca477f41ab82da15fc51284b30d2e1fc478993a31ba5066e1f480e901ee02c430b94230bc105b627a857f144a12cc00980ef069a18640a58617118605b426697311c5e1324716416d8026399a0a1c1431dce1d642fb819b02da0606b90817d01a63adc6f8846d1d8505b6009816d03aa06c40c08d991b3a06ac6b641818e5e1d649d187ef122a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8a17ac0a905d60ba410785f90b4e3252174c06901520bac2eb802b00260bd426f97010fd214b467942799a1223fc67d40a985d601a40158013082651343d3959b133a1acc234937d2b86108c3a680a91df60964b678a3b038a07040db87132e464d64949939f233e498c13c8041124a1672054c01301520c5410782e8862b2fbc67b8d09197621f466640a9998a083c05442eb85d600ac0348ce72e023c24780806909be3c4c0ac8e848617004c11942fb841e325217accc519ee33ec5f78d07007f047401f42eb805631b41078ce685d3320438d8c888467083c61a40a9986e30bc6188159184901a603480a91b4108be76884811d5d02a603480a9005608cc174822f068a0bac177969285d75b34487888d1222223c35f82eb0b4e1dd42fc80b12e163352117c2e9046601a4015822f0672169a119c06904663b92177c1332b1603243a9423385d201a4054802b2d963beca0b810d016208cc1a242e980d23aea15fc5d709ea1454451888d09fd08ce1198ed0845f17cc2fc8cd6832716142d34069842a01a40c941cd82e24f8a034c215015201a401582ef039a33dc01582bf045e5b34488888f121e223435f82e885df00ac0548069057e08bcb668911111e243c44686bf02ca05bc0d6970b19ee0ba61758344845f0ba411741cd8266165427c81f32b1607340e583d90186024c1b942eb8bae12043bc85ad09ad0ba610a80a91df6505c058810d2d960afc0158cf719be08ce2eb84810b1608cc46186170b5a16ac32f42339112227c1ad4069842a00ac15f8233015201a4099958b01620ade15b8d06857f00ac10a8ce6846702a4b658069842a00ac1198ce72ea633ec034802b0be623ca034c02b0da202a400994170162107c2f987a12d9e28ec35d972300d20afa162c42508b50afe30b8775118620a444497090ae508ce054802b042a08cc09996cb2b1602c46838ce7056f5b3435f890f111a5b146794233842a00ac67f80130da208ccba986171186242468396cd06161b2465f4233805602a4a0b80c31df6049420f85ed0eb6076c30682330ef623f426897070ba108ce77d9417024a107c2f6875b03b609042e885010e161dda117c02b1a0d07b62ca93fc82c7058c19f41ab813e5cfa01cc6bf08de00e20c9c02b1969060635083db06d502a6054802b0c8102a601580a882db05b465e820f184d05b610a821b17c502ae35a8192806f0c6c1cf94ca805700dc2a9802b1f9201d40b680370aa6074c01580ab10323f2403a8c8901de386c2168180834b408c0f28fcc830307547848dc9045e3d02055c02b1f9200dc2a98075015605b67428c471b263a344638ea2815700dc2a9802b1f9201d463788192a9a17cc077814b063602ac3d2846911de4df41ce87331a4610b41be8851111e185c2c28d4a815700ac7e4803700ea206400985532a9a02ac225875d03ba108419983f5071a06aa015c03703a6154c0b681a5005607b411980ef03023a0474e8d8f1886386c0ea8435045d08ce30c8e9883db00ac0d2816d006e074c2a982330c32086c177402b834a05b401b85f303da0adc15f82e905d60bd4b9084f102d20b14070833f01aa00ac04c81cb0afa169c6d042f59b265b3435f80bb120e243c48a888d11f65b146ef42eb806e069415f8e850c560b1469d42e99d4a0b1477342bf84360ade0b681ed034a00dc2a982bf05d20bec2a98c59058a24aa0f6c1a502da18640f68e851b265b3435f80bb121e2234b628e8c83db18640d280370aa6311a0d2c16d006e074c2a981ed056e03bc17782eb034a386a175c1d51b963c2c1758e1e85df302c1778c1e856f07b40b6803703a603a41f480f70162372478484711e3d07b60b685d90ec61d5c01b85530be607b4077831b080a0c5421889e31232247448487bf05ea07543d98317116e5b3415b8dbe862f38141518db2862b05b40f680ef1c520afc7898dd3085a0c4e15181d5073508be151839a83db17cc0b685d9006e154c31180e907d216fc2da822f13c6246448f87f11212223c189840b27c21c4c07b80b103da185c08685488627278c17dc91912120bd663696cd181d08be1f480e902da03dc0588f131ba61afcb66890f111a157a0b6c03703a605b411782f506260bec0c0c2c503023b72189c61905f73a6ca828e70845f05b401b85f3045e0bd417d85db062a0c4cb9084f102d20b14070833f01aa00ac04c81cb0afa185c46089151d8e402c6fa43158c320c4e73a95051d450bee17a822f02da00dc2a9831305f65c841628c5101a6300c1f98c168627186417dcc492a0a30e217ac22f02da086c174c0370aa60ba46078c2106a2311a174c619188d08be0b68037045e3a94162d72109e205a41db80e1067e191419e422f858a3b9a0b6c03703a6154c0b6822f04363b6401b81d32a0a3d02117cc8b045e541462a41d38b2a074a0b6c16d05d20bd40ea82fb0626176c4f1891d0f7e24642f983151b6636fc15b8d78862b03bc0ea83f72a0a389a189c0ef1d8e37d40818da085f70bd42ed82e913c6247c447891d0f7e24640b685f3006e154c00984470c460d3407483e90b7e16d40a582fb2a0a03dc30b857d1e220d0c79583410daa0ad217dc1d513c6246439c84310eb217cc71e831b08061ecc1bf82a104ae0c0217ac0370aa6325401b855302da1c62174c16d1dce54147a6416d806e) (ReplayFast.packedGroup 6 0x9840858bb500822efa13bc03504c2042c13ac729177d094e00f8261164d010636e87290082402a0ddc27d01de2cc20cec01f05d200d413081bb04362e9c440972516ce06743948b9a8377007c174803504c22cac5918b13163617dc2c28729163d010648c891d0f7e0ad2015c1230111007e00f802b0d3e007c015804104360c641ae8d3e803f00ac00f81bb0fd60d120ddc01f068a00ac129801f0376034c77c8dfd1dde11b4776425384a6007c1a24253803e094c10d804084a701042ed83851bd23ac475487290672074cb49401f8056010410d820f04ea007c3f58cdb2de2331200fc02b04ea1fac1af82a504a601041078ce70632103cbc595e90876007c1948cf3073a341c6848ccd06e60c6c1a88cfb04f2161448f888f066909d613a82770082083c1aa832b059633ca1aac58500023312165c35f0bb6236a13bc27506be094c020820f0056176c0ea840319ce0c64207978b19e6132465d8d071a1233343ab86670e5210d4805831b123224743d9888912121efc150876b09d21aec25a878105b509d612980410436176c0158069065a09d451281d32e3e0e1406982ca84eb00ac020821b0bb609d4207978b280e06ec06983551dfe381478982771e110d5625985db06aa355a0ddc40f087a1184af9816702c206ec49e435586aa3d0c24d85850fce1f5a1aac46d1bca386c4f1849b123a1efc3eb42758966176c13a425380560104107821b04a61faca268cda84a700ac101804104a60c66107977e84a7010410d85db2a0a0e1418c969304a50c66020821b2a0a0e142ed81d304eb0ce4129c9050c2d02be07b82d9013e026412940418056010413a80af06890b2e16583190b160d541958e370e5238fa18cced51bde3b042368eb485973ba47648df708da3af2057c36b0bf20c6401580410166033407b80d3083607bc0868b550ba6510cb4289e1015e0dec34f878d2d26185c46088c32856227c48486ed1c7a1c3476482cb1da50dee1b585f9005601045aa85d3288624a44f0837b0656394c72c858b0e52399a1bdc36b0bf200ac020944312520dec1aa8f171e02385434e8f3886f70dac2fc802b008202cc06680f701a6106c0f7810d16aa174ca219685125202bc795837b0b161de446088c32856227c1658e070e523c52165c58b09020b2c3eb87b90a26145c327867b0d5a1c1c3608afb0b510dee79d8f0308da385a1b5c02b008209d41a283190056010405980cd01ee034ca2196851252278413a8d0706d61a7c43b837319790dae1af836b06e70d5467b431980560104a21968513c209d410a831919bd0dae65f8cc1198e11b419543199a0e4f0467b83551989010618c802b0d3e2fec020835d813e161cb02954d0c16112c7e480e501c205840918f7d010e08ec1d68298863331b418c8bfb06ba00ac00f804086bb0d7418ccc6d192e0dac01587eb18f2175c18c8c2086d71f6c0e9978086a316541a841c78766071a1aecc21192e31e434e8bee86b7191c229848886a30a941a89051287a0c0437b86f52a7615821a8c4f901c6039c37c80d521360f52165c77909020b2a0c9c5f303250d2601a8638868f5a1447c433f8bd21dca19ec4fd18b107a613a81e88677150438141c18032070219ac5d70a590b161fc82c484cb039c1324317806a141a145c3bf051506260c68582812302440c44315acea3f0a185c19b122d0bee1a388be85eb22bc2c742eb90ea2f52174c2590a1d060e30c8182844b18bc11242c78fe62f5215bc32b1bb102be15980ae84fb0cb41634001865a00020aac18d02a909860c6855684b306342b1419f8b6a067a0e8c6010ab90706010839080d31fac0774041ae6e2fba015c0af005601041078cb4808302bc0348041147a303a057c1c1041e02bc200806904fa4df43d2809f078207040208a3d192e09642be880103a2073c644813702e2033c62382b71842098463c42b7a6fa10ec23a425980d2010451e8259056e070212cc06904fa4df43d38258856f17e419a40af80d2010451e80ae84fb01a40208a3d17f509660208a3d19290706034802b0382010451e8bef19ce02ec15b41c180d200ac3d381b1a6fa32a2020c0411b8601042c080410362096400985f90382360a12cc1b1008201a441b944d1b6635e46e9869d1b7d07062d98dd0836300ac0208cb482bb05748dd82bd23690576947853125f101060e0806902ba5c0426f8411008215f401580131cb206c4367866b0752175c67b8259086e075c3ac84011e6e3a44b6686bf0636241c46587fb10b61b5415082a31c2a10ecb8193e50606034c073865304f9096603481c12b52356a0aec0410fb60704015815c83830104015858b068905761078cf6808301a401580410f4a137c9be80a997f6083c65440418082096405485f90b4e3bb41aa8f00808302a42fc804100d20704b4384111e9a3594b81815c84b301040098e650026392c2aa8e52838302a410780410152070417d84010bf2567439896650ed1070618580a9808200ac0098cc50056341c68483ab19ed010605480690056004c209944d0f4e566c4ce86b308d24df4ae1842305d23bec12c96cf147607140e081b70e26542c9318dff0b3a4d64949919f273e010449242e984660ba41078bfa85d30c54673423384663312054c06905d602a417485f905ea137cb8085a71e82056679b8f4d02b2)) (q (ReplayFast.packedGroup 6 0x4063ce8797147617b43aa96cf0d761c4c22a8ea51df60434a0b80b1073e12640808843093e3702099c03f1df61e5cb6594170702024ca9b8a3b083e125cb6785412e46165c2558eaf0df60db2085c54f09b503963cb803f2c0e0394b6586110b7104061fc94171df602c4086867681cb00fc3cb96cf0d7628ec38994171df602c408680e5042a3aec2a096b9057e3b42072c03f1df6043401c87972d9e505c05896070bda1d5435d8a3b0e26339c0728cb51976159c67940e58a825d4c15f8cd481035244b0286d509e500fe3cb803f0b9a0554234823107822182036ceaf0f3e3bda01fc4df0c4200fc04086e6807f137c310803f0f3e3bdc44185850f3e132424d80792a9a154cb02814b1e6e034c3a8403f89be01b432a8621007205e445480d71dca150419c85d71d5e126c3eb88931112227c01f8ed128865c2c6d080b10d7e5b12036c7972a9a23bca4885532c0a052c39986d51152034c03640d18b6a07d2036c5f300da22b43df87b909de126c753406dad0617cc2ad895309363aaa01fc4f509021934b4f4039807e00e40c080f1282d00e63cb806d0072122c03cc2150ca901b63cb8039091601b432a82130dcd01b63cb848b115200fc3cb97050b6a4fac40586e906ae16fc22480390a8201b4099970b032214f40648f8b092501b61ab848b0a825ae43c685410cde165c9b7849b068900fe01f87972d9e28ec03681550072150430685ff0d8a0102036c03f0f2e5b3c3628a3b02aa00e424585410c1a2e8c020d6cb2a6e006201fc7970916173200cc6630bda076c396949d09a20064010807880731e5c245819b1032055400fc5ff0c09004e00f8013041e00fc130803909be2c9a01fc041003e00fa020c01f04c2004c020803901a201b40638bb503f22f641658b6080db03440098261003e09f45da80e502022e14036832a8203007c130857b002619f4020827d03ae00d4080965f17b62f645b78b6111c61d644fc840529d104062bd874d0e565b242cd81590d264e6a072c0d100721044aaa8261003e2d2a068c013041e094a036c69d16f1010601c801f289a20dc009803504c201045b6831717a61a745de4041802607e400f80350072267421c8185289a09f441b820f0f4e09842bd874d0b1a49b4136881a807f00d42b74039803e0984361801380da004c01f801f03fe007c1e68039045200d4b64826105d600d4130810b04ea0bca01fc01f04c2010401a806d167a004c0e08b0d167606ec01f8b43106e26743d384390b1901060098039003e09840dd80d10081004e00f8261168201b400f803501ca206431180e9069a16d42f8814b02021e545aa8565002653d477d8193006a09845bd8b7d170a13345b941018c4617c440c801f04c20bac01a819d03a2185c46088c3122a1fc413b8013034a050c10e804d0201050e5ce8b1927462d4a080c21b161d0396036801f04c206ec13482730c3a007c13e803504c203940808b5d16da2e7c5e883170c7a09fa080c01f006a0394130810b0c3a0bacb648bb52a9a052cb0280d3003e0a445e0814317910396b0280e52a9a0f44066841b020207a2139c01f04fa09840dd827304f10a462d985a716b509e601a82612d92166c3d4872b0ff24e72139d685003e00d41308347056907460e883310afe086c59041d1973e086c591419d963a086c5cc406d833a01b40e0c039003e07fa01cc01f289a206409080350ce6098400f81c1176a007c13081d105e62c9c01c8bbe83a309845ec41c184c22d82036c19d003e09840368819168101b600f82611682067400f803504c20774311844701d20d342da85c10be2052c134965f169204540e0838b00da064c5c18b77170a2df45a787dd16e5064e00f8261058e00d413c819317662ee45cc80371715064e00f8261006a09ccb668907122a064c1a783488327007c130803504e65b34489886d121e223448388492856245435f85a703262ef45e98b8d175218ec26496c52d3e0e7c18d82c503a202dc25a837927d21f5a0c9d6cd120e24540c98b8913c62eb213ccb9317ba2e9401b8bd084e72d945ae8b53006e2d42036c41f1df6443c045827300da1dda13bc34d0296188c2f880e9088e098400f82a5082a11ec18086d504ae01f413b8173034a00d4130829104362e9c1a48b870e7209e2148cb2b162e1e0c13cc31b29c909de04380f70de2070c16c41a5962a086c5ba419d84c2007c0dd819d04ee137c41b869f01a22c3459b8b2d0ce22d0c39e8b3881a31e94234839d0d3e20dc26f801f04fa00d413083dd2c0a5534a4888ef12060a442b280d301c2052c36a873301a20ba40d2875704f22d5c58e8b8b05cb0754239427984f2075419a82a301760e6c8dc82e5237d0cd65ac8b510f720c6c216893684f32c7c13c8b10834b2d8c5c98b2903aa069423942e984c22da45b88b6b169a09e63dc944f2d9909de0ce8269003e098401a965f04ee09e459b8b2d167a2d0c165c193068909e62f5875d2a9a0454b02860b08963dd407284a90af24ebc319427784c2007c30e8b4084d3007c1308268833b067400f82611682007c01a82612a0a0b1c17982292cf209da01cc0bb0071067613c819d003e09845a0801f006a098408a82b584fa0e843a683c50b3e59e496c932f0af62db45cf830d16b909e6b2f8041803e094c174803504c20bcc1148bcf006a) (q (ReplayFast.packedGroup 6 0x75c29940198bd6588a00ac3c708d100063cb801500024df400f801902aa1d1200cc797002a000400c937d0069006600a84df003e32243cb800126fa086401c40018032005400f87971a5a5b9c0004019803239fc00a4039803e2f3a00cc019006a005401c944d0032289419687970c2a348c654820f17f63bec02081c50fa10106a268837223628f451d96cf282e3beca859723070206dc0e28577016a01ecacc91ec8073218400a8019144a137c054402f8d6a174200cc01f003205545e78019002a007c23e9505005e1e5c020820f0071010651d80d92d9d00e600f8c888033005426f832d003e00641e383dd06c900be00f8cfa80330cb400f801509be322430a820f19f6005441b869f0f2e446c26f843f0c1623bc51b80ab2a9a0e0c7fc8f8b0e12092c2f79473049e14ecac08068802b00643ce8015003e3d0c01a821b042a325c3308d088033005400f86790b9a006471e953718b2000476c86df0631006600f8679002a115476c85cd1dce006462c864103aa5c64b8f81d30dbe05f476383d707c6034c7688df51cea1b743dc88930fe20fdc2f088f5016250ca00cc615003e19e400a84550b9a1e5c51d96cf2d96505c77d87130d763b4411780b1021a042a00ac019003e1e5c01780150436085401c8607006a0104328972c807333ecb038c88805f00643cf801f1e8200d432880788033007c3cb802f00da005401c87e10646181c0828a3b2d9e18b400c406d8f2e039476c87e1000100be00f86790f2e00e43288607005e0054320804194760104b67402f8072194432a88a9041e0cf417786510caa083c19e8797291e39d418d87e102f2035c21981d70c42063419686150f1a1cac768806d090201bc6d080b3019a106c32480f700ea1244a15918325d247343dc802f017e1b5495783752ec101be196872b0c421e5c3f0817908020a8c03788930f721b54aff83d70c4218543cb806d090201d442d90e52dc6195a03ac481110e227426c96e50a2d01be3098615113e567c2d88511090201b201cc01f1db100ae1ec9784803f007c015944d0056007c3cb967f005600e4037850d0f2e3fac464406f8072007c015879700de446c1c4823080df1e5ca3683db08d210ec03786db0462083c9be892d0d4901be1fe880b0dd21a1c18182891f3d00ae00f802b00de1a7c101406f80721e5c00f802b2a561a7c03a86da8057007c01c879700de0964015406f8b2609f2015c01f00721e5c015950500de446c472406f8056007ca828837007208cc01c806f03ae083c6108c0f192e31e40818c4680df32d45f78d0919e632ec0ab8ccc8057007c3cb802b223608c41ee8080805700ac037808180722392037c231003e00e43cb88ef2a9a03bc399846902960e745ec8757164e2d845b782e5172100ae015806e80eb083c352406f8f2e007c9be8860805700e43cb801f26fa2fec107801f00561e5c0d8402b8f2e007c9be843f08d200e42a0860b11de524451b80ab2c0a55347fc868d28b6092c2f780e1005606dc126853b009e1854034c15d1a31007e01c807504b2007c03a8039072e185403a8797012201bc22a88bd065a00e47688c590632060c03481431d8e23d405d81331d5d01be03a8039072e00e4040803900ea316418c8eaf0a820ce43cb809100de17a43aa88f5031a115405d8ec7093634fc04f862b07061d34a2a814326e24bcc8c891d7067e03c49a59203098a4de424183590dea1f240f5938082870cec7734101a8aa215403d820080df00e403a8c5903aa3b4427a85412d7211543e380910be6165c757806f11ea040471e406f9da23abc24087970efe01bc38990d30a2222740d48ec6820b03bc0b64101823a12042a593a28123173403ac03900ea02440fc815e81cb162471e409180ea00e43cb809101ca086c5f78189164d024603a8039010309645d1407580ea085403a820f0072316203ac0e500721e5c30a809108b2086c228972d1fd63f243578075010102463cb810101223fac66d41018c26185407280390be615043cb86af05ba1dfc12d8ce717ca17a438984c90b2e0d1403781d519aa120427a90d30b4902460488fc919b50246072809100ea336a048c0e500721e5c62c810519a6024408041058072041433a413389ea126c26c94d32cd9041630a87971b423b4475d972d274623bca4896052a9a1fbc39986d501a6052c86240818be623bca4880ef2c0a553439986d501a6052c0408c73180e306c4a986c72a0d0206aa6814b2c0a034ca4886d511de1ccc08288bb180230f460a82a309920202082c84f10a21efc45590bc82033acc6698d991d8238dc477954d27461ccc0a5847881cb00e419e821b00720cf407286210be615043cb860b089623bca488205040e1ccc36a88a90296034c3dc889500da0ce412440e5841e1952055c75d03ba182c22588ef29223f2410393bf1f161b94055403fabc6515403d80f680731e5c01f96cf147617b43ad81db0a8200e426f9505079e507cafa80d904da5634082868081b31b14099403981ca05540a185ff0072050c08080e502aa2e9c5b38b991736175c06c4143820207e4072803f0f2e5b3c3628a3b0a8204ce3068040820303940aa81010bfe0394302810181ca00fc01c81330f3a34243ce8efb024a0434a0b80b12e6a1e5cb6786bb14761c4c07786d70202379c70483531c25) (ReplayFast.packedGroup 6 0xde422382c085cb178c1b596a7119e1afc0874077aa9a01dcb0242a5835a03da14bc50906690a3e17985fb054a0a3c9e841e7894e12ba023c20b04a500e601a82fb008e0cfc17d81e10f2e00d417282972f160dea01ac035007210ec1c394f103cd0b9648389150f2e0e2401a80390e6610ec17283db03ce004c4fc80a883cf0d34a2481e685cb241c48a82fb071200e4399843b08c21acc1c383a9042627e417242fb871200d40f080390e6610eca1a82fb0026078c02d879713f20e5648c8909067e0a5eb6680b4808f446c1bd4035a9f600d41da8263007244cc21d84612bd2560c1ed89012db6038c34686f3052e011c12a81772b090e1e07495f3072a0e1c1ed822b0dee51b21d4c1e306f50e5622080e92be60e1c0f340398072034e1da80be8073535c20980d3007105e63d2817881a711a406987a50025034e23483a929ae0f6c104844107b20e540a593e50f2e57a406980a9016a12c43fe89092d9a0cfa1d4c6f708d10e96220969684d7110413543a3a3a24dac26a934087371a9c429439787461e42001c5cd00050e462d082f526590e362d082f504ef17343d4836f2d7d046608c8276864f1d643ab8178864b085c0ac42c184ae079a08fc445023e1d2c1e54117866a062408b832a83ff086c10b81fe85631d3403a93b48523035c3ff841c843f231445a420581e658120f0c1430071077e148810f06a60c9c284824e83174e249cf84bb274d05d60c58175097e12e49ae4175a6ee13149a3413f827e458c8b3413f8d7a130c25e92e0825f56b409792ed098e4bba097c4bd097e4bda091c6230b6a2d5200ac5270029041eb7187c481a303c48f4405b8152011600b81588087016c0309204802f005c21e8609040a05d40f0906700c605f4512841101ba037c35881ad286a010c0f781f500a216dc37f88090b4215c414c4043808a010cbcf407d862a094a00bc411002e03440fa85b527ba55e41e6807c802f005c08395f2802f005c06180c90246041cb02807d2af1041e0788017887a10440f781f50b6a42c410280e1002e04bc2b240d189e20c2c2089555087a03240d680cd018604fc49c8107064a0ac431b862f0e920b0203ec253095a10f420886fd0b3e0b5c0ef807500fa57cc10280f101a1077e32184112aaa0ebc3ca8ca101e201a203ec07d2bea5e7c2da80f1216101f63a686430dee07e40f1844f05fe51cc03e8253043e167c16b8805233a4b0c97e939727ae128a083c43d0822076c0ef90b1040a041c00b83f50b7657d20efc43d082216d42e181df2be90ade0cd82cb01ae0ada1c2c23504a50cbe8058192846b01b41d28091031a0d7c10b821108ae05640548235061604ec3ca80b5032601e4197801282b71f2c3f6815a868f064415a820d068d0e0e036815907030834054434586da0d1213dc093013e09ea1bfc4ab0a5e5f821bec29b09550cbe06986010fc50006000832e86f7000441a42d780020b5a147c001051d090e000824286df00041b7437380021c421b5c0012a210d96000951886bf00047db4359800210a21aac0011d2d0d4e0008b5e86a300046bb434f800232e21a4c0011c450d1e0008c90867f0004786433d8002378a19dc00118890ce60008e30866f00047414335800239ca199c0011d410cc60008bc4865b0004747432b80023b3a193c0011b8d0c8e0008cf886330004643431780023c1a179c0011dad0bae0008f3c85d3000479f421f8002087a172c00117d90b760008ce4859b000466542cb8002330a163c00119b10afe0008ba08577000453c42b580023b82157c0011d710a960008eac852300046c0427d8002392213cc00116fd09de0008e5684eb000472d4273800238ea136c0011cc509a60008bcc84c300045c7425b80022f5a12cc0011649094e0008bd4849f00046c8424d800232ca124c0011b7908ce0008db0846300046cf422f800234aa114c0011a4108760008d168437000469e42198002358210ac00118ad084e0008c92841f00046354203800230ca100c0011ab107fe0008bf883d700046a941e980023c9a0e8c00118ed07060008e8a837700046aa41b78002380a0d8c0011c3106a60008e0e834b00046f9419d800233c20cdc0011ca1064e0008f2483230004681418980023b8a0c0c0011e1d05e60008f4a82bf0004712410f8002373a007c00f00361cd202fd55d0dea2284131805f01e60a7202fc15f08820fbc152955d02da043c31a840f13b6017c28d83270ede22841dc80e91f7105b6366957282bf03c4450405f8ebe1d8402f415d87ae58a20acc001191d055e19b82bb057a46ca0aac06d000f00040aa82b3000e323c21080011e7a055c0038f470566083468088191f920ccc71095190f2e09fc786415780023d2400385cd041a34047868001000e3d1c05d87dd0fb20b3474f4155800205546478dcd1e9200041068d0106ba357a0aac0010efa050c2e68c8f1e7a37341068d010fd638847928f0d20161b7448e87bf0f563bd20a1c001000d04ce3c582af0445042e0008ca6820b000477a4103ad1a58aa077ceeb00bd03960008e9e81b31b543d640bf8002357a05ac0011b9902ae13189f481530004680409180023982040c0011a6901e60008e2080eb0004a2c406f80023cd2036c0011dbd01060008ec4807300047a340139e9200060008012806b0ed4b6b9554803f)))) (q (q (ReplayFast.packedGroup 6 0x5ee2f18215008213240ef414582824bc2000c72b0002051491e40a58aa202940bd4243a5d64bd40a4916c84835e7cbc9814681df044c077407f876a098c03f423fa33e46940a59192845316fc27d874f06e1086e0378135067d085e20d8b55019a174c469418f8b9a1ea401440fb89921afc2f182171c82077a00fc153003d00f693693b724924a7407d818f0079085e20396fa8427083405d87d9069d074610681d084131afc05a420381d601b20efc0bb0d7e1372017d54d292223bcb028109005d076647582de838f00d41c141c5841a05620c5d2d324d60ddc9db4105898604120c3c4c5020905fe260810482cf12fc082414b897604120a4c4b90209050625b8104827f131c082412f8c060a42007c41b001d007e301801e820f0b3c0834123882e0522090d7210f29000e3ad8002821315ac084401b8036050208dc105027e521c097411782fe039c137826a81db090c10e40eb875202a2074c38902b103760f1805a80a33e741e2404b80a2037402540ad8482134405680f68043008400d80ec81bb032ca35801081b3578c1bf40818936041203fc44129ed013e10e81eb0a460862026c2b9057a4a2201bc2f50b421cac0a2836f000248f201ac14301d20d34b0280dd006e00d403a874d009a01fc02783e90b360be417a83bb07da0dbc9cd404f80fe00dc06e834d01d203dc02782cf07b6041442a8597038a584203fc04d006e00d40908017088e03a410385b50b7e03741a6807f01ee013c15584850aca06fc1a1404f806e00d41a6804d01ba048400b80e910aa08241c386f50782013c7ba848480ff00dc01a80dd01d2111c10385b50b7e0d341f4856505fe167c29c969b0a6d013601b844708c211a41ed86f7041100de0a180e92c0a037401b8415009a5c840f0807f05e6062419a8231055e118c3ee407f869a0374074804d10aa04141f480f7030e050c03f82cf06b61bfc23185972f3101fe1a680dd01d2013442a81052e4200dc0c383e901ee111c10385b50b7e58140a181390e4a5d0c23187a900ea1d34294931108a61c7a026c037082a0374074834d028601347ba856501020364026844701d20d3406e8037038e061c10385c30b6a077420b8dfb169204ac1fa82ff102201fc3d686f506b6041206cc04d006e111c07482070b6a0374b02834d057e0bcc0758b490256036408b40eb81d2013406e834d0aca3dd401b8415028602062428463031500de01b804d809a02fa01bc0eb069a052c06e80e92c0a07840408279057e096c13082690f3600da075c0dd069a03a41f4816102ce0a940aa408183c2037407496050102062487a82128103050c231839703c20ffc0c680e9069a052c06e96050406048c0ef81d901d2581406e818d0246077c1cb81e106d6111c10385f1069a052c12b8339066e0d5408d96cd065a241c48a80eb0101061e22380e9040e17c41a6814b01ba58141ce8229009a078411f8255042e048c12982c104b20dac10d81df03b2095c19c833706aa046cb66832d120e2454075c7870daa03ac183818707b6538a12bc22b062e09d4b66831b120e2454424878706f21b543db422b8a121f7413e41d981d258141b581e102860c9c1a6814b01ba07e413682e90666060418d82e50d7e5b344838849071e0a841bc873b10b6095c0ec822b27d23ffc3778ff284b309cc1798189066a01041f5873910a222ac147421784aa03741a68229009a08fc074814b2c0a086c101c203042e09e415f825b04c200dc1344217842e084e13982f3052e0622101c203042a084c19d80370631095606e834d0452013411f85651eea03a4b028143082a5d6c23180750e9a09540c5848484ab2d24129859b062a4e7a11fc22901ba0d34074816102ce0efc12e81ad02a908a606e80e92c0a0d340a184630f5208a422f83c900ea1d341f491ad273e041442a84bd271108a618586190215013e08280f7009e167c1b6421b8286118a0c5c3e901ba03a4b02834d0286086c026810510aa08a4bad82930b3e01d43a6818a84531ea41af81fe84370d3403883e9014107fe03a9438838f0c7c1c541c58dfe0db209ac48102090466481820505390006000825904f2047419840018002046410141278eae132442f8bf2821700e40ff8252815711040554007800e098c05f4103896a041204ec4bd0209001e0a180390006040c04e8929038e001c10d4103817e00e404f823f07725cfc0aa82950d52049c12a80511fe9000e3ae8002811b02341d58797081e5e2c08183bd280a0f84211843f0216024c0f0834502ba0314043813506420d8403a871300263c743c2891912124f840ac4175833a23641a7410b8206501421f8013020605d428c94050846428cb7883ab0f2e08a40dd810b0d3207aa0bac6ff0755040e1d586ff081e0eacbc581c529ae50241f1843f020602fc40e94370dee0ca400980790326041436e8174868b1bf41d54103838a50241f1840f0132027c07a8102838b0f0405f412586da0412046c3ab081e28f400b863f016603340f780f7024a0ebc1e081c50a8a023403d86ff09220d121d7c0cd07561bf4b1543aba6fa02fa1d4c21104a50e2610580a8870f10ec496437b82b20bee10b806c837301b40ac821704a5029e20b80df0eba55342258077103215947ba81b90292029c35b893a85830ffc204823085430a841e982a302be) (q (ReplayFast.packedGroup 6 0xac05f809f077210aa015c16902aa1acc1db94d500561a540b4803504f6165c0e7404983060552017c4ab2bd65de4088401f8dd211241a088eb09090076229845704850036027800d21fa007a006c02f003a165c027800d03c20ecc1df83bd02fe01b4024811b01da1ba402a8449024a1bec032405580aa123ca4686250cd25b44b608f9e809300bc0bf804f077a00742cb8855009204c40e5402f805e007402786a300e202a40368597038a5bd407a977280e3013c1b186a3003a165c1c2807d04364c52033c24b0e9e1e3a032c7630dfe5de43c78f8b108e1a1c355809f04d603f43b281032f2209e4bc7404f803a0bac0c9802f0152003405a81e10ec60dbc03781d70bf6177c27a8127067d0126017838280030dbc2cd807d0001007e0178202801b1a7c00e801f00fa166c017800d030a0dcc1c280a9249a0f147dc825320c603341088247092a095c928401f805e02341c181e10ec6007406689e1016603dc12f810706de1cac2cb80fc801b003400f808d00d9007e0f08763003a166c00f82550f9e094c1b783150001007e00681e1003a00bc26f8271058e0cac17982bf0082069419f84f5003d0036006844f04aa033400e804916aa02cc2da80f709ce097c37a8036809300bc075401184364d62006c01d089e0954024859b019a00bc1e8801101ee0cfc12986fd2bc6003418a8211074606740408322802309c417b827100420044066841b03b611140a3834b0726173c1238fe7054e21fc08f4049819a02cc07b86ff04be00de0838597024900760f0803700da00740248159005e02a4108825303920efc05f4049806e01b40178380806f43f400ec763003a137c0ac80370f4a0dbc046937d040208bc08e804e803b0974048806f005e01b43b1806707860e0c1b78049003a24344878841111a019408681ef083602d419f85df026a1afcb4f8192803b177c3b68bff067e1aec3cb86bf016a106c0b6801d05b501262ef802f07061d8c1b780cd00921db4104833e809300bc1c180cd00da1d8c1b7890d1082019402480b480cb12640724049805e0124129806707860e0c06480c3019e0b3c03683590ec6019404f83650e560dbc3ab854104362434420890721c6460c97492571ad24eac0ad4067805e019c1c14069870201b2033c76306de0d94395806907fe019c0484069a5ba095c98d96e3059e041ca3481570461019e1ac80e500de0c6c3b1872b06de4b7422c8217217e1d5c5ff8907121a216c4208d69016901263b1836f0e5608d40c6825d078a0e42017c02f00e2094a017c069064a0634aa6804911de050c0178073070a019c2cd831506de1cacaeb932c80e702fca4886e1006a112c0be822701be1aa41e2811880d300bc0364049ac0a03c410296052a9a01c401a82512f921bf437f82f50b422164092848f020e54f43348491009201a2038c1430c16112c0ee875d1f925c64aa69605014a058407086cb04a204249df8f8b108e08842ee836f0b2e123c07e40678cfe04ec2ee80a6805f005c3d2860b03ba1d740a185ef005d01961fc8405056901368b7931302ce4c5a01dc5eb29c61d02018c6f500ce5784079814b006200ec026920f02824802026d5e100e601340de807101ea0194983809b23c24dd42e2929481370504a9691d5036a4a22039c1452601019607995e1009a0194173807326ea4ccc34184532b0d01ceaf08141100e4c8a026d2c702824ada01dc14b037a01c407a80f325ce47ec8e592ad26b654b440b94672c9a4a0c9838807263100c603395e1029606f407a8691038601cc018803b25ce472c94186d9263100ee0e1869100e601c4af080f501e6050490092f123aa4a2402693230076028cb268453101a203c18887d510ae094c17080bd0346525c86881e32472026c1b483a72a1901ce143962e80cf578407a80f300ce01cc348890b01fe06540bf81c3006106560a0819481ff01cc079890b01ea4b9c8fd91cb24aa07ec0bf81c325060b6407f82b924662cb4187819726310656900925d03f605fc8ea92f103860b640268b2d1936065c143932280cf03d4079819500ce050490092f123aa4adc2a6925c80cf4c048f0920f26ea5be496380a309950196032814100ce483a032d20100ca4ada0cad2e723f6472c9a292550d364ab20bfc09f017d00c694a930102fe03cc07a8031241e478416c803505720d4417382ed258e4e8437b94c508d2087c118417fa342094c0ca81a1035e518c91f93752ba605249ad4031a52a4c0407980f523c20b6415c8353049a00c410896f9046201c4bcf84110a7e5554a22414b854a05fc134814b26890a969a8938b02824daa150d365052f4e0c0a491a8852b453c9148149244d0a4e8a5814923810a3e14791aa85234ae40a4916081fb03f4060428fa6ce05249c3410382060274082934c8207464c081918481fb03f48c18103231d09e60a4937281fb0274082934881834d549b78149233500ce01980c101f906560ca926484eb2264af58855280509ae135918b232e040c8bf426b84d64d4404e934484d704140a4936a84d305fc9ad426384aa1ea2130c4171a525234b5a425d8f5e1d1a12dc14922ed096617a85a10f75095e1958135055d09560dc8fc90705085617d825283a300d40a183470f2e5b34487888d0bc605ec0e884c903be05620bfc17f02064dd20e8c1d10339) (ReplayFast.packedGroup 6 0xc0a180170dfe0a24142878f094a1c3c38483f51f7240c42104017817e1124374830304ce000c0a180170e0257fc033401788921ba41a0800d2d3230a42bc800f800602d401a81d10059001622486e90682035409481370126007a001c0bf00061bdc3788005011a103cb08846704a6006c0ae400580061bc400281b902860334b2f902b001a0e32002c0030dea1bdc0a1809f000a0a2c14c9469001e033420d801901ee0034395836f05c61734147400f813e000c37a8005053a0ee414586f70286003c00681c70e560dbc1c185cd02aa207c0b5818b01c9003e0ac800f03a601a2002c003000a003437480172cbe055412a86070b2a13e42b84005aa76027c00186f50dee1bc40a185cd000a00740108595024a0734a3482d901960314ac080cf0c5215da010c1430b9a1a44a9d809f020e071cacc86eb0c4e0aa4393861f005100760a185cd000a027c00186f5006e003e00b8154800b027c00186f7019a106c00c802a80070084026804b001e050c00287a90b9a000c1ce8023003a062402082a10dba069402f809706c9008e30d94692b020eb414f4021809a012c0078143000a1ea42e68003009e00848bb83b90046041ca34803d047e13941d64023a2da464c1598025230a06fc0a09157234a01ac14485cb052100860018005001e050c2e687a90096013402782b3006600840a48023030e0122019c04d0096010c00781070066005c0aa8595039900861218021269a401c0b392b105124d7a019c003000a003c0a185cd0f52012c026804f0566041ca348033264a4bd401e900726e64ae409f828900a900ce04e803303fe1654998403380c202740b39469031a00f497f938f2526401c37d828900664b3201ec5030a5214ac0df859500ea1d3401e404fa70646a414b933b013a4d941dc9399020e1654158404d8086056400782148097010c0ac800f013e0852021c00f028600143d485cd00060334b2f802b013e03cc04a85a105ea1a1409182768057041c0a180250b422784395802986de0a3a012c10326b20494011919e80434c9412d931c800b0034b2f800d001e000c0ac8255004a0084b57822d000a039c22480f301e2038c7dc836501aa00a4aff815480531bf437f82d928d20a0414a804d03ca0a4a010c02100f10096010803500f10086007825505c200841ae9491040a240c37f868e80430b84006800f000600847dc81550c0e165441d87cd0e861cfc0b2816f0226021c0ae816d015e57fc09980888043003c0068fb9002f027c1df81390fca1bec3ef400f80060094007869f0051003e1dd840f011a050c0668017018e07bcbc9802b02da003c03c965700960a0c395836f05ea0084060830f23d900a60468253000600941da802900f203a4021806300ea1d342cf82d725fa4e5c176920a8087103cb0886ff0dfa023407980f101c20b64a34823b024a069c2cf4029811a094c01a80e8804b023412984690dfa5024b15843d003703340744003828654ec00d802500065aac30d829d01b201643539649060a01e4014804308d21732021c00d05362d1c1ab873f0b8e03ba01fc19b201609b2001c03f004a54ec0018f9904720a2c37d96492ef2592c16c89cb219203347dc4003807e009400d953b0286000c000805f077201e40218689044a5cbc380818f04760b44169807b00420a0c2714043aa7612ac1b3825d031d000e01f8025003654ec1e2804300f2000c02784ab06fa57fc39f81130cb201744e5404f801a1a241ba87010532055416882d30031010e49481c68007000c012801b2a76050c170818f2c920d9c12f82f10e020a64318862f015a08ec02181d30c12198435885ef0f85010e2268021048900fe012801b011a103c1da961104a603a4207808d019a2d540f79793005600fc07b97c9033d009600d80f301ea009420782d508d10096af192990536079ca9d8143031e01e200dc1430dfa006c07a95e325320b640ae828d2812010a00dc6ff0dfa1e5ca9d814305323e6414e823b004a006c078825f2f920574021d12f0f51006e07b953b0f2e1bfc7cc829d053208ec0129469047a033416480c500361bfc37e953b0286010c3d482630afa0034303805109f2033c2ba82232a021ae200dc85528aa055400d82530b3e0662012d53b011a00941298079009e00a422e80f7019a031407481a70201013e0468253081e03c403d825f009e1bf4b0880e90042090202ac0492349013e20782db03660a9c0d38020808754ec37e81430f5208b403c804301e2097cbe4815d225d010ea9d800d23da518c5a387b101ee03347dc859502a9008e1598149030e041401186ff00865924a9d8305005201e2021c6ff0df60acc0a48187020a008c042829725ea4dfc80392b905120a14992907d05b24a2c11a80f1008600ca024d3a526064dec803953b2591008e37b86f5271e4c0c9bd9463168e54ec1719267274e4b24908802305ce56aa015c08d0b41002e100813503d5000600583dd0002002c08a8254801705f4005802b000204541bd402b8016000408a804904a5002e069803500f2110ca0484690f2e07840098395065d0006027800b005607843b1817d0001013e0058159005644cc10a400b888602fc09084f101c2013c09585c902e6002a027c01702fa00ac0f08763001a1cac2e687a906de01f42cd939c8057110c0b497190306))) (q (ReplayFast.packedGroup 5 0x243c44681930bd607842f184c92d3e137423f80b12b1607d447683d707b603dc18386f10061005e16082cd058e0b7400e824d033a178c0ac86bf2d9a13245a4890d121e244c1658841111a21b41cf831b09ba0b1405882b92ace562a007c00f002e006601a80a8802f000c05a800f03c20cfc0a180030d7e005c3d2843f09be056400e80bb0c16524410386f101a1005e0f096cd121e223448389150bc605d400d8044801f0cfc00b81e10bc61d5c008800303f2075c217801f09be5e4c4358b49147a0e64058801904a6003c0a884090d7e5b34483890f0ff622340fe84dd056e132418d83090351007e19f800302b202d40f085e32d9a243c446801b83be13240c94017867e050c001801702b2007c01c8001003a006c3be8437001e00840f4869d06910086b6689072266245403c8313007d00762f28191049a00740ce401f8bca07840e0824f003b13248f3401b867e05640a18003226601e42198047223605e43d2810f062609b200bc01109be21ac5a48a3d0032037400b80128033001c24587b5063a0f1a00bc33f002e1a7403c4017838211ac0dd4011867e064c00180b503c2178c35f96cd121e2234b4f813500dd003e08782330492093434e83508017000c05a40078022003c01c80050006050c3d4800702e2005c37d86f5290e02ac0054017802206ac05f4011801e00e400281430b9a1ea42d082f5070a096413b83b1063e042c1308010801707ac10c80f90016151c10e400f801e00e401a8fb90032005c0f380f502c6026400386cb02e216543fb81d8802f003c01c80350036005cb9f82fc802f1bd400d844106820064182826f01aa005a00dc00f0072006a00cc00f007200d407380e3003203547dc401b806a3ee200cc0f3001e00e401a8fb9002f07b4003400f8bd6003c07888ed03e1003e0078441074a0c0418389010dc6006400b84f901ee032406181770116023a00cc5eb01ea5c2c0f8813d0141005e01a80050c1a17ac0ed803b01ee0f7c11b95750359003e2f581db000a00d41ed83f105560ab4268801701ea03c406493bb007604b413786f5001e09d4306851f0a42049200bc3db2c15003e08b81770ad2020a002c00d0dd202fc002807f2e22197412a80f103ed001605f86e90892003401a80030286005c1ed82ad2b36003c37f86a7073657fc3c7802f04521c2400281851f72099401d400588921ba43c985b52bfe0f6cacd800d03e6001429e94692d820552007c01707b6003405f81430006566c1fe831d0076003a00bc0bf0dd2112400181430606005c3d28469094a0a241258700802f1ba422480bf18525a6402b8341001a15e4181875d006a) (q (ReplayFast.packedGroup 4 0x488d843904a650d407440098022002c00481e1000e0054129819300260a8c20487570f2e1b7419f85e30992003c054805b087a07540ef8527110e55ac0484011800e004412980158f2e0eaa008c0070022006403c40118f2e01e4245820b02b1003e0a8812e8013001c3cb83ab04a6137c0ac820b001210fc00280070f2e02a44779491040a55344818487001e005401386f5024a25ec41c400f8b3e000c0038797028600bc00488ef29220814aa68f8b0dea04942b284928013094c26f815900020e22003c1e10016003c00182c10eae001c0088503002e010415782bb034a13242f186bf2d9a0a8c483890f0ff62454446900b02f613740c48b49016202e405b82732b165c2c09e825301b60b1c0eb86030866107442d889b02a6053c0a68008802f001c03c8017000e003c008833f04fe1f6410980b102b25c2c1c24017800e003c0088017067e000413f87d9017605645a485530741005e00081a9036e0cf426485e30d7e5b34487888d09ba077c05881592b165c2c5a48053027a094c0d880db0456057a003c00f0006001c0f08005006a00440a1801700360abc0c0833704220834129820f137609f4177893f062d006e00381e10006050c008800f006a005c00d8159016a5b34106890f111a05ea00dc003016a00440f086bf2d9a) (ReplayFast.packedGroup 2 0xc0038143000202d40f085cd001a001403c800902b201b45a481430b9a1e5c19f81930bc61afc2648091001602a4b02807701e21662005c427061a0a8c0eb860301ae0b0c99b88930daa13ac108808104a60bac0f983d72bfd00260f08001000602d4151806d067e064c18680fa8003001c3cb800901ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38900 : (runProg 6 (evenMask 217) (s38900,get4 s38900 0) p38900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h72 h80 h88 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s38900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z6168,(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R Z4340 u103 103),Z7140,(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),Z5090,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),(R Z5553 u102 102),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3645,Z6434,(R u65 Z130 65)⟩,⟨Z1017,(R (R Z4542 u60 60) u124 124),Z7525,Z1017⟩,⟨Z1723,(R (R Z5175 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z5674 u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z6586,(R u65 Z434 65)⟩,⟨(R Z1195 u88 88),(R (R Z4724 u60 60) u124 124),(R Z7673 u88 88),(R Z1195 u88 88)⟩,⟨Z2133,(R (R (R Z5304 u60 60) u112 112) u124 124),Z2133,Z2133⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z559,(R Z4159 u103 103),Z6844,Z559⟩,⟨Z1388,(R (R Z4988 u60 60) u124 124),Z7792,Z1388⟩,⟨Z2244,(R Z5438 u112 112),Z2244,Z2244⟩,⟨Z3232,Z6001,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,Z6218,(R u65 Z28 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R Z4386 u102 102),(R Z7233 u88 88),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1552,(R (R Z5112 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u49 Z2503 49),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3710,(R Z6476 u88 88),(R Z191 u100 100)⟩,⟨Z1042,(R Z4584 u100 100),(R Z7575 u88 88),Z1042⟩,⟨Z1786,(R (R Z5198 u20 20) u100 100),Z1786,Z1786⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5701 u112 112),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z481,Z3886,Z6660,Z481⟩,⟨(R u93 Z1286 93),Z4914,Z7699,(R u93 Z1286 93)⟩,⟨Z2171,(R (R Z5335 u20 20) u112 112),Z2171,Z2171⟩,⟨Z2990,(R Z5826 u103 103),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z576 16),Z4196,Z6869,(R u16 Z576 16)⟩,⟨Z1416,(R Z5007 u112 112),Z7833,Z1416⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R Z5461 u60 60) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨(R u120 Z3292 120),Z6038,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,Z6278,(R u1 Z45 1)⟩,⟨Z924,(R Z4432 u100 100),Z7280,Z924⟩,⟨(R u93 Z1590 93),Z5131,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2520 113),(R (R Z5612 u100 100) u112 112),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3758,Z6524,(R Z270 u8 8)⟩,⟨Z1116,(R (R Z4631 u103 103) u112 112),Z7615,Z1116⟩,⟨Z1832,(R Z5239 u103 103),Z1832,Z1832⟩,⟨(R Z2756 u56 56),(R Z5725 u103 103),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z506,Z4078,Z6705,Z506⟩,⟨Z1329,(R (R Z4934 u60 60) u124 124),Z7734,Z1329⟩,⟨Z2189,(R Z5371 u20 20),Z2189,Z2189⟩,⟨Z3038,(R (R Z5860 u60 60) u124 124),Z3038,Z3038⟩⟩,⟨⟨Z605,(R (R Z4244 u60 60) u124 124),Z6983,Z605⟩,⟨Z1456,(R Z5034 u103 103),Z1456,Z1456⟩,⟨(R u109 Z2319 109),(R Z5487 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,Z6084,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z6384,(R u1 Z92 1)⟩,⟨Z962,(R Z4495 u112 112),Z7381,Z962⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5151 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3800,Z6556,(R u72 Z328 72)⟩,⟨Z1148,Z4671,(R Z7643 u88 88),Z1148⟩,⟨(R Z1950 u40 40),(R Z5278 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 Z2815 120),(R Z5745 u112 112),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z539,Z4116,Z6817,Z539⟩,⟨Z1356,(R (R Z4963 u60 60) u124 124),Z7761,Z1356⟩,⟨Z2220,(R (R Z5410 u20 20) u112 112),Z2220,Z2220⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5962,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4313,Z7022,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5058,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z5526,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3388,Z6130,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z6184,(R u1 Z11 1)⟩,⟨Z776,(R Z4351 u112 112),Z7154,Z776⟩,⟨(R u29 Z1509 29),Z5095,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),(R Z5558 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3672,Z6448,(R Z163 u8 8)⟩,⟨Z1024,Z4547,Z7534,Z1024⟩,⟨Z1735,(R (R Z5180 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2604 113),(R Z5680 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z6600,(R u65 Z447 65)⟩,⟨(R Z1199 u88 88),Z4731,(R Z7681 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,(R (R Z5311 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,(R Z4172 u112 112),Z6850,Z563⟩,⟨Z1395,(R Z4992 u100 100),Z7796,Z1395⟩,⟨Z2251,Z5443,Z2251,Z2251⟩,⟨Z3237,Z6008,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z6244,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4395,Z7239,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5117 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R (R Z5585 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R Z6484 u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R Z4595 u102 102),Z7590,(R u93 Z1077 93)⟩,⟨Z1811,(R (R (R Z5205 u20 20) u60 60) u124 124),Z1811,Z1811⟩,⟨(R u120 Z2667 120),(R (R Z5709 u100 100) u103 103),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z489,Z4052,Z6672,Z489⟩,⟨(R u93 Z1299 93),Z4919,Z7713,(R u93 Z1299 93)⟩,⟨Z2176,(R Z5345 u20 20),Z2176,Z2176⟩,⟨(R Z2994 u124 124),(R (R Z5831 u103 103) u112 112),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z580,Z4212,Z6880,Z580⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5015 u100 100),Z7844,(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2301 45),(R (R Z5468 u100 100) u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3313 u112 112) u124 124),(R Z6054 u88 88),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,Z6352,(R u65 Z65 65)⟩,⟨Z928,(R Z4451 u112 112),Z7292,Z928⟩,⟨(R u93 Z1594 93),Z5136,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R (R Z5620 u102 102) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3762,Z6534,(R u72 Z284 72)⟩,⟨Z1127,(R Z4643 u103 103),Z7622,Z1127⟩,⟨(R u45 Z1873 45),(R Z5249 u102 102),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,(R Z5730 u103 103),Z2769,Z2769⟩⟩,⟨⟨Z511,(R Z4087 u102 102),Z6712,Z511⟩,⟨Z1337,(R Z4938 u20 20),Z7738,Z1337⟩,⟨Z2199,(R (R (R Z5377 u20 20) u100 100) u112 112),Z2199,Z2199⟩,⟨(R Z3046 u124 124),(R (R (R Z5867 u60 60) u112 112) u124 124),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4251,Z6995,(R Z612 u80 80)⟩,⟨(R Z1464 u124 124),Z5040,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2323 109),(R (R Z5496 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z6094,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z6400,(R u1 Z102 1)⟩,⟨Z970,Z4507,Z7390,Z970⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5159 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z5652,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3816,Z6562,(R u72 Z334 72)⟩,⟨Z1155,(R (R Z4684 u60 60) u124 124),(R Z7649 u88 88),Z1155⟩,⟨(R Z1998 u40 40),(R Z5283 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u120 Z2822 120),Z5752,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z544,(R Z4128 u20 20),(R Z6823 u88 88),Z544⟩,⟨Z1360,(R Z4970 u102 102),Z7776,Z1360⟩,⟨Z2229,(R Z5417 u20 20),Z2229,Z2229⟩,⟨Z3181,Z5974,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z685 16),Z4318,Z7030,(R u16 Z685 16)⟩,⟨(R u93 Z1493 93),(R Z5065 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R Z5532 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3422,Z6136,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z6194,(R u65 Z20 65)⟩,⟨(R u16 Z783 16),(R (R Z4360 u60 60) u124 124),Z7162,(R u16 Z783 16)⟩,⟨(R u93 Z1529 93),Z5100,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u16 Z2445 16),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3680,(R Z6456 u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨Z1031,(R (R Z4556 u100 100) u102 102),Z7548,Z1031⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5185 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z5690 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z462,Z3878,Z6636,Z462⟩,⟨(R (R Z1223 u20 20) u56 56),Z4906,(R Z7687 u88 88),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2157,(R (R Z5317 u20 20) u100 100),Z2157,Z2157⟩,⟨Z2942,(R (R (R Z5814 u60 60) u102 102) u124 124),Z2942,Z2942⟩⟩,⟨⟨Z567,Z4182,Z6854,Z567⟩,⟨Z1407,(R (R Z4999 u60 60) u124 124),Z7823,Z1407⟩,⟨Z2260,(R Z5449 u112 112),Z2260,Z2260⟩,⟨Z3260,Z6016,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z6254,(R u1 Z37 1)⟩,⟨(R Z904 u20 20),(R (R Z4411 u60 60) u124 124),Z7251,(R Z904 u20 20)⟩,⟨(R u29 Z1566 29),Z5121,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R Z5593 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3729,Z6494,Z247⟩,⟨Z1091,(R (R Z4604 u102 102) u112 112),Z7596,Z1091⟩,⟨(R Z1815 u100 100),Z5215,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2713 113),(R Z5716 u100 100),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,Z4062,Z6680,Z497⟩,⟨Z1310,Z4924,Z7717,Z1310⟩,⟨Z2181,(R (R Z5353 u20 20) u100 100),Z2181,Z2181⟩,⟨(R Z2998 u124 124),Z5841,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4220 u102 102),Z6916,(R u16 Z584 16)⟩,⟨Z1441,(R Z5022 u102 102),Z7849,Z1441⟩,⟨(R u45 Z2307 45),(R (R Z5476 u102 102) u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3320,Z6064,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,Z6362,(R u65 Z69 65)⟩,⟨Z932,Z4467,Z7355,Z932⟩,⟨(R u16 Z1616 16),(R Z5140 u103 103),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2528 49),(R (R Z5627 u103 103) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3767,Z6542,(R Z298 u102 102)⟩,⟨Z1139,Z4651,Z7630,Z1139⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5259 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2778,(R (R Z5735 u60 60) u124 124),Z2778,Z2778⟩⟩,⟨⟨Z518,Z4095,Z6757,Z518⟩,⟨Z1346,Z4954,Z7749,Z1346⟩,⟨Z2209,(R (R Z5383 u20 20) u102 102),Z2209,Z2209⟩,⟨(R Z3050 u124 124),(R Z5907 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4260 u20 20),Z7002,(R Z617 u80 80)⟩,⟨(R u29 Z1475 29),Z5045,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),(R (R Z5506 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,Z6102,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z6412,(R u65 Z116 65)⟩,⟨Z980,(R Z4523 u103 103),(R Z7505 u88 88),Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5164 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z5657,Z2575,Z2575⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3825,Z6568,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1167,(R (R (R Z4700 u60 60) u112 112) u124 124),(R Z7655 u88 88),Z1167⟩,⟨Z2003,(R (R Z5287 u103 103) u112 112),Z2003,Z2003⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z548,Z4136,Z6830,Z548⟩,⟨Z1370,Z4977,Z7780,Z1370⟩,⟨Z2236,(R Z5423 u103 103),Z2236,Z2236⟩,⟨Z3203,(R Z5982 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z719 u80 80),Z4327,(R Z7111 u88 88),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),Z5071,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z5536,Z2382,Z2382⟩,⟨Z3452,Z6148,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z6208,(R u65 Z24 65)⟩,⟨(R u16 Z790 16),Z4378,Z7210,(R u16 Z790 16)⟩,⟨(R u93 Z1533 93),(R Z5106 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),(R Z5572 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3688,(R Z6468 u88 88),(R u72 Z178 72)⟩,⟨(R Z1038 u88 88),(R (R (R Z4578 u60 60) u100 100) u124 124),Z7559,(R Z1038 u88 88)⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨Z2628,(R (R Z5695 u60 60) u124 124),Z2628,Z2628⟩⟩,⟨⟨Z472,Z3882,Z6652,Z472⟩,⟨Z1254,Z4910,Z7692,Z1254⟩,⟨Z2161,(R (R (R Z5324 u20 20) u60 60) u124 124),Z2161,Z2161⟩,⟨(R Z2970 u60 60),(R Z5821 u103 103),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4190 u20 20),Z6865,(R u16 Z572 16)⟩,⟨Z1411,(R Z5003 u102 102),Z7829,Z1411⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z5456 u103 103),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3267,Z6026,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,Z6270,(R u1 Z41 1)⟩,⟨Z920,Z4417,Z7260,Z920⟩,⟨(R u93 Z1580 93),Z5127,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z5602,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z266,Z3738,Z6508,Z266⟩,⟨Z1107,(R Z4615 u102 102),Z7604,Z1107⟩,⟨Z1822,(R Z5230 u112 112),Z1822,Z1822⟩,⟨Z2731,(R (R Z5720 u102 102) u112 112),Z2731,Z2731⟩⟩,⟨⟨Z501,Z4067,Z6684,Z501⟩,⟨Z1322,(R Z4929 u103 103),Z7726,Z1322⟩,⟨Z2185,(R (R Z5363 u20 20) u100 100),Z2185,Z2185⟩,⟨Z3018,(R (R Z5851 u60 60) u124 124),Z3018,Z3018⟩⟩,⟨⟨Z595,(R Z4235 u112 112),Z6970,Z595⟩,⟨Z1447,(R Z5028 u102 102),Z1447,Z1447⟩,⟨(R u109 Z2315 109),(R Z5481 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,Z6076,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3586,Z6376,Z88⟩,⟨(R Z957 u20 20),(R Z4476 u100 100),Z7363,(R Z957 u20 20)⟩,⟨(R u16 Z1626 16),(R (R Z5145 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2532 49),(R (R Z5635 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3794,Z6548,(R Z321 u8 8)⟩,⟨(R Z1144 u88 88),(R (R Z4662 u60 60) u124 124),(R Z7636 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1946 u40 40),(R Z5263 u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2803,(R (R Z5740 u60 60) u124 124),Z2803,Z2803⟩⟩,⟨⟨Z531,(R (R Z4110 u60 60) u124 124),Z6799,Z531⟩,⟨Z1351,(R Z4958 u103 103),Z7753,Z1351⟩,⟨Z2213,(R (R Z5398 u20 20) u112 112),Z2213,Z2213⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5954,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4276 u20 20) u100 100),Z7008,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5054 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),(R Z5516 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3378,Z6118,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z6426,(R u65 Z126 65)⟩,⟨Z984,(R Z4533 u112 112),Z7515,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z5662,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3850,Z6578,Z406⟩,⟨Z1187,(R Z4707 u112 112),(R Z7668 u88 88),Z1187⟩,⟨(R u109 Z2110 109),(R Z5298 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2877 120),(R (R (R Z5787 u60 60) u100 100) u124 124),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z555,Z4148,Z6839,Z555⟩,⟨Z1381,(R Z4983 u103 103),Z7785,Z1381⟩,⟨Z2240,(R (R Z5428 u60 60) u124 124),Z2240,Z2240⟩,⟨Z3208,Z5990,Z3208,Z3208⟩⟩,⟨⟨Z724,(R Z4334 u102 102),Z7131,Z724⟩,⟨(R u29 Z1501 29),(R (R Z5083 u20 20) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z5541,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,Z6154,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,Z6170,(R u1 Z6 1)⟩,⟨(R Z772 u80 80),Z4343,Z7143,(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),Z5091,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),(R (R Z5554 u102 102) u112 112),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z139,Z3649,Z6436,Z139⟩,⟨Z1018,(R (R Z4543 u60 60) u124 124),Z7526,Z1018⟩,⟨Z1725,Z5176,Z1725,Z1725⟩,⟨(R u49 Z2591 49),(R (R Z5675 u102 102) u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z6588,(R u65 Z440 65)⟩,⟨(R Z1196 u88 88),(R (R Z4726 u60 60) u124 124),(R Z7677 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R Z5305 u112 112),Z2136,Z2136⟩,⟨Z2893,(R Z5800 u102 102),Z2893,Z2893⟩⟩,⟨⟨Z560,(R Z4160 u103 103),Z6845,Z560⟩,⟨Z1389,Z4989,Z7793,Z1389⟩,⟨Z2246,(R (R Z5440 u60 60) u124 124),Z2246,Z2246⟩,⟨Z3233,Z6002,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,Z6231,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4387 u102 102),(R Z7235 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5114,Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z5579 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3712,(R Z6478 u88 88),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),(R Z4588 u100 100),(R Z7577 u88 88),(R u29 Z1044 29)⟩,⟨Z1788,(R (R Z5200 u20 20) u103 103),Z1788,Z1788⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z5705 u60 60) u124 124),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z483,Z3902,Z6662,Z483⟩,⟨(R u93 Z1287 93),Z4915,Z7700,(R u93 Z1287 93)⟩,⟨Z2173,(R (R (R Z5337 u20 20) u60 60) u124 124),Z2173,Z2173⟩,⟨Z2991,(R Z5827 u103 103),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z577 16),Z4203,Z6870,(R u16 Z577 16)⟩,⟨Z1419,(R (R Z5009 u60 60) u124 124),Z7835,Z1419⟩,⟨(R u45 Z2297 45),Z5463,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3294,Z6046,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,Z6280,(R u65 Z62 65)⟩,⟨Z925,(R Z4435 u102 102),Z7284,Z925⟩,⟨(R u93 Z1591 93),Z5132,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3759,Z6528,(R u72 Z275 72)⟩,⟨Z1117,(R (R Z4632 u103 103) u112 112),Z7616,Z1117⟩,⟨Z1833,(R Z5242 u112 112),Z1833,Z1833⟩,⟨(R Z2757 u56 56),(R Z5726 u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z507,Z4079,Z6707,Z507⟩,⟨Z1330,Z4935,Z7735,Z1330⟩,⟨Z2191,(R Z5372 u20 20),Z2191,Z2191⟩,⟨Z3042,(R (R Z5861 u60 60) u124 124),Z3042,Z3042⟩⟩,⟨⟨Z606,Z4246,Z6987,Z606⟩,⟨(R Z1461 u124 124),(R Z5035 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2320 109),(R (R Z5491 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,Z6086,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,Z6386,(R u1 Z99 1)⟩,⟨Z967,(R (R Z4502 u60 60) u124 124),Z7382,Z967⟩,⟨(R Z1654 u88 88),(R (R (R Z5154 u60 60) u100 100) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),(R Z5646 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3810,Z6557,(R u72 Z329 72)⟩,⟨Z1151,(R Z4676 u112 112),(R Z7645 u88 88),Z1151⟩,⟨Z1989,(R Z5279 u102 102),Z1989,Z1989⟩,⟨(R u120 Z2817 120),(R Z5746 u112 112),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z541,Z4123,(R Z6819 u88 88),Z541⟩,⟨Z1357,Z4964,Z7762,Z1357⟩,⟨Z2223,(R (R Z5411 u20 20) u112 112),Z2223,Z2223⟩,⟨Z3158,Z5964,Z3158,Z3158⟩⟩,⟨⟨Z671,Z4314,Z7026,Z671⟩,⟨(R u93 Z1490 93),Z5060,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z5527 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3412,Z6131,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z6186 u88 88),(R u1 Z12 1)⟩,⟨(R u16 Z778 16),(R Z4352 u112 112),Z7156,(R u16 Z778 16)⟩,⟨(R u29 Z1510 29),Z5096,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2424 109),(R Z5559 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3674,(R Z6449 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨Z1025,Z4548,Z7538,Z1025⟩,⟨Z1736,Z5181,Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z5682 u103 103) u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3875,Z6630,Z455⟩,⟨Z1200,Z4732,(R Z7684 u88 88),Z1200⟩,⟨Z2151,Z5312,Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R Z5806 u102 102),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,(R (R Z4178 u60 60) u124 124),Z6851,Z564⟩,⟨Z1396,(R Z4993 u102 102),Z7818,Z1396⟩,⟨Z2253,(R Z5446 u103 103),Z2253,Z2253⟩,⟨Z3242,Z6010,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z6246 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4402 u112 112),Z7243,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5118 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z5587,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z6486 u88 88),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R Z4596 u102 102),Z7591,(R u93 Z1082 93)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5207 u20 20),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z5710 u100 100),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z491,Z4054,Z6674,Z491⟩,⟨Z1304,Z4920,Z7714,Z1304⟩,⟨Z2177,(R (R Z5347 u20 20) u112 112),Z2177,Z2177⟩,⟨(R Z2995 u124 124),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z581,(R Z4214 u100 100),Z6882,Z581⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R (R Z5018 u60 60) u100 100) u124 124),Z7846,(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2302 45),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3317,(R Z6056 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R Z6354 u88 88),(R u65 Z66 65)⟩,⟨Z929,(R (R Z4458 u60 60) u124 124),(R Z7340 u88 88),Z929⟩,⟨(R u93 Z1595 93),Z5137,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3763,Z6535,(R u72 Z285 72)⟩,⟨Z1128,(R Z4644 u103 103),Z7625,Z1128⟩,⟨(R u45 Z1880 45),(R Z5253 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2771 120),(R Z5731 u103 103),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z512,(R Z4088 u102 102),Z6720,Z512⟩,⟨Z1341,(R (R (R Z4949 u20 20) u60 60) u124 124),Z7739,Z1341⟩,⟨Z2203,(R (R (R (R Z5379 u20 20) u60 60) u100 100) u124 124),Z2203,Z2203⟩,⟨(R Z3047 u124 124),(R Z5868 u112 112),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4254 u20 20),Z6996,(R Z613 u80 80)⟩,⟨(R Z1465 u124 124),Z5041,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2324 109),Z5498,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3355,Z6098,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R Z6402 u88 88),(R u1 Z103 1)⟩,⟨Z971,(R Z4516 u100 100),Z7396,Z971⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5160 u102 102) u112 112),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z5654 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3820,Z6564,Z343⟩,⟨Z1156,Z4687,(R Z7651 u88 88),Z1156⟩,⟨(R Z1999 u40 40),(R Z5284 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2839 u103 103),(R (R Z5754 u100 100) u102 102),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z545,Z4130,(R Z6826 u88 88),Z545⟩,⟨Z1362,(R Z4971 u103 103),Z7777,Z1362⟩,⟨Z2231,Z5418,Z2231,Z2231⟩,⟨Z3182,Z5976,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z686 16),Z4319,Z7050,(R u16 Z686 16)⟩,⟨(R u93 Z1494 93),Z5067,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),(R Z5533 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3424,Z6142,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z6196,(R u65 Z21 65)⟩,⟨(R u16 Z784 16),Z4362,Z7165,(R u16 Z784 16)⟩,⟨(R u93 Z1530 93),Z5101,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u16 Z2451 16),(R Z5565 u103 103),(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u72 Z172 72),Z3682,(R Z6458 u88 88),(R u72 Z172 72)⟩,⟨Z1035,(R Z4563 u100 100),Z7551,Z1035⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5186 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2615 113),Z5691,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z465,Z3879,Z6640,Z465⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4907,Z7688,(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2158,(R (R Z5318 u20 20) u102 102),Z2158,Z2158⟩,⟨Z2946,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2946,Z2946⟩⟩,⟨⟨Z569,Z4184,Z6855,Z569⟩,⟨Z1408,Z5000,Z7825,Z1408⟩,⟨(R Z2266 u60 60),(R (R Z5451 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3261,Z6020,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,Z6256,(R u1 Z38 1)⟩,⟨(R Z906 u20 20),(R (R Z4412 u60 60) u124 124),Z7252,(R Z906 u20 20)⟩,⟨(R u29 Z1567 29),(R Z5122 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R (R Z5595 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z255,Z3733,Z6496,Z255⟩,⟨Z1095,(R (R (R Z4610 u60 60) u102 102) u124 124),Z7598,Z1095⟩,⟨(R Z1817 u103 103),(R Z5217 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z5717 u102 102) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z498,Z4063,Z6681,Z498⟩,⟨Z1315,Z4925,Z7718,Z1315⟩,⟨Z2182,(R Z5357 u20 20),Z2182,Z2182⟩,⟨Z2999,Z5842,Z2999,Z2999⟩⟩,⟨⟨Z585,(R Z4223 u103 103),Z6948,Z585⟩,⟨Z1442,(R Z5023 u102 102),Z7850,Z1442⟩,⟨(R u45 Z2312 45),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3323,Z6066,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,Z6366,(R u65 Z70 65)⟩,⟨Z933,Z4470,Z7356,Z933⟩,⟨(R u16 Z1623 16),Z5141,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2529 49),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3769,Z6543,Z300⟩,⟨Z1140,Z4652,Z7631,Z1140⟩,⟨Z1931,(R Z5260 u103 103),Z1931,Z1931⟩,⟨(R Z2785 u102 102),Z5736,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z519,Z4096,Z6761,Z519⟩,⟨Z1347,Z4955,Z7750,Z1347⟩,⟨Z2210,(R (R (R Z5385 u20 20) u102 102) u112 112),Z2210,Z2210⟩,⟨Z3051,Z5935,Z3051,Z3051⟩⟩,⟨⟨Z618,(R Z4261 u20 20),Z7003,Z618⟩,⟨(R u29 Z1477 29),Z5046,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R Z5507 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3373,Z6106,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z6414,(R u65 Z117 65)⟩,⟨Z981,(R Z4524 u103 103),(R Z7509 u88 88),Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5165 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R Z5658 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3830,Z6573,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1170,(R Z4702 u112 112),(R Z7658 u88 88),Z1170⟩,⟨Z2083,(R (R (R Z5289 u60 60) u103 103) u124 124),Z2083,Z2083⟩,⟨(R u120 Z2871 120),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z550,Z4138,Z6832,Z550⟩,⟨Z1374,Z4979,Z7781,Z1374⟩,⟨Z2237,Z5424,Z2237,Z2237⟩,⟨Z3205,(R Z5984 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R Z720 u80 80),Z4328,(R Z7117 u88 88),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5073 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),(R Z5537 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3454,Z6149,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z6210,(R u65 Z25 65)⟩,⟨(R u16 Z793 16),(R Z4382 u100 100),Z7212,(R u16 Z793 16)⟩,⟨(R u93 Z1534 93),(R Z5107 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),(R (R Z5574 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3706,(R Z6470 u88 88),(R u72 Z179 72)⟩,⟨Z1039,(R (R (R Z4579 u60 60) u100 100) u124 124),Z7565,Z1039⟩,⟨Z1770,(R Z5193 u20 20),Z1770,Z1770⟩,⟨(R (R Z2649 u56 56) u60 60),Z5696,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z475,Z3883,Z6654,Z475⟩,⟨(R u29 Z1255 29),(R Z4911 u100 100),Z7694,(R u29 Z1255 29)⟩,⟨Z2162,(R Z5326 u20 20),Z2162,Z2162⟩,⟨Z2978,(R Z5822 u103 103),Z2978,Z2978⟩⟩,⟨⟨Z573,(R Z4192 u20 20),Z6866,Z573⟩,⟨Z1412,(R Z5004 u103 103),Z7830,Z1412⟩,⟨(R (R Z2291 u112 112) u124 124),Z5457,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3268,Z6028,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,Z6272,(R u1 Z42 1)⟩,⟨Z921,Z4418,Z7272,Z921⟩,⟨(R u93 Z1581 93),(R Z5128 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z5603 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3739,Z6512,Z267⟩,⟨Z1108,(R Z4616 u102 102),Z7612,Z1108⟩,⟨Z1826,(R (R Z5232 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2734,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2734,Z2734⟩⟩,⟨⟨Z502,Z4068,Z6688,Z502⟩,⟨Z1323,Z4930,Z7729,Z1323⟩,⟨Z2186,(R (R Z5364 u20 20) u102 102),Z2186,Z2186⟩,⟨Z3019,Z5852,Z3019,Z3019⟩⟩,⟨⟨Z599,(R Z4236 u112 112),(R Z6975 u88 88),Z599⟩,⟨Z1450,(R Z5029 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R Z5482 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z6078,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,Z6378,(R u1 Z89 1)⟩,⟨(R Z958 u20 20),(R Z4479 u102 102),Z7364,(R Z958 u20 20)⟩,⟨Z1628,Z5146,Z1628,Z1628⟩,⟨(R u113 Z2549 113),(R Z5638 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3795,Z6550,(R Z322 u8 8)⟩,⟨(R Z1145 u88 88),(R (R Z4663 u60 60) u124 124),(R Z7638 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1947 u40 40),(R (R Z5265 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2804,Z5741,Z2804,Z2804⟩⟩,⟨⟨Z533,(R (R Z4111 u60 60) u124 124),Z6803,Z533⟩,⟨Z1353,Z4959,Z7754,Z1353⟩,⟨Z2214,(R (R (R Z5400 u20 20) u60 60) u124 124),Z2214,Z2214⟩,⟨(R u109 (R u93 Z3141 93) 109),Z5956,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4278 u20 20) u102 102),Z7016,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5055 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),(R (R Z5518 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,Z6120,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z6428,(R u65 Z127 65)⟩,⟨Z985,(R Z4534 u112 112),Z7517,Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5171 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R Z5666 u100 100),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,Z6580,(R u1 Z408 1)⟩,⟨Z1190,(R (R Z4721 u60 60) u124 124),(R Z7669 u88 88),Z1190⟩,⟨(R u109 Z2115 109),(R (R Z5300 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z5788 u100 100),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z556,(R Z4150 u100 100),Z6841,Z556⟩,⟨Z1382,Z4984,Z7786,Z1382⟩,⟨Z2241,(R Z5433 u100 100),Z2241,Z2241⟩,⟨Z3209,Z5992,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z729 16),(R Z4335 u102 102),Z7132,(R u16 Z729 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5085 u20 20) u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),(R (R Z5543 u100 100) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3460,Z6156,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3469,Z6178,(R u1 Z8 1)⟩,⟨(R Z773 u80 80),Z4347,Z7144,(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5093 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z141,Z3651,Z6440,Z141⟩,⟨Z1019,(R (R Z4544 u60 60) u124 124),Z7532,Z1019⟩,⟨Z1733,Z5177,Z1733,Z1733⟩,⟨(R u113 Z2602 113),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z6592,(R u65 Z441 65)⟩,⟨(R Z1197 u88 88),(R (R Z4727 u60 60) u124 124),(R Z7679 u88 88),(R Z1197 u88 88)⟩,⟨Z2138,(R Z5306 u112 112),Z2138,Z2138⟩,⟨(R u49 Z2895 49),(R Z5801 u102 102),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z561,Z4168,Z6847,Z561⟩,⟨Z1391,Z4990,Z7794,Z1391⟩,⟨Z2247,Z5441,Z2247,Z2247⟩,⟨Z3234,Z6004,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z6232,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4388 u102 102),(R Z7237 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5115,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z5580 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3715,(R Z6480 u88 88),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R (R Z4591 u102 102) u103 103),Z7581,(R u93 Z1070 93)⟩,⟨Z1789,(R Z5202 u20 20),Z1789,Z1789⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z5706 u60 60) u124 124),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z486,(R Z3935 u100 100),Z6664,Z486⟩,⟨(R u93 Z1292 93),(R Z4916 u112 112),Z7704,(R u93 Z1292 93)⟩,⟨Z2174,(R Z5339 u20 20),Z2174,Z2174⟩,⟨Z2992,(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),Z2992,Z2992⟩⟩,⟨⟨(R u16 Z578 16),Z4210,Z6873,(R u16 Z578 16)⟩,⟨Z1425,Z5010,Z7839,Z1425⟩,⟨(R u45 Z2298 45),(R (R Z5464 u100 100) u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u120 Z3299 120),Z6048,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,Z6288,(R u65 Z63 65)⟩,⟨Z926,(R Z4439 u103 103),Z7285,Z926⟩,⟨(R u93 Z1592 93),(R Z5133 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R Z5616 u100 100),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z276 72),Z3760,Z6530,(R u72 Z276 72)⟩,⟨Z1119,(R (R (R Z4639 u60 60) u103 103) u124 124),Z7617,Z1119⟩,⟨Z1834,(R (R Z5244 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u120 Z2762 120),(R (R Z5727 u103 103) u112 112),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z508,Z4080,Z6708,Z508⟩,⟨Z1332,Z4936,Z7736,Z1332⟩,⟨Z2197,(R (R (R Z5374 u20 20) u100 100) u103 103),Z2197,Z2197⟩,⟨Z3043,Z5862,Z3043,Z3043⟩⟩,⟨⟨Z607,Z4247,Z6992,Z607⟩,⟨(R Z1462 u124 124),(R Z5037 u112 112),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),Z5493,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,Z6088,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z6388,(R u1 Z100 1)⟩,⟨Z968,(R (R Z4503 u60 60) u124 124),Z7383,Z968⟩,⟨(R Z1655 u80 80),(R Z5156 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),(R (R Z5650 u60 60) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3811,Z6559,(R u72 Z331 72)⟩,⟨Z1153,(R (R Z4682 u60 60) u124 124),(R Z7646 u88 88),Z1153⟩,⟨Z1994,(R (R Z5280 u102 102) u112 112),Z1994,Z1994⟩,⟨(R u120 Z2818 120),(R (R Z5750 u60 60) u124 124),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z542,Z4124,(R Z6820 u88 88),Z542⟩,⟨Z1358,Z4965,Z7765,Z1358⟩,⟨Z2224,(R (R (R Z5415 u20 20) u60 60) u124 124),Z2224,Z2224⟩,⟨Z3169,Z5966,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z682 16),Z4315,Z7028,(R u16 Z682 16)⟩,⟨(R u93 Z1491 93),Z5062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R (R Z5529 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3413,Z6132,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z6188 u88 88),(R u1 Z18 1)⟩,⟨(R u16 Z780 16),(R (R Z4358 u60 60) u124 124),Z7157,(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),(R Z5097 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z5560 u103 103),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩⟩,⟨⟨(R Z165 u20 20),Z3675,(R Z6450 u88 88),(R Z165 u20 20)⟩,⟨Z1029,Z4549,Z7546,Z1029⟩,⟨Z1737,Z5182,Z1737,Z1737⟩,⟨(R u113 Z2612 113),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3876,Z6632,Z459⟩,⟨Z1203,Z4904,(R Z7685 u88 88),Z1203⟩,⟨Z2152,(R Z5313 u20 20),Z2152,Z2152⟩,⟨(R u113 Z2933 113),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,(R (R Z4179 u60 60) u124 124),Z6852,Z565⟩,⟨Z1402,Z4996,Z7819,Z1402⟩,⟨Z2255,Z5447,Z2255,Z2255⟩,⟨Z3258,Z6012,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R Z6248 u88 88),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4403 u112 112),Z7248,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5119 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z5589 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3721,(R Z6488 u88 88),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R Z4599 u102 102),Z7592,(R u93 Z1083 93)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5211,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2682 49),(R (R Z5712 u100 100) u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z492,Z4055,Z6676,Z492⟩,⟨Z1307,Z4922,Z7715,Z1307⟩,⟨Z2178,(R (R (R Z5349 u20 20) u60 60) u124 124),Z2178,Z2178⟩,⟨(R Z2996 u124 124),(R (R (R Z5836 u60 60) u103 103) u124 124),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4216 u100 100),Z6883,(R u16 Z582 16)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5020 u100 100),Z7847,(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2303 45),(R (R Z5473 u102 102) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,Z6058,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R Z6356 u88 88),(R u65 Z67 65)⟩,⟨Z930,(R (R Z4459 u60 60) u124 124),Z7346,Z930⟩,⟨Z1604,(R Z5138 u100 100),Z1604,Z1604⟩,⟨(R u49 Z2526 49),(R Z5623 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3764,Z6536,(R u72 Z287 72)⟩,⟨Z1131,(R Z4647 u103 103),Z7626,Z1131⟩,⟨(R u45 Z1886 45),(R (R Z5255 u60 60) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2773 120),Z5732,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z513,(R Z4091 u103 103),Z6748,Z513⟩,⟨Z1342,Z4952,Z7740,Z1342⟩,⟨Z2204,(R (R Z5380 u20 20) u100 100),Z2204,Z2204⟩,⟨(R Z3048 u124 124),(R (R Z5872 u60 60) u124 124),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4256 u20 20),Z6998,(R Z614 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5042 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,Z6099,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z6404 u88 88),(R u1 Z104 1)⟩,⟨Z972,(R Z4519 u102 102),Z7397,Z972⟩,⟨Z1659,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2558 113),(R Z5655 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3821,Z6565,(R Z352 u103 103)⟩,⟨Z1158,(R (R (R Z4698 u60 60) u112 112) u124 124),(R Z7653 u88 88),Z1158⟩,⟨(R Z2001 u40 40),(R Z5285 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 Z2867 120),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z546,Z4132,(R Z6828 u88 88),Z546⟩,⟨Z1368,Z4973,Z7778,Z1368⟩,⟨Z2232,Z5420,Z2232,Z2232⟩,⟨Z3183,Z5978,Z3183,Z3183⟩⟩,⟨⟨Z696,Z4323,Z7100,Z696⟩,⟨(R u93 Z1495 93),(R Z5068 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),(R Z5534 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3427,Z6144,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z6198,(R u65 Z22 65)⟩,⟨(R u16 Z787 16),Z4367,Z7169,(R u16 Z787 16)⟩,⟨(R u93 Z1531 93),Z5103,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2454 16),(R (R Z5569 u60 60) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u72 Z173 72),Z3683,(R Z6460 u88 88),(R u72 Z173 72)⟩,⟨(R Z1036 u88 88),(R Z4564 u100 100),Z7552,(R Z1036 u88 88)⟩,⟨(R Z1762 u100 100),(R (R Z5190 u60 60) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2616 113),Z5692,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z466,Z3880,Z6644,Z466⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4908,Z7690,(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2159,(R Z5321 u20 20),Z2159,Z2159⟩,⟨Z2965,(R Z5816 u102 102),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z570 16),Z4187,Z6863,(R u16 Z570 16)⟩,⟨Z1409,Z5001,Z7826,Z1409⟩,⟨Z2272,Z5453,Z2272,Z2272⟩,⟨Z3263,Z6022,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,Z6258,(R u1 Z39 1)⟩,⟨(R Z907 u20 20),Z4415,Z7258,(R Z907 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z5599 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z256,Z3735,Z6498,Z256⟩,⟨Z1096,(R (R (R Z4611 u60 60) u102 102) u124 124),Z7599,Z1096⟩,⟨Z1820,(R (R Z5219 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2719 113),(R Z5718 u102 102),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z4064,Z6682,Z499⟩,⟨Z1316,Z4926,Z7724,Z1316⟩,⟨Z2183,(R (R Z5358 u20 20) u112 112),Z2183,Z2183⟩,⟨Z3011,(R (R (R Z5844 u60 60) u112 112) u124 124),Z3011,Z3011⟩⟩,⟨⟨Z593,Z4227,Z6952,Z593⟩,⟨Z1444,(R (R (R Z5026 u60 60) u102 102) u124 124),Z7851,Z1444⟩,⟨(R u109 Z2313 109),(R Z5479 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3324,Z6068,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,Z6368,(R u65 Z71 65)⟩,⟨Z934,Z4472,Z7357,Z934⟩,⟨Z1624,Z5142,Z1624,Z1624⟩,⟨(R u49 Z2530 49),(R Z5630 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3774,Z6544,Z314⟩,⟨(R Z1142 u88 88),(R Z4655 u112 112),(R Z7633 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z5261,Z1943,Z1943⟩,⟨Z2787,Z5737,Z2787,Z2787⟩⟩,⟨⟨Z522,(R Z4102 u112 112),Z6772,Z522⟩,⟨Z1348,(R Z4956 u100 100),Z7751,Z1348⟩,⟨Z2211,(R (R (R Z5392 u20 20) u103 103) u112 112),Z2211,Z2211⟩,⟨Z3105,Z5939,Z3105,Z3105⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4272 u20 20),Z7004,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R (R (R Z5048 u60 60) u112 112) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z5508,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,Z6114,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z6416,(R u65 Z118 65)⟩,⟨Z982,Z4527,(R Z7511 u88 88),Z982⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5166 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z5660 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3843,Z6574,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1172,(R Z4703 u112 112),(R Z7659 u88 88),Z1172⟩,⟨(R u45 Z2084 45),(R Z5291 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z551,Z4144,Z6833,Z551⟩,⟨Z1377,Z4980,Z7782,Z1377⟩,⟨Z2238,Z5425,Z2238,Z2238⟩,⟨Z3206,Z5986,Z3206,Z3206⟩⟩,⟨⟨(R Z721 u80 80),(R Z4330 u100 100),Z7128,(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5074 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),(R (R Z5539 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3455,Z6150,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z6212,(R u65 Z26 65)⟩,⟨(R u16 Z796 16),(R Z4384 u100 100),Z7214,(R u16 Z796 16)⟩,⟨(R u93 Z1535 93),Z5108,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),Z5575,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z181,Z3707,(R Z6472 u88 88),Z181⟩,⟨(R Z1040 u88 88),(R (R (R Z4580 u60 60) u100 100) u124 124),Z7566,(R Z1040 u88 88)⟩,⟨Z1771,(R Z5194 u20 20),Z1771,Z1771⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5697,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z478,Z3884,Z6656,Z478⟩,⟨(R u29 Z1261 29),(R Z4912 u102 102),Z7696,(R u29 Z1261 29)⟩,⟨Z2165,(R Z5328 u20 20),Z2165,Z2165⟩,⟨Z2979,(R (R Z5823 u103 103) u112 112),Z2979,Z2979⟩⟩,⟨⟨Z574,Z4194,Z6867,Z574⟩,⟨Z1413,Z5005,Z7831,Z1413⟩,⟨(R (R Z2292 u100 100) u124 124),Z5458,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3274,Z6030,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,Z6274,(R u1 Z43 1)⟩,⟨Z922,Z4419,Z7275,Z922⟩,⟨(R u93 Z1582 93),(R Z5129 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),(R (R Z5605 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3741,Z6514,(R Z268 u8 8)⟩,⟨Z1111,(R Z4619 u102 102),Z7613,Z1111⟩,⟨Z1827,Z5236,Z1827,Z1827⟩,⟨Z2742,(R Z5723 u102 102),Z2742,Z2742⟩⟩,⟨⟨Z503,Z4070,Z6696,Z503⟩,⟨Z1327,Z4931,Z7731,Z1327⟩,⟨Z2187,(R (R Z5368 u20 20) u112 112),Z2187,Z2187⟩,⟨(R Z3023 u60 60),(R (R (R Z5854 u60 60) u112 112) u124 124),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z600,(R (R Z4242 u60 60) u124 124),(R Z6979 u88 88),Z600⟩,⟨Z1451,(R Z5030 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R (R Z5483 u103 103) u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,Z6080,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,Z6380,(R u1 Z90 1)⟩,⟨(R Z959 u20 20),(R Z4483 u103 103),Z7365,(R Z959 u20 20)⟩,⟨Z1639,Z5147,Z1639,Z1639⟩,⟨(R u113 Z2550 113),(R (R Z5640 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3797,Z6552,(R Z323 u8 8)⟩,⟨Z1146,(R (R Z4664 u60 60) u124 124),(R Z7640 u88 88),Z1146⟩,⟨(R Z1948 u40 40),Z5266,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2807,Z5742,Z2807,Z2807⟩⟩,⟨⟨Z534,(R (R Z4112 u60 60) u124 124),Z6805,Z534⟩,⟨Z1354,Z4960,Z7755,Z1354⟩,⟨Z2215,(R (R (R Z5405 u20 20) u60 60) u124 124),Z2215,Z2215⟩,⟨(R u109 (R u93 Z3147 93) 109),Z5958,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4302 u20 20) u60 60) u124 124),Z7017,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5056,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z5521,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3384,(R Z6122 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z6430,(R u65 Z128 65)⟩,⟨Z986,(R Z4535 u112 112),Z7522,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5172,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3855,Z6582,(R u1 Z420 1)⟩,⟨Z1192,(R (R Z4722 u60 60) u124 124),(R Z7671 u88 88),Z1192⟩,⟨(R u109 Z2116 109),Z5301,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z5790 u102 102) u103 103),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z557,(R Z4152 u100 100),Z6842,Z557⟩,⟨Z1383,Z4985,Z7789,Z1383⟩,⟨Z2242,(R Z5434 u102 102),Z2242,Z2242⟩,⟨Z3211,Z5994,Z3211,Z3211⟩⟩,⟨⟨Z750,(R Z4336 u102 102),Z7138,Z750⟩,⟨(R u29 Z1503 29),Z5088,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3462,Z6164,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3471,Z6182,(R u1 Z9 1)⟩,⟨(R Z774 u80 80),(R Z4350 u112 112),Z7152,(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5094 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R Z5557 u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3671,Z6444,(R (R Z162 u8 8) u20 20)⟩,⟨Z1023,Z4546,Z7533,Z1023⟩,⟨Z1734,(R Z5178 u112 112),Z1734,Z1734⟩,⟨(R u113 Z2603 113),(R Z5678 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,Z6596,(R u65 Z446 65)⟩,⟨(R Z1198 u88 88),(R (R Z4728 u60 60) u124 124),(R Z7680 u88 88),(R Z1198 u88 88)⟩,⟨Z2139,(R (R Z5310 u60 60) u124 124),Z2139,Z2139⟩,⟨(R u49 Z2901 49),(R (R Z5802 u102 102) u112 112),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z562,(R Z4171 u112 112),Z6849,Z562⟩,⟨Z1394,Z4991,Z7795,Z1394⟩,⟨Z2249,Z5442,Z2249,Z2249⟩,⟨Z3235,Z6006,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z6238,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4392 u103 103),Z7238,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5116,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R (R Z5584 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z6482 u88 88),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R (R Z4592 u102 102) u103 103),Z7588,(R u93 Z1076 93)⟩,⟨Z1791,(R (R Z5203 u20 20) u112 112),Z1791,Z1791⟩,⟨(R u120 Z2661 120),(R (R Z5708 u100 100) u102 102),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z488,Z4050,Z6668,Z488⟩,⟨(R u93 Z1293 93),(R (R Z4918 u60 60) u124 124),Z7712,(R u93 Z1293 93)⟩,⟨Z2175,(R (R Z5342 u20 20) u100 100),Z2175,Z2175⟩,⟨(R Z2993 u124 124),(R (R Z5830 u103 103) u112 112),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z579,Z4211,Z6876,Z579⟩,⟨(R (R Z1435 u20 20) u60 60),Z5011,Z7842,(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),(R Z5466 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u120 Z3305 120),Z6050,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,Z6292,(R u65 Z64 65)⟩,⟨Z927,(R Z4450 u112 112),Z7286,Z927⟩,⟨(R u93 Z1593 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R Z5618 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3761,Z6532,Z281⟩,⟨Z1120,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7618,Z1120⟩,⟨Z1838,Z5246,Z1838,Z1838⟩,⟨(R u120 Z2764 120),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z509,(R Z4082 u100 100),Z6709,Z509⟩,⟨Z1335,(R Z4937 u20 20),Z7737,Z1335⟩,⟨Z2198,(R (R Z5376 u20 20) u100 100),Z2198,Z2198⟩,⟨Z3044,(R (R (R Z5866 u60 60) u112 112) u124 124),Z3044,Z3044⟩⟩,⟨⟨Z611,Z4248,Z6994,Z611⟩,⟨(R Z1463 u124 124),(R (R Z5039 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2322 109),(R Z5494 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z6090,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z6398,(R u1 Z101 1)⟩,⟨Z969,(R (R Z4504 u60 60) u124 124),Z7387,Z969⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5158 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z5651 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3813,Z6560,(R u72 Z332 72)⟩,⟨Z1154,(R (R Z4683 u60 60) u124 124),(R Z7647 u88 88),Z1154⟩,⟨Z1996,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1996,Z1996⟩,⟨(R u120 Z2820 120),(R (R Z5751 u60 60) u124 124),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z543,(R Z4126 u20 20),(R Z6822 u88 88),Z543⟩,⟨Z1359,Z4968,Z7767,Z1359⟩,⟨Z2225,(R (R (R Z5416 u20 20) u60 60) u124 124),Z2225,Z2225⟩,⟨Z3180,Z5968,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z684 16),Z4316,Z7029,(R u16 Z684 16)⟩,⟨(R u93 Z1492 93),(R Z5064 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z5531,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3417,Z6134,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z6193,(R u65 Z19 65)⟩,⟨(R u16 Z781 16),(R (R Z4359 u60 60) u124 124),Z7158,(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2442 16),(R (R Z5561 u103 103) u112 112),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3677,(R Z6454 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨Z1030,Z4551,Z7547,Z1030⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5184 u60 60) u112 112) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2613 113),(R Z5688 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z460,Z3877,Z6634,Z460⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4905 u20 20),(R Z7686 u88 88),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2156,(R Z5316 u20 20),Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R (R Z5810 u102 102) u112 112),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4180 u60 60) u124 124),Z6853,(R u16 Z566 16)⟩,⟨Z1406,(R Z4997 u112 112),Z7822,Z1406⟩,⟨Z2257,Z5448,Z2257,Z2257⟩,⟨Z3259,Z6014,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z6252,(R u1 Z36 1)⟩,⟨Z883,(R (R Z4410 u60 60) u124 124),Z7250,Z883⟩,⟨(R u29 Z1565 29),Z5120,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z5590 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3722,(R Z6492 u88 88),Z244⟩,⟨(R u93 Z1088 93),(R (R Z4603 u102 102) u112 112),Z7594,(R u93 Z1088 93)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5213 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,Z4056,Z6678,Z496⟩,⟨Z1309,Z4923,Z7716,Z1309⟩,⟨Z2180,(R Z5352 u20 20),Z2180,Z2180⟩,⟨Z2997,(R (R Z5840 u60 60) u124 124),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z583 16),(R Z4219 u102 102),Z6912,(R u16 Z583 16)⟩,⟨Z1440,(R (R Z5021 u102 102) u103 103),Z7848,Z1440⟩,⟨(R u45 Z2306 45),(R Z5474 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3319,Z6062,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,Z6358,(R u65 Z68 65)⟩,⟨Z931,(R (R Z4460 u60 60) u124 124),Z7353,Z931⟩,⟨Z1606,(R Z5139 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R Z5624 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3765,Z6541,Z290⟩,⟨Z1138,(R Z4648 u103 103),Z7629,Z1138⟩,⟨(R u109 Z1917 109),Z5256,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2775 120),(R Z5733 u112 112),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z517,Z4094,Z6753,Z517⟩,⟨Z1344,Z4953,Z7748,Z1344⟩,⟨Z2205,(R (R Z5381 u20 20) u100 100),Z2205,Z2205⟩,⟨(R Z3049 u124 124),Z5886,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4258 u20 20),Z7000,(R Z616 u80 80)⟩,⟨(R u29 Z1472 29),(R (R Z5044 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),(R Z5502 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,Z6100,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z6410,(R u65 Z115 65)⟩,⟨Z979,(R Z4520 u102 102),Z7494,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,Z5656,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z380 72),Z3823,Z6566,(R u72 Z380 72)⟩,⟨Z1160,(R (R (R Z4699 u60 60) u112 112) u124 124),(R Z7654 u88 88),Z1160⟩,⟨(R Z2002 u40 40),(R Z5286 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u120 Z2868 120),(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z547,Z4134,Z6829,Z547⟩,⟨Z1369,(R (R Z4976 u60 60) u124 124),Z7779,Z1369⟩,⟨Z2235,(R Z5422 u102 102),Z2235,Z2235⟩,⟨Z3195,Z5980,Z3195,Z3195⟩⟩,⟨⟨(R Z718 u80 80),Z4326,Z7106,(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2381 u102 102) u112 112),Z5535,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3451,Z6146,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z6200,(R u65 Z23 65)⟩,⟨(R u16 Z789 16),Z4371,Z7181,(R u16 Z789 16)⟩,⟨(R u93 Z1532 93),Z5104,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u40 40),Z5570,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z175,Z3684,(R Z6466 u88 88),Z175⟩,⟨(R Z1037 u88 88),(R Z4568 u100 100),Z7558,(R Z1037 u88 88)⟩,⟨(R Z1763 u102 102),(R (R Z5191 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2617 113),(R Z5693 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3881,Z6648,Z471⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4909,Z7691,(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2160,(R (R Z5322 u20 20) u112 112),Z2160,Z2160⟩,⟨(R Z2967 u60 60),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4188,Z6864,(R u16 Z571 16)⟩,⟨Z1410,(R Z5002 u100 100),Z7828,Z1410⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5455 u102 102),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3264,Z6024,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,Z6260,(R u1 Z40 1)⟩,⟨Z908,Z4416,Z7259,Z908⟩,⟨(R u29 Z1569 29),Z5126,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R Z5600 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z257,Z3737,Z6500,Z257⟩,⟨Z1101,(R (R (R Z4612 u60 60) u102 102) u124 124),Z7600,Z1101⟩,⟨Z1821,(R Z5227 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R Z5719 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z4066,Z6683,Z500⟩,⟨Z1321,(R Z4928 u102 102),Z7725,Z1321⟩,⟨Z2184,(R (R (R Z5360 u20 20) u60 60) u124 124),Z2184,Z2184⟩,⟨Z3015,(R (R Z5850 u60 60) u124 124),Z3015,Z3015⟩⟩,⟨⟨Z594,(R Z4234 u112 112),Z6956,Z594⟩,⟨Z1445,(R Z5027 u102 102),Z7852,Z1445⟩,⟨(R u109 Z2314 109),(R Z5480 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,Z6074,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3585,Z6374,Z87⟩,⟨Z936,(R Z4474 u100 100),Z7359,Z936⟩,⟨(R u16 Z1625 16),(R Z5143 u112 112),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2531 49),(R Z5633 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z320,Z3793,Z6546,Z320⟩,⟨(R Z1143 u88 88),(R Z4656 u112 112),(R Z7634 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1945 u40 40),Z5262,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2801,(R Z5738 u112 112),Z2801,Z2801⟩⟩,⟨⟨Z528,(R Z4104 u112 112),Z6778,Z528⟩,⟨Z1349,(R Z4957 u102 102),Z7752,Z1349⟩,⟨Z2212,(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),Z2212,Z2212⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5942,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4274 u20 20) u100 100),Z7007,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5050 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z5512 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3376,Z6116,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z6424,(R u65 Z125 65)⟩,⟨Z983,Z4532,Z7512,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5167 u103 103) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z5661,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3847,Z6576,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1174,(R Z4704 u112 112),(R Z7667 u88 88),Z1174⟩,⟨Z2107,(R (R Z5295 u60 60) u124 124),Z2107,Z2107⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R (R Z5786 u60 60) u100 100) u124 124),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z554,Z4147,Z6838,Z554⟩,⟨Z1380,(R Z4982 u102 102),Z7783,Z1380⟩,⟨Z2239,(R Z5426 u112 112),Z2239,Z2239⟩,⟨Z3207,Z5988,Z3207,Z3207⟩⟩,⟨⟨Z722,(R Z4332 u100 100),Z7130,Z722⟩,⟨Z1500,(R Z5077 u20 20),Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z5540,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3456,Z6152,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z6214,(R u65 Z27 65)⟩,⟨(R u16 (R Z801 u8 8) 16),(R Z4385 u102 102),Z7224,(R u16 (R Z801 u8 8) 16)⟩,⟨(R u93 Z1536 93),Z5109,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2498 49),Z5576,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3708,(R Z6474 u88 88),(R u72 Z184 72)⟩,⟨(R Z1041 u88 88),(R Z4583 u100 100),(R Z7571 u88 88),(R Z1041 u88 88)⟩,⟨Z1772,(R Z5197 u20 20),Z1772,Z1772⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (R Z5699 u60 60) u112 112) u124 124),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z480,Z3885,Z6658,Z480⟩,⟨(R u93 Z1281 93),(R Z4913 u103 103),Z7698,(R u93 Z1281 93)⟩,⟨Z2166,(R (R Z5330 u20 20) u100 100),Z2166,Z2166⟩,⟨Z2989,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2989,Z2989⟩⟩,⟨⟨Z575,Z4195,Z6868,Z575⟩,⟨Z1414,Z5006,Z7832,Z1414⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z5459 u112 112),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3280,Z6034,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z6276,(R u1 Z44 1)⟩,⟨Z923,Z4427,Z7278,Z923⟩,⟨(R u93 Z1583 93),(R Z5130 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z5607,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3756,Z6521,(R Z269 u8 8)⟩,⟨Z1114,(R Z4623 u103 103),Z7614,Z1114⟩,⟨Z1828,(R Z5238 u102 102),Z1828,Z1828⟩,⟨Z2754,(R Z5724 u102 102),Z2754,Z2754⟩⟩,⟨⟨Z504,Z4074,Z6700,Z504⟩,⟨Z1328,(R Z4932 u112 112),Z7732,Z1328⟩,⟨Z2188,(R (R (R Z5370 u20 20) u60 60) u124 124),Z2188,Z2188⟩,⟨Z3037,(R Z5856 u112 112),Z3037,Z3037⟩⟩,⟨⟨Z601,(R (R Z4243 u60 60) u124 124),(R Z6981 u88 88),Z601⟩,⟨Z1453,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2318 109),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,Z6082,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,Z6382,(R u1 Z91 1)⟩,⟨(R Z960 u20 20),Z4487,Z7377,(R Z960 u20 20)⟩,⟨Z1645,(R Z5150 u100 100),Z1645,Z1645⟩,⟨(R u113 Z2551 113),Z5642,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3799,Z6554,(R Z325 u8 8)⟩,⟨(R Z1147 u88 88),Z4667,(R Z7641 u88 88),(R Z1147 u88 88)⟩,⟨Z1949,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1949,Z1949⟩,⟨(R Z2810 u56 56),(R (R (R Z5744 u60 60) u112 112) u124 124),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z536,Z4114,Z6811,Z536⟩,⟨Z1355,(R Z4961 u112 112),Z7758,Z1355⟩,⟨Z2217,(R (R (R (R Z5409 u20 20) u60 60) u112 112) u124 124),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3150 93) 109),Z5960,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4304 u20 20) u60 60) u124 124),Z7020,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R Z5057 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R Z5524 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3385,(R Z6124 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z6432,(R u65 Z129 65)⟩,⟨Z988,(R Z4536 u112 112),Z7524,Z988⟩,⟨Z1712,(R Z5173 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R Z5671 u100 100),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3857,Z6584,(R u1 Z421 1)⟩,⟨Z1193,(R (R Z4723 u60 60) u124 124),(R Z7672 u88 88),Z1193⟩,⟨(R u109 Z2122 109),Z5302,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z558,(R Z4156 u102 102),Z6843,Z558⟩,⟨Z1386,(R Z4986 u112 112),Z7790,Z1386⟩,⟨Z2243,Z5437,Z2243,Z2243⟩,⟨Z3216,Z5996,Z3216,Z3216⟩⟩,⟨⟨Z767,(R Z4339 u103 103),Z7139,Z767⟩,⟨(R u29 Z1504 29),Z5089,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),(R Z5550 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3464,Z6165,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38900 ok38900)
