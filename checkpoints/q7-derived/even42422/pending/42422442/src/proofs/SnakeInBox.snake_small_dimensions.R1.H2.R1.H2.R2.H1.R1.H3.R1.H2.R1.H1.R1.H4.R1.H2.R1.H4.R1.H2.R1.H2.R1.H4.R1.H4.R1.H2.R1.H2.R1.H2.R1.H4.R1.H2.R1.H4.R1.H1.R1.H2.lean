import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s26660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 1302683) (lf 756690509505986584) (lf 1302683) (lf 1302683)) (node (lf 48933166948361) (lf 1098963530625744908) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 135256305746036) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205143286557491204) (lf 1008913529116033048) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127005875364007) (lf 7895918118056491204636) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 882796796832153638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662515)) (node (node (lf 1215988393071165446) (lf 112161730093132) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 64325255864341) (lf 8264952079822667284510) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 101164197019656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 30238650343447) (lf 918817896531591192) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295240175770) (lf 963869287981432884) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843423) (lf 135249863294996) (lf 1843423) (lf 1843423)) (lf 3408193))) (node (node (node (lf 1335443) (lf 89620802043934) (lf 1335443) (lf 1335443)) (node (lf 1288081172555022350) (lf 7895918115857467949080) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 119311039013061) (lf 10403086356) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 7969876236634862157862) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111941) (lf 918820090991370268) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160329) (lf 1008900885000749084) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071978771065159822) (lf 972885277557686299) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16443547829)) (node (node (lf 96217938911367) (lf 112163273687116) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 98967724818484) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 936856483759947784) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 118207768879239) (lf 810734804009386014) (lf 118207768879239) (lf 118207768879239)) (node (lf 1597507) (lf 7896026217641687826484) (lf 1597507) (lf 1597507)) (node (lf 141302345474265) (lf 1153052356557783062) (lf 141302345474265) (lf 141302345474265)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 109964250185800) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 1008900884732313624) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 114359612391446) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1153040264211398712) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 900827138461597726) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 8264961085922410414108) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 118761215713368) (lf 14430134419) (lf 14430134419)) (lf 17249001705)) (node (node (lf 10134659219) (lf 963877534855512118) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 123156577386580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 1153055654153191432) (lf 1827037) (lf 1827037)) (lf 3440925)) (node (node (lf 13745439023113) (lf 109962706681928) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115943859833552900) (lf 698136016694919176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 118759604551736) (lf 1990885) (lf 1990885)) (lf 3359067))) (node (node (node (lf 4764852231) (lf 94568200822808) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 7896026202248525037592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724082885) (lf 15570526312) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 1153040265150922822) (lf 15906480301) (lf 15906480301))) (node (node (lf 95117487743109) (lf 112161461657676) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 819749700785061918) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 1108016360619688046) (lf 65426781003799) (lf 65426781003799)) (lf 1153056760913526968)) (node (node (lf 83418980840614172431630340) (lf 1008918473160097859) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 918834391085056054) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 7969732108252646506510) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 119307280507017) (lf 963869285968166964) (lf 119307280507017) (lf 119307280507017)) (node (lf 13490512007) (lf 1107970729612066824) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 135253218738246) (lf 7047258149) (lf 7047258149)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 7379400274593406222360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12101460469257547055112) (lf 738675560569667598) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986815079) (lf 7969822192339821985828) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188989885655097348) (lf 94568940011548) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8486285992611741450374) (lf 810740302372831260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730823) (lf 1044926383417786406) (lf 16040730823) (lf 16040730823)) (lf 2007157)) (node (node (lf 87420906365067) (lf 117660831809622) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 8264961087021922041886) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 118756383326216) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 47830836371475) (lf 711654512695427100) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074909) (lf 100067235758134) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 13959872534) (lf 1826975) (lf 1826975)) (lf 3547567))) (node (node (node (lf 872488965) (lf 11544060048) (lf 872488965) (lf 872488965)) (node (lf 999886538786652302) (lf 810740302104395800) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 119310502109321) (lf 891797948303196180) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 9076770953051996094502) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261243017) (lf 107212853379100) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 95667981287452) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15101206733) (lf 1071964473856475204) (lf 15101206733) (lf 15101206733)) (lf 7986667575)) (node (node (lf 6420178585566483398790) (lf 123156980039747) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633258007) (lf 123156980629600) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384921) (lf 7969885227341442498568) (lf 14564384921) (lf 14564384921)) (lf 3244301)) (node (node (lf 118209782145171) (lf 86871082958878) (lf 118209782145171) (lf 118209782145171)) (node (lf 680003) (lf 7896125296833490157620) (lf 680003) (lf 680003)) (node (lf 1013431976714764496) (lf 13959987236) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440973))) (node (node (node (lf 13221601413) (lf 9664364611) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069256880132) (lf 918829991696367640) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1679563) (lf 1098963531296833558) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 7969885260326791331908) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 107212987596830) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 7896125283639350624284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610181) (lf 134154378502260) (lf 64327403610181) (lf 64327403610181)) (lf 16577798329)) (node (node (lf 14161207443) (lf 918844280247222339) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 109962841129032) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 91268860657676) (lf 1827027) (lf 1827027)) (lf 3408159)) (node (node (lf 48929945346057) (lf 123156846215264) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412634141899923931268) (lf 738675560167014408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 17181376568) (lf 1990887) (lf 1990887)) (lf 3539291))) (node (node (node (lf 9597689991) (lf 95668451606552) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 918817892505059352) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 2097307) (lf 130306155323589) (lf 130306155323589)) (node (lf 909415) (lf 140753059315816) (lf 909415) (lf 909415))) (node (node (lf 112711552868493) (lf 123156577935456) (lf 112711552868493) (lf 112711552868493)) (node (lf 7717969971) (lf 963864888861179934) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038939215151126) (lf 81372987424776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248985325)) (node (node (lf 86321931657349) (lf 123151745450051) (lf 86321931657349) (lf 86321931657349)) (node (lf 499739) (lf 918844286689706056) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 82473304375316) (lf 15101304989) (lf 15101304989)) (lf 3162411)) (node (node (lf 119309428007061) (lf 100065222492214) (lf 119309428007061) (lf 119309428007061)) (node (lf 14430036103) (lf 698140415009931276) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 16376266868) (lf 7852564517) (lf 7852564517)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 121506572181645) (lf 8264843990133075312664) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595147973) (lf 891797947900542990) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 8707836070477622345764) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325703) (lf 95668451639324) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 1008898685977493532) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040730767) (lf 140748629696550) (lf 16040730767) (lf 16040730767)) (lf 13724904574675183108148)) (node (node (lf 96216999387271) (lf 98967723868195) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915996881045) (lf 963857187447930910) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 17180983304) (lf 53332287348809) (lf 53332287348809)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 819740903752515612) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 112161863663692) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 1153011674626949142) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293509))) (node (node (node (lf 1409392645) (lf 11678277776) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 1008898685709058072) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 1071941933398343700) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 936856486981173304) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793297612932) (lf 1008913529384468508) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130965958639626) (lf 7379508363183486566428) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15101206673) (lf 114362498113606) (lf 15101206673) (lf 15101206673)) (lf 16577781975)) (node (node (lf 114908697043081) (lf 98966985932852) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669479) (lf 1008905283852566580) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905540248) (lf 1153030365385375752) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244303)) (node (node (lf 118209782145159) (lf 11678318736) (lf 118209782145159) (lf 118209782145159)) (node (lf 1728707) (lf 8265042165009354391606) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 107763280150566) (lf 942181) (lf 942181)) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 123156242235488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 6715425574329711493144) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 12349300792) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 140751448604740) (lf 1941613) (lf 1941613))) (node (node (lf 1207006482449645572) (lf 11544101027) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131403384971431) (lf 94569275572254) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762089264516544363790356) (lf 1071975468972752984) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248985273)) (node (node (lf 29139004465171) (lf 963880284506996808) (lf 29139004465171) (lf 29139004465171)) (node (lf 1405154423445291032) (lf 123156980662368) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728667) (lf 936838891842076684) (lf 1728667) (lf 1728667)) (lf 3178789)) (node (node (lf 48932092846101) (lf 112161864155212) (lf 48932092846101) (lf 48932092846101)) (node (lf 47833655336967) (lf 891797947497889800) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925315) (lf 127556503011396) (lf 1925315) (lf 1925315)) (lf 3440993))) (node (node (node (lf 10134610055) (lf 819738699561877528) (lf 10134610055) (lf 10134610055)) (node (lf 10847144912192639614982) (lf 756691609286066204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306960629957) (lf 891802896575283236) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 9003074076237361938520) (lf 7449976937) (lf 7449976937))) (node (node (lf 112711552966797) (lf 11678351427) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 918829992099020830) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 7305577260705321746440) (lf 135804250415303) (lf 135804250415303)) (lf 140753864720572)) (node (node (lf 6641530511650192507012) (lf 702645114417414168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548459) (lf 1008918478260535372) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 3178809)) (node (node (lf 972878684850667668) (lf 109960827142216) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1646665) (lf 828747552983023628) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 129756868477016) (lf 16443580645) (lf 16443580645)) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 83572547936280) (lf 1597575) (lf 1597575)) (node (lf 990895282651873420) (lf 6715326495137909162008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 114912455614601) (lf 1071941932995690510) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1153040262869221412) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 819740897712562204) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 900814493943660572) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040845455) (lf 972878684984377400) (lf 16040845455) (lf 16040845455)) (lf 16443662517)) (node (node (lf 11745239183) (lf 109962841055304) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759956) (lf 112161730134092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 7305658325498614562824) (lf 53332287332377) (lf 53332287332377)) (lf 3547567)) (node (node (lf 87421443301511) (lf 963856091828633628) (lf 87421443301511) (lf 87421443301511)) (node (lf 12819292319) (lf 123156980039764) (lf 12819292319) (lf 12819292319)) (node (lf 123710025179345) (lf 1044949472826425366) (lf 123710025179345) (lf 123710025179345)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 98965710725172) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 900814493675225112) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 738675561106538518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 1153030368606601272) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 107213927727134) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 8264952078723155656732) (lf 11745452171) (lf 11745452171)) (node (lf 1008921229187940496) (lf 1071965573368102982) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249001717)) (node (node (lf 114358941237388) (lf 900827140072210486) (lf 114358941237388) (lf 114358941237388)) (node (lf 135802505322663) (lf 963880282695057480) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 8560262102494514708488) (lf 778323) (lf 778323)) (lf 3277079)) (node (node (lf 7896026202252887867526) (lf 123156577779808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 46734412128261) (lf 1008906378532257846) (lf 46734412128261) (lf 46734412128261)) (node (lf 843811) (lf 17181229094) (lf 843811) (lf 843811)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 702645109250031640) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 7896017195049270280216) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249052438445024641036) (lf 13288824902) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307900154029) (lf 1153051260133146692) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293049483) (lf 98967322124340) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 918826693564137502) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 1071984265065775208) (lf 1761367) (lf 1761367)) (lf 17248887001)) (node (node (lf 46732801155093) (lf 112163272949836) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107875993) (lf 98967589912628) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 1153003977508569102) (lf 6510321749) (lf 6510321749)) (lf 3309861)) (node (node (lf 84122774184073) (lf 819754097892048948) (lf 84122774184073) (lf 84122774184073)) (node (lf 98531217821732469624815622) (lf 1044920334828765192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 13960265798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539297))) (node (node (node (lf 13355901063) (lf 83568521404440) (lf 13355901063) (lf 13355901063)) (node (lf 100616656707719) (lf 6715326497336932417564) (lf 100616656707719) (lf 100616656707719)) (node (lf 8117504253868195217548) (lf 1071946881670430756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370664) (lf 1153055660864077932) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7527046286980976582794) (lf 100067102187574) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638579221) (lf 7379508364282998194206) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164759) (lf 936831194992132104) (lf 135804116164759) (lf 135804116164759)) (lf 25636552798)) (node (node (lf 810733704834072708) (lf 95667713343512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 819754099905314868) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 127553281785876) (lf 778327) (lf 778327)) (lf 3391803)) (node (node (lf 1269787) (lf 1008918476381487180) (lf 1269787) (lf 1269787)) (node (lf 57730333745223) (lf 972862741059141644) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 17181638744) (lf 15906676933) (lf 15906676933)) (lf 3162487))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 1269907) (lf 774704908015468568) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 140747891376140) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 17181868148) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1188989884648439812) (lf 734173611149213724) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 127005338427527) (lf 8264852999531353325596) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027415751) (lf 891803996086911014) (lf 14027415751) (lf 14027415751)) (lf 16577880275)) (node (node (lf 148435076464646) (lf 112163273670732) (lf 148435076464646) (lf 148435076464646)) (node (lf 64324987297813) (lf 7527091324072197799966) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 107761266884616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 47830836387863) (lf 83572548075544) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 1008905284255219764) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 17181081620) (lf 15101321375) (lf 15101321375)) (lf 3440961))) (node (node (node (lf 1597587) (lf 86871082819614) (lf 1597587) (lf 1597587)) (node (lf 10551960965571011592206) (lf 8264852997332330070040) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035269) (lf 738675560972320788) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 1153029267886997542) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001391241) (lf 918841536836894748) (lf 92919001391241) (lf 92919001391241)) (node (lf 828755251310133384) (lf 810743600907714588) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1071978771065127054) (lf 972885282054144068) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2023543)) (node (node (lf 10671480967) (lf 13087653972) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 100067236446262) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 7969876220142187741192) (lf 123709622509721) (lf 123709622509721)) (lf 3293449)) (node (node (lf 118209782161559) (lf 819742003264143390) (lf 118209782161559) (lf 118209782161559)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 1153055655092715542) (lf 141302345474257) (lf 141302345474257)) (lf 3293515))) (node (node (node (lf 13221568645) (lf 112161125957708) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 810743600639279128) (lf 55528894275589) (lf 55528894275589)) (node (lf 7181279307) (lf 972862741730230294) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 1153051259327840312) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 918821190502998046) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 900805693018800156) (lf 130303739076749) (lf 130303739076749)) (node (lf 1089988771729391762) (lf 127557308735592) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17249001689)) (node (node (lf 12013707411) (lf 1008906378532012067) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1008923975550238806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643)) (lf 3473693)) (node (node (lf 31337759301653) (lf 112161729937484) (lf 31337759301653) (lf 31337759301653)) (node (lf 112713432342661) (lf 698139315229851656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 127555697705016) (lf 1876163) (lf 1876163)) (lf 3391835))) (node (node (node (lf 2617434119) (lf 94568939978776) (lf 2617434119) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 8264961083723387158552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886871749) (lf 15838961772) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1153055658313941062) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112709673787525) (lf 11275624532) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 900814494077878302) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 140753461534830) (lf 65426780905495) (lf 65426780905495)) (lf 1153056760913395896)) (node (node (lf 86321931657363) (lf 1008918479804039244) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622745) (lf 100067101540406) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 1153029266276384782) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 119309428007063) (lf 1008905282241953844) (lf 119309428007063) (lf 119309428007063)) (node (lf 127008023060679) (lf 140747891343368) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 17181491270) (lf 7315693637) (lf 7315693637)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606868) (lf 7526974227183351070744) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12101532535098123517960) (lf 747682759824424974) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047274567) (lf 7969876235535350530084) (lf 7047274567) (lf 7047274567))) (node (node (lf 84122371432583) (lf 94568469520412) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 819747501627588636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027382927) (lf 1062940781927301158) (lf 14027382927) (lf 14027382927)) (lf 1675403390463279156)) (node (node (lf 96216999387275) (lf 123156846370912) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973625493) (lf 918821191039942686) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 127552476479496) (lf 53332287348821) (lf 53332287348821)) (lf 3285391)) (node (node (lf 30238650327047) (lf 94568470151196) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058221) (lf 963870387493060662) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 118757322850326) (lf 1843297) (lf 1843297)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 11543904323) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459926) (lf 819747501359153176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128106595131529) (lf 114359612375060) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1153040263003439142) (lf 16577781927) (lf 16577781927))) (node (node (lf 6198790635083801870468) (lf 963856087936163868) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962468488) (lf 963865988238589980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027432081) (lf 1098986071620747332) (lf 14027432081) (lf 14027432081)) (lf 13798700558169410289718)) (node (node (lf 79724190736521) (lf 123158389964896) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437233557518980268054) (lf 819754099502661684) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 15101272265) (lf 8560181037701221892104) (lf 15101272265) (lf 15101272265)) (lf 3293453)) (node (node (lf 100615985488007) (lf 963857191340261406) (lf 100615985488007) (lf 100615985488007)) (node (lf 1614019) (lf 8265060178308352278580) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 118758262374436) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 13087408212) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 95667712851992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758980235) (lf 140747891458070) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1153030369411907652) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143932939) (lf 963877533244899358) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062952877763674252) (lf 8265060165114212745244) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 135253890130038) (lf 48933972254741) (lf 48933972254741)) (lf 16577667257)) (node (node (lf 7748434236364146507923) (lf 918844288233209928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 112161864384588) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 107761535320076) (lf 1827019) (lf 1827019)) (lf 3440927)) (node (node (lf 48932092846103) (lf 98967724621876) (lf 48932092846103) (lf 48932092846103)) (node (lf 1026930679425286276) (lf 747682759421771784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 108864805060676) (lf 1892547) (lf 1892547)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 810737553325326360) (lf 10134560903) (lf 10134560903)) (node (lf 1324087979878400006) (lf 7896125281440327368728) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 114912724033677) (lf 747687708499165220) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 140753461969006) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 123156577386563) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 1008900885134966814) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 6051198663690790535176) (lf 119311441748167) (lf 119311441748167)) (lf 17248919773)) (node (node (lf 99516339658901) (lf 123158389325908) (lf 99516339658901) (lf 99516339658901)) (node (lf 1414163271698956314) (lf 963880282963492936) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1810637) (lf 90169885884436) (lf 1810637) (lf 1810637)) (lf 3195179)) (node (node (lf 119309428007049) (lf 963870385479794742) (lf 119309428007049) (lf 119309428007049)) (node (lf 15503777927) (lf 10403020812) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 16510484598) (lf 6778560549) (lf 6778560549)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 846763051944411276) (lf 774706007527112728) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 110514274869385) (lf 114359612325902) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 8781623046772594769956) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 95667981148188) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402149) (lf 95669055619100) (lf 128104447402149) (lf 128104447402149)) (node (lf 13624729743) (lf 882806692436803640) (lf 13624729743) (lf 13624729743)) (lf 1675403389523623988)) (node (node (lf 9731956871) (lf 98967724777524) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 11678351528) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 7231862342004387381256) (lf 53332287348761) (lf 53332287348761)) (lf 3449251)) (node (node (lf 87421443301523) (lf 900805697045331996) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548461) (lf 963882482120966220) (lf 1548461) (lf 1548461)) (node (lf 193520556818524) (lf 936856484699471894) (lf 193520556818524) (lf 193520556818524)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 11678122051) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 95669055586328) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 140747891441684) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059760200) (lf 7969876246530466807864) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7379454317793767399558) (lf 107213659291678) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745468587) (lf 7527082315773431414812) (lf 11745468587) (lf 11745468587)) (node (lf 114912724066449) (lf 972886381565771846) (lf 114912724066449) (lf 114912724066449)) (lf 16577781943)) (node (node (lf 79724123619464) (lf 107214463991860) (lf 79724123619464) (lf 79724123619464)) (node (lf 100617327796375) (lf 900819992307105846) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 972891877848842248) (lf 778333) (lf 778333)) (lf 3293455)) (node (node (lf 6715326495144419672198) (lf 98967321968692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1613893) (lf 918834385179476022) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 13960003622) (lf 827427) (lf 827427)) (lf 3359063))) (node (node (node (lf 1105927) (lf 123154966773827) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 7379508360984463310872) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 13153894427) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 8707836088069808390212) (lf 7315693645) (lf 7315693645))) (node (node (lf 86321394720907) (lf 11544100931) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458746023) (lf 95668787200030) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632852) (lf 1108004265991782488) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443580633)) (node (node (lf 46731190509587) (lf 1008916274136809539) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107974313) (lf 819754099771097140) (lf 101717107974313) (lf 101717107974313)) (node (lf 1663131) (lf 972891878117277708) (lf 1663131) (lf 1663131)) (lf 3195173)) (node (node (lf 48932092846089) (lf 11678122068) (lf 48932092846089) (lf 48932092846089)) (node (lf 12027736550504451858498) (lf 114359612276744) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925283) (lf 134153572876356) (lf 1925283) (lf 1925283)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 900827138058944536) (lf 11208351879) (lf 11208351879)) (node (lf 100617059377319) (lf 774706007795548188) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793800333) (lf 972867689868099620) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 1153051261475323992) (lf 909421) (lf 909421))) (node (node (lf 6346382602072256233604) (lf 13087654060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 95668115505182) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 8559955857719852957704) (lf 119311441649815) (lf 119311441649815)) (lf 140753327849660)) (node (node (lf 702645114753925252) (lf 711652313672171544) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548443) (lf 117659287601236) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 108861583835156) (lf 6510338135) (lf 6510338135)) (lf 3211577)) (node (node (lf 7969822186296669536392) (lf 1008916277358231624) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 48933166964805) (lf 882790748511567884) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 130856380121176) (lf 15638241477) (lf 15638241477)) (lf 3195253)))) (node (node (node (node (lf 1204363) (lf 107212585435160) (lf 1204363) (lf 1204363)) (node (lf 8117414155484147122316) (lf 7379409281792660979736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107668906183) (lf 1098963530759962638) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 1153051257985663012) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499205) (lf 819744752848519196) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168319113) (lf 918828892453175324) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071978771065159878) (lf 1071957876786708536) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2007269)) (node (node (lf 96217938911371) (lf 109962840309827) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 11544100948) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972287513) (lf 7305739390291907379208) (lf 48933972287513) (lf 48933972287513)) (lf 3178761)) (node (node (lf 100615985504407) (lf 1008892088102420508) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226783) (lf 7379517383576880857140) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490649) (lf 140751448227862) (lf 141302345490649) (lf 141302345490649)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 107214598701110) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 918828892184739864) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 747682760361295894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 1044949475108126776) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885804043) (lf 107214061944862) (lf 2885804043) (lf 2885804043)) (node (lf 15772016811) (lf 7527091322972686172188) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 1098987171132375110) (lf 1728595) (lf 1728595)) (lf 16577896681)) (node (node (lf 114358941237384) (lf 918841538581725238) (lf 114358941237384) (lf 114358941237384)) (node (lf 135801968320663) (lf 112161461010508) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 9002983960264349253640) (lf 778315) (lf 778315)) (lf 3424537)) (node (node (lf 7896026205551489900678) (lf 11678351504) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 55530505150469) (lf 918844280784126024) (lf 55530505150469) (lf 55530505150469)) (node (lf 106994141370981130044981282) (lf 107764488110136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211609))) (node (node (node (lf 4764803079) (lf 711652308504789016) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 7379517368183718068248) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124496039062568972) (lf 1704091) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 1153055658179723332) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093899) (lf 100066832859171) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 1008898686111711262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 1099005862830047336) (lf 65426915254343) (lf 65426915254343)) (lf 17248886969)) (node (node (lf 29139004465157) (lf 963882476215304259) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639145) (lf 963869287847215156) (lf 12416639145) (lf 12416639145)) (node (lf 6510321741) (lf 13959806990) (lf 6510321741) (lf 6510321741)) (lf 3326245)) (node (node (lf 101715094462613) (lf 900818891184865332) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027736550504384708614) (lf 1062934733338279944) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 118760544075846) (lf 1876069) (lf 1876069)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 107212584943640) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 7379409283991684235292) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707800064226900869260) (lf 1098968479434702884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986913395)) (node (node (lf 7527046286980775231620) (lf 107214598930486) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864371) (lf 7527082316872943042590) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 1153003977105915912) (lf 135804116066455) (lf 135804116066455)) (lf 25636487262)) (node (node (lf 810733705035423876) (lf 810731505474502680) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1466539) (lf 900818893198131252) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 129752305074196) (lf 6376054815) (lf 6376054815)) (lf 3522875)) (node (node (lf 237595) (lf 123154966773844) (lf 237595) (lf 237595)) (node (lf 48933166964745) (lf 1044920335097200652) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 135255500439656) (lf 15906676901) (lf 15906676901)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 1269899) (lf 783712107270209560) (lf 1269899) (lf 1269899)) (node (lf 57730333745161) (lf 698140415144149006) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 17181884534) (lf 1892455) (lf 1892455))) (node (node (lf 9740205143286557491204) (lf 711654507528044572) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6715398561535624495238) (lf 94569275555868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415695) (lf 114360350629926) (lf 14027415695) (lf 14027415695)) (lf 16309182643)) (node (node (lf 148436083138570) (lf 11543412771) (lf 148436083138570) (lf 148436083138570)) (node (lf 99517816152213) (lf 819741999237611550) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 108860778528776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3219847)) (node (node (lf 47832447000599) (lf 963853892805378072) (lf 47832447000599) (lf 47832447000599)) (node (lf 499765) (lf 900819992709759030) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 101165136543766) (lf 1827031) (lf 1827031)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 107212988088350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014031999119) (lf 94569275523096) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455598217) (lf 747682760227078164) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 140751448358950) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 89620667334684) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962468516) (lf 819750800162471964) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071978770662473870) (lf 1044942876092203076) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986896983)) (node (node (lf 11745222791) (lf 117660831826006) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 109962841096264) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384969) (lf 1153029265873731592) (lf 14564384969) (lf 14564384969)) (lf 3326217)) (node (node (lf 100615985488019) (lf 900806796556959774) (lf 100615985488019) (lf 100615985488019)) (node (lf 581699) (lf 7527172400960118521908) (lf 581699) (lf 581699)) (node (lf 141302345441489) (lf 101166076067876) (lf 141302345441489) (lf 141302345441489)) (lf 3375437))) (node (node (node (lf 10000375941) (lf 112159850332227) (lf 10000375941) (lf 10000375941)) (node (lf 1315079680977813508) (lf 819750799894036504) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 5167996939) (lf 1044920335768289302) (lf 5167996939) (lf 5167996939)) (node (lf 7315742795) (lf 1153052358839484472) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 918841536971112478) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 8265042150715703230492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972369477) (lf 129756331991148) (lf 48933972369477) (lf 48933972369477)) (lf 17249001657)) (node (node (lf 14161191059) (lf 1008906378532118582) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 98967724851252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 81373255860236) (lf 1810635) (lf 1810635)) (lf 3490077)) (node (node (lf 48929945346069) (lf 11543904340) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026932878649893058) (lf 698140414741495816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876131) (lf 134152767569976) (lf 1876131) (lf 1876131)) (lf 3440987))) (node (node (node (lf 4764917767) (lf 94568201084952) (lf 4764917767) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 900803493995544600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713566560397) (lf 15973179502) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1062968273274765400) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 13087604820) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187603) (lf 918828892587393054) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 140753864188020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1108019664322756792)) (node (node (lf 99516071190675) (lf 117653516222531) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416524441) (lf 963870387358842934) (lf 12416524441) (lf 12416524441)) (node (lf 15101305037) (lf 8781623034677966864398) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 101715094446217) (lf 900819990696493110) (lf 101715094446217) (lf 101715094446217)) (node (lf 118210990497927) (lf 698136016963354636) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 14497218648) (lf 7315693605) (lf 7315693605)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606860) (lf 702645110390882328) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 114912455614661) (lf 828747553117241358) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 1153029267752779812) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454791) (lf 107213927710748) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 918826693429919772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845521) (lf 1071947981182058534) (lf 16040845521) (lf 16040845521)) (lf 1675403390463148084)) (node (node (lf 9731956875) (lf 123156845822019) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025317) (lf 7896125284738862252062) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 134149546344456) (lf 48934106603593) (lf 48934106603593)) (lf 3293443)) (node (node (lf 47830836371463) (lf 95667981778972) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685058205) (lf 1008906383766847542) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348696) (lf 135249997512726) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 13087637648) (lf 2483101701) (lf 2483101701)) (node (lf 999903581552459918) (lf 900812294651969560) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128107668971721) (lf 972862741596012564) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 1153051258119880742) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 963877533110681628) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279962452104) (lf 1008901984512376860) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15101206729) (lf 1107993270875504708) (lf 15101206729) (lf 15101206729)) (lf 16577880279)) (node (node (lf 114908697059469) (lf 819754099167117364) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512781245968695318) (lf 900818892795478068) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15101272217) (lf 9002902895471056437256) (lf 15101272217) (lf 15101272217)) (lf 3162383)) (node (node (lf 118208171532423) (lf 1008893187614048286) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630403) (lf 1008905279020630068) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 135250937036836) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 117657408553027) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 963865987970154520) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1925323) (lf 11007123492) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 972891881875374148) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932933) (lf 1008893184392585246) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 963856087936303132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610133) (lf 17181573275) (lf 64327403610133) (lf 64327403610133)) (lf 17248985321)) (node (node (lf 1220629) (lf 109956800512067) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 11678351444) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 108861046964236) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 31337759285257) (lf 100067236249654) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026932878448541828) (lf 828747552714588168) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892515) (lf 13960249412) (lf 1892515) (lf 1892515)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 819738698689306648) (lf 11208302727) (lf 11208302727)) (node (lf 1324114369164140578) (lf 8265060162915189489688) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 130306960662733) (lf 828752501791981604) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911023) (lf 140753864622196) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093893) (lf 123158389915744) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 810743601041932318) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 6789068426640514777096) (lf 119311441748119) (lf 119311441748119)) (lf 140753864851676)) (node (node (lf 99516071190661) (lf 1008923970718318659) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 112161729445964) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 91269397528596) (lf 14832738461) (lf 14832738461)) (lf 3309867)) (node (node (lf 828746454143238280) (lf 1008906381753581622) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 127008023044231) (lf 738675560435449868) (lf 127008023044231) (lf 127008023044231)) (node (lf 107598678076773038304034852) (lf 2097360) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 990878240020267148) (lf 783713206781853720) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119311039013063) (lf 972862741193359374) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 9002983975657512042532) (lf 7986798663) (lf 7986798663))) (node (node (lf 110512261111943) (lf 810737553593761820) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168335497) (lf 810742501396086812) (lf 101716168335497) (lf 101716168335497)) (node (lf 14966907023) (lf 891813891691561016) (lf 14966907023) (lf 14966907023)) (lf 2007283)) (node (node (lf 96217938927759) (lf 107214598946870) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 98967590600756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 7305649318299359805448) (lf 48934106505241) (lf 48934106505241)) (lf 3482023)) (node (node (lf 100615582834835) (lf 918820095554846748) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548445) (lf 1008918478394753100) (lf 1548445) (lf 1548445)) (node (lf 193520556818520) (lf 1153029266813255702) (lf 193520556818520) (lf 193520556818520)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 13087654032) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 810742501127651352) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 10066550806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 1153029269094957112) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793767399556) (lf 94568940027934) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234443) (lf 810733700471226396) (lf 11611234443) (lf 11611234443)) (node (lf 123709085556881) (lf 1044943975603830854) (lf 123709085556881) (lf 123709085556881)) (lf 16577650871)) (node (node (lf 936828446616682632) (lf 1008905279020490804) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968418983) (lf 963870387090407478) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 1044949471886901256) (lf 761939) (lf 761939)) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 109962438246472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 46734412161093) (lf 7896125297933001785398) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 118758396592166) (lf 942183) (lf 942183)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 123158389719136) (lf 1006706695) (lf 1006706695)) (node (lf 99517145063557) (lf 7527082313574408159256) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551661581) (lf 13154607172) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 9002983993249698086980) (lf 15906726093) (lf 15906726093))) (node (node (lf 95117487743115) (lf 13087637672) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 810740302507048990) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974708232082422267924) (lf 140751985139800) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16443580601)) (node (node (lf 29139004497941) (lf 1008916280780783688) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107974297) (lf 900818893063913524) (lf 101717107974297) (lf 101717107974297)) (node (lf 999920077649821850) (lf 8781623033578455236620) (lf 999920077649821850) (lf 999920077649821850)) (lf 3227941)) (node (node (lf 10330428896601853558792) (lf 117659422294102) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12027664485213765386246) (lf 972852292208517128) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990851) (lf 135253084520516) (lf 1990851) (lf 1990851)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 918817891968114712) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 783713207050289180) (lf 96218610196615) (lf 96218610196615)) (node (lf 130305886822541) (lf 1044925283906158628) (lf 130305886822541) (lf 130305886822541)) (node (lf 909417) (lf 1153052360986968152) (lf 909417) (lf 909417))) (node (node (lf 7526974222789667537028) (lf 98967589650467) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 1008901984646594590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 9002677715489687502856) (lf 135804116164807) (lf 135804116164807)) (lf 134156258083004)) (node (node (lf 810733705035423890) (lf 92369178460184) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564851) (lf 123156845822036) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 13959856148) (lf 794719) (lf 794719)) (lf 3277113)) (node (node (lf 972878684850667656) (lf 112159850397772) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729259987013) (lf 891797947766325260) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 134154915053656) (lf 15638241445) (lf 15638241445)) (lf 3277173)))) (node (node (node (node (lf 1335435) (lf 85771571191836) (lf 1335435) (lf 1335435)) (node (lf 1288081172555055126) (lf 7526983234382605828120) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 119310502125705) (lf 140747891392526) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1153052357497307172) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001325701) (lf 819740898585133084) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160357) (lf 94568469659676) (lf 128105521160357) (lf 128105521160357)) (node (lf 999913480043151502) (lf 891820488761327684) (lf 999913480043151502) (lf 999913480043151502)) (lf 2007221)) (node (node (lf 10671480971) (lf 109964250431560) (lf 10671480971) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 117659288272982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287234073) (lf 936849886690082824) (lf 53332287234073) (lf 53332287234073)) (lf 3211529)) (node (node (lf 118208171548823) (lf 94568604368926) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015575691422) (lf 7527091336166825705524) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490641) (lf 1153040261929697302) (lf 141302345490641) (lf 141302345490641)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 109962102702152) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 94568201224216) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 882790749182656534) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638012073) (lf 140751448506424) (lf 15638012073) (lf 15638012073))) (node (node (lf 5033287691) (lf 810734797835231262) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125925) (lf 819740899725983772) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 1107994370387132486) (lf 5839167571) (lf 5839167571)) (lf 16577896665)) (node (node (lf 114358941221000) (lf 100061195821110) (lf 114358941221000) (lf 114358941221000)) (node (lf 7010591510958326464662) (lf 963882481718313036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 9076770936559321677832) (lf 680011) (lf 680011)) (lf 3375389)) (node (node (lf 7896026205551422750854) (lf 98967590404148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681079912863791333380) (lf 8265105227498765598796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 108863999754296) (lf 1892581) (lf 1892581)) (lf 3277145))) (node (node (node (lf 1543626759) (lf 878288798956634136) (lf 1543626759) (lf 1543626759)) (node (lf 125905692565637) (lf 7527091320773662916632) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285601153036) (lf 14496235547) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906676909) (lf 972891882009591878) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 100066833752118) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664260750) (lf 95669055635486) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 1108013062084804712) (lf 48934106488855) (lf 48934106488855)) (lf 17248755897)) (node (node (lf 46731190509573) (lf 963882483530252364) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416639129) (lf 1008905284121002036) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 118756785979406) (lf 6510321693) (lf 6510321693)) (lf 3162407)) (node (node (lf 119307280507029) (lf 918833289694380084) (lf 119307280507029) (lf 119307280507029)) (node (lf 14430052551) (lf 1071941932593037320) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 127556637229126) (lf 7852597349) (lf 7852597349)) (lf 3195235))) (node (node (node (lf 1122313) (lf 963877532842246168) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 7526983236581629083676) (lf 127004935774343) (lf 127004935774343)) (node (lf 8707854109071898132620) (lf 1107975678689460260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577896691)) (node (node (lf 7527046286980976582788) (lf 109962706837576) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339638464533) (lf 810734799982854174) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 90169080578056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105569)) (node (node (lf 1237015) (lf 819738704729260056) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 918833291707646004) (lf 1466523) (lf 1466523)) (node (lf 778271) (lf 130851816718356) (lf 778271) (lf 778271)) (lf 3350935)) (node (node (lf 253979) (lf 1008923973939626070) (lf 253979) (lf 253979)) (node (lf 57729259986953) (lf 1062934733606715404) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 135255768875116) (lf 16443547845) (lf 16443547845)) (lf 3277175))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 12101532535098123534404) (lf 10403037198) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449944167) (lf 7969741127546529169444) (lf 7449944167) (lf 7449944167))) (node (node (lf 1188989885655097350) (lf 92369916755996) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8486322024707362447522) (lf 95668787183644) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14966988999) (lf 972868789379727398) (lf 14966988999) (lf 14966988999)) (lf 1108019665060905138)) (node (node (lf 148436083138566) (lf 11543412803) (lf 148436083138566) (lf 148436083138566)) (node (lf 134702322573477) (lf 7896026205547059920926) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 13959757832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907)) (node (node (lf 30238650327059) (lf 1008889889079164952) (lf 30238650327059) (lf 30238650327059)) (node (lf 499741) (lf 918834391219273782) (lf 499741) (lf 499741)) (node (lf 14967038111) (lf 108861718052886) (lf 14967038111) (lf 14967038111)) (lf 3522881))) (node (node (node (lf 1089541) (lf 13087604880) (lf 1089541) (lf 1089541)) (node (lf 855771350710796430) (lf 95668787150872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128107668906181) (lf 882790749048438804) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 9002983976757023670310) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 85767544659996) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 918829991964803100) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027432137) (lf 1062957274601717828) (lf 14027432137) (lf 14027432137)) (lf 7986798679)) (node (node (lf 11745353871) (lf 123156980039715) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508503) (lf 117659422490710) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441666201) (lf 936857583271591944) (lf 119311441666201) (lf 119311441666201)) (lf 3195149)) (node (node (lf 118208171532435) (lf 918821195066474526) (lf 118208171532435) (lf 118208171532435)) (node (lf 614467) (lf 900818887158333492) (lf 614467) (lf 614467)) (node (lf 9445746397716005191888) (lf 108862657576996) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 10939924564) (lf 11074117765) (lf 11074117765)) (node (lf 1315106070263537698) (lf 900815593186852888) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12175328511995280900106) (lf 1071941933532561430) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449960523) (lf 936857587298123844) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 86867056287774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 918820091528314908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135158341) (lf 130855843618926) (lf 64327135158341) (lf 64327135158341)) (lf 16577798361)) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 100067236479030) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 90169349013516) (lf 1810587) (lf 1810587)) (lf 3359007)) (node (node (lf 31337759301641) (lf 117659288076374) (lf 31337759301641) (lf 31337759301641)) (node (lf 918844288368394372) (lf 10402988040) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925351) (lf 135252279214136) (lf 1925351) (lf 1925351)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 95667712450584) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 7896107267041817853976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 16510050422) (lf 121510062301381) (lf 121510062301381)) (node (lf 909419) (lf 140751985573976) (lf 909419) (lf 909419))) (node (node (lf 112710479126669) (lf 117660831776854) (lf 112710479126669) (lf 112710479126669)) (node (lf 7717953587) (lf 94568603877406) (lf 7717953587) (lf 7717953587)) (node (lf 103366625961301253300994070) (lf 140753998405750) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1153056760108089528)) (node (node (lf 99516339626131) (lf 117660831105108) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 1008906383632629814) (lf 499763) (lf 499763)) (node (lf 1843421) (lf 1153040261392826382) (lf 1843421) (lf 1843421)) (lf 3326247)) (node (node (lf 119307280490633) (lf 918834389206007862) (lf 119307280490633) (lf 119307280490633)) (node (lf 15503909063) (lf 698139315498287116) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 15570960488) (lf 7852564549) (lf 7852564549)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 103914386137229) (lf 7895909108658213191704) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125765) (lf 882790748645785614) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986864231) (lf 1153030367264423972) (lf 7986864231) (lf 7986864231))) (node (node (lf 110510650499207) (lf 95667980886044) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168335525) (lf 92369446404124) (lf 101716168335525) (lf 101716168335525)) (node (lf 14966988943) (lf 1098969578946330662) (lf 14966988943) (lf 14966988943)) (lf 13724904574675183108148)) (node (node (lf 87420906365063) (lf 123158389948512) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025301) (lf 8265060166213724373022) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 135249057988616) (lf 48934106603545) (lf 48934106603545)) (lf 3326211)) (node (node (lf 47832447049751) (lf 810733704497758236) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548469) (lf 109962840408136) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348696) (lf 17181098006) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260741))) (node (node (node (lf 4630585349) (lf 11678122019) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 963862689435271192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119311039013001) (lf 1044920335634071572) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 1153052357631524902) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454313395251101828) (lf 1008892084880957468) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 6715425576528734748700) (lf 1400875) (lf 1400875)) (node (lf 14027399313) (lf 140750642962500) (lf 14027399313) (lf 14027399313)) (lf 16577880247)) (node (node (lf 114908697059465) (lf 900827139937992756) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 918833291304992820) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 9076689871766028861448) (lf 14564270233) (lf 14564270233)) (lf 3211535)) (node (node (lf 118209782210711) (lf 11544101008) (lf 118209782210711) (lf 118209782210711)) (node (lf 1663171) (lf 8265105214304626065460) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 17181212708) (lf 843877) (lf 843877)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 117660831580246) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 1008901984243941400) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663115) (lf 11141341222) (lf 1663115) (lf 1663115)) (node (lf 1071986469458493610) (lf 1044949475913433156) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1206980094170578948) (lf 1008913529518686238) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1062952877763625100) (lf 8265105201110486532124) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 1044953871208480856) (lf 64327135043605) (lf 64327135043605)) (lf 17248985305)) (node (node (lf 15944596496403) (lf 109964249694280) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825639449) (lf 117659422523478) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 135249326424076) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 48929945329673) (lf 109962840899656) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 882790748243132424) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 118760409858116) (lf 1990891) (lf 1990891)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 819744752580083736) (lf 13355786375) (lf 13355786375)) (node (lf 1324114368157466630) (lf 8265105198911463276568) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323533) (lf 882795697320525860) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 8781695132953935151192) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112711552835717) (lf 11678351523) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 819750800296689694) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881991) (lf 7231790284410349322248) (lf 122610110881991) (lf 122610110881991)) (lf 140753864851644)) (node (node (lf 99516339626117) (lf 1008923977362178134) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 963882481986748492) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 101165002326036) (lf 1810589) (lf 1810589)) (lf 3424567)) (node (node (lf 972861642219094152) (lf 918844284810657864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8486466154191170060422) (lf 747682759690207244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 127557845188696) (lf 15906709733) (lf 15906709733)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 117660831105059) (lf 1335431) (lf 1335431)) (node (lf 990895282651873428) (lf 6641539518842936737816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 128107132035271) (lf 1044920335231418382) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 9076770951952484466724) (lf 7986798631) (lf 7986798631))) (node (node (lf 84122371432581) (lf 810733699330375708) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160359) (lf 819749700650844188) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040648847) (lf 114361558589496) (lf 16040648847) (lf 16040648847)) (lf 16443662517)) (node (node (lf 10671497359) (lf 109962840309795) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424759972) (lf 109962706878536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 1153011673687425032) (lf 53332287332425) (lf 53332287332425)) (lf 3514795)) (node (node (lf 118207768879251) (lf 85771571331100) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292335) (lf 117659421818964) (lf 12819292335) (lf 12819292335)) (node (lf 193520556802136) (lf 1153030366324899862) (lf 193520556802136) (lf 193520556802136)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 98966986424372) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 819749700382408728) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 10403102742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 936857586492817464) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 94568603738142) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 7896017197248293535772) (lf 15772000427) (lf 15772000427)) (node (lf 123709085524113) (lf 1062958374113345606) (lf 123709085524113) (lf 123709085524113)) (lf 1112522164304265398)) (node (node (lf 936828446616682632) (lf 1008913530995081268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642742935) (lf 1008906383364194358) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 140751448113160) (lf 761931) (lf 761931)) (lf 3162391)) (node (node (lf 7896026205551489900690) (lf 117659019640918) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 55531042086981) (lf 8265060179407863906358) (lf 55531042086981) (lf 55531042086981)) (node (lf 843843) (lf 135251071254566) (lf 843843) (lf 843843)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 734172511369134104) (lf 1543577607) (lf 1543577607)) (node (lf 125906229469349) (lf 810731501447970840) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124504285601153092) (lf 13288128539) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726061) (lf 1153040265016705092) (lf 15906726061) (lf 15906726061))) (node (node (lf 112709673787531) (lf 11678318755) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780147877691534) (lf 819747501761806366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400518164) (lf 1062977065811017832) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16443449529)) (node (node (lf 46731190542357) (lf 112155823800387) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 918833291573428276) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 1153040261258608652) (lf 1810525) (lf 1810525)) (lf 3260709)) (node (node (lf 10330573028832560988180) (lf 123156980432992) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12027736542807803314182) (lf 972862740790706184) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990819) (lf 17181474884) (lf 1990819) (lf 1990819)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 89620398899224) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 6641539521041959993372) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898132676) (lf 1062939682415673380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893033) (lf 1153055659521900632) (lf 893033) (lf 893033))) (node (node (lf 7527046280383705464964) (lf 98967590559796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 6715425577628246376478) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 82472499068936) (lf 118211661586583) (lf 118211661586583)) (lf 210014640652382)) (node (node (lf 810731505810817156) (lf 94568201715736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564843) (lf 1008923975818674262) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 118757188632596) (lf 6510338079) (lf 6510338079)) (lf 3359035)) (node (node (lf 972878684850651272) (lf 963882480107700300) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 40136939708425) (lf 114359612309516) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 135254426697816) (lf 16443613413) (lf 16443613413)) (lf 3342709)))) (node (node (node (node (lf 1597579) (lf 107212853870620) (lf 1597579) (lf 1597579)) (node (lf 1288081172555055118) (lf 711652309645639704) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 128106595147913) (lf 698140415546802196) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7969822193439333613606) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370117) (lf 900827138327379996) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447385737) (lf 963864888726962204) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071971074081079438) (lf 114362363895876) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16443547829)) (node (node (lf 11745222795) (lf 112161864310860) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 123156846411872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691760790363645214744) (lf 1153022668803866632) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227913)) (node (node (lf 100615582834823) (lf 95668115996702) (lf 100615582834823) (lf 100615582834823)) (node (lf 21475328056) (lf 819754093865517108) (lf 21475328056) (lf 21475328056)) (node (lf 123709890961617) (lf 1153051257046138902) (lf 123709890961617) (lf 123709890961617)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 109960827043907) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 963864888458526744) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 891797948437413910) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 8707836081472738623544) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 878301993499017246) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 7896026204447548293148) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309215443) (lf 140750777180230) (lf 16309215443) (lf 16309215443)) (lf 16577896633)) (node (node (lf 1543675923) (lf 107214598209590) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1008918477992099916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955020955674) (lf 1153040260990173192) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3391773)) (node (node (lf 1253401) (lf 100067102031926) (lf 1253401) (lf 1253401)) (node (lf 97926681115941660810297348) (lf 698134917183275016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 13960151096) (lf 1925349) (lf 1925349)) (lf 3293529))) (node (node (node (lf 2617368583) (lf 107213659242520) (lf 2617368583) (lf 2617368583)) (node (lf 125906229436549) (lf 819738700702728216) (lf 125906229436549) (lf 125906229436549)) (node (lf 12249124504285601103884) (lf 14496784472) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307497500845) (lf 1044949476047650886) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86321394720901) (lf 109964250382408) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 810742501530304542) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 1099009161364930670) (lf 65426915254295) (lf 65426915254295)) (lf 15638143161)) (node (node (lf 46732801187861) (lf 1008918477656555596) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973658265) (lf 900819992575541302) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241820749) (lf 135249460641806) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 101715094462601) (lf 98965710864436) (lf 101715094462601) (lf 101715094462601)) (node (lf 15503794375) (lf 1098963530357309448) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 134153707094086) (lf 7047258181) (lf 7047258181)) (lf 3309923))) (node (node (node (lf 1188963496369373188) (lf 1008889885857701912) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 100617059360903) (lf 711654508668895260) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854107422429315212) (lf 140748495478820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662547)) (node (node (lf 1171471) (lf 109964250415176) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 7896017198347805163550) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 91268592222216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)) (node (node (lf 17044108140563) (lf 900803498022076440) (lf 17044108140563) (lf 17044108140563)) (node (lf 1400987) (lf 98967724130356) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 134150351650836) (lf 15101321431) (lf 15101321431)) (lf 3375425)) (node (node (lf 1286299) (lf 5829873772398985314328) (lf 1286299) (lf 1286299)) (node (lf 57730333745221) (lf 1071941932861472780) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 135255903092846) (lf 16443547813) (lf 16443547813)) (lf 3309943))))))
set_option maxRecDepth 524288 in
private def p26660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179c267868e8e5b200c39641e783ce3ed601f80b09f1717cc7c5477790161ddc1b5426f846609ba7d9c7991f353ec6392877d0f3e0f561d283d48f170e8c0e8878a9f5f079c01f80ac9f5b18f40564f8780ce3e1c7c647ff84763ae23dfc6b506851eee0ec80b08f17132c01c851f0f761efc40287cb0f161ffc1df85b10d553e0e0338f829f0f3e1c3b34fab8d6a140a1e5c3ab07953ea61eb879982061cc43cc4fa78a9e152c27e473790061cda2d9c5b30b5e3e7619182709f0b0eac0248f9c9f073e147c180889f133e240424fa588921282044c23301113e8e18780b49ee7187c1d6841b1ee53e862e585cd00493e0e7c1879c9f3f0eb42f7804908223e7623a83c888e711cc23285549de30eb430e841b1de13e6e30883d69f33159c18f4f9780b60f5a19cc05b1f090cd619a833907013cf62d78f248fbb20143ee85ba851708ec14547f990061fe2044c6171e79021e32486628003021c00080889f2b0cc41454f8b87563e2a7c9c6191e490aee15d83809f2311343274f299e521e2a107c20f02f13e3e0178f1c9f1701347c54f8d846618641384ef58c423bd27c5c42707953e263928f878efa1e7c79c4f85874a185426d83d89f071f2c3b24f818b9e19ba7bfc6331e2e1f9278ec3a30bce13241df4505875a104c78e45038a0615242824f7d8cfa17f42ec4f7b89960efa746c3ab1d19354601680291aa1299e0e484dd14cd3de630a84e307b11c8e3e587229eef078403580b0868b18a403783ee86870d0c1ba83449e0f08c478347fb8ec21cc63fd87309eeb17542e48f7389e60fba7b8c00d001206ca7b7c00903691ce63f587389edb0a8421980b2863f12c4784431b863e0dbc18d4f6b83fa15d437c8e8104393da62c283dd09f93ae603d8eb89ecf06742c38500837716042d641b7837600540db4f65889212727b1cf631aee37040e18d8a9ec73d8c6b781cb1ad13d8e0e881c51b093d860a08170818b128c24d80c502513d7e30586329ebb189c7adc6490cdd3d6605f80f2823b04740124f578cca126a146c39907360a327aac3970679175e2eb80249ea705040da4f518b7a16fc337421983fe08627a7c60d00ce18cc38087e4849308c40198248843315bc10c4f4d828205da7a5c0bf02513d2605f80f69d4308047508554900318ac146477b86d61e243bd432d865a203c3b7c8010edd08b61cd822c9e8f07fc10c4f458b0616a27a1c0bf01e93d0610281ff01e91fce40287f29e7f08f415a80249e4b016c7924f3d864a09c279dc71b0e031c043ca83d69e7318641ebc3a507ad1a461d2806707b109362f4824d0d223cde3ab87f58fd61fd279ac2eb07013c060f08f009e670dcc1bf82c49e6301340b94f2f8476189c2ec4f2d8f0e1c6a276c14909da130a795c0830ea71d4c794c8050e393c9e3c387e49e4b0e941eb8f2381063c863ca88030e351ec640087b09e3f0eac2148f1d80860f2a78dc387073d0ef61d183bc87a70e941e94f198ea23c5e40187949e2b151c2a984789e2708c41244f1180d602b2787c06900de1272786c7290ea93c2e22484789e1316042d4467f8cfe1552783c2fd0bc200dc12540fd8bbe0ffc31940c38566030c09440f9828205ca005c0f9001603f2747c3991d1d14de0fe81810439117e3ea87d70f0908ae100822a88b7116c29b845e9e0b156428b858c9e071c4c3a5417b8ad61bca0bac6f10de619f42fb85d8816b05d4006817a816702d400480b29e0301ac0594705809a0f1a381c0070e0a1c0a77fc5931dfb1bec77dc8090f991cee400873a9df317cc1e24ef78bea0a4c31f4ef584760cbc14b828a9de717841244ed7875a3b5a778c4f107dd3bbe17983809ddb0eb420b861f07dd3bae175833e9dd301340bb4ee79db21dca3dec8030fc91c2e38587bd0a3d1dd63f587749dcb0eac11c804f00493b8e2fc847107893b8676e86329dbf30642aa4edd9db21f9a76dc601009e0f223c8c7cb0f213b66402875294530d245144ed789e610541f74ed589962992769c14307011d6e025831302ed1c46388875a818f08140634ed18fd61ef2767c565089212a423c4ec38916122416e47479d861d1a766c66505b93b2e2fd86629d9318ac1454ec784760a32762c14103651d162b487449d87202c3e64ec184a20b1275fc1271d7b0acc16e422d8b120804093822c8f1b08ec316828c8e6b1e34394c7fb0e5105860b0878f0fd61cd275dc8050f153ae6316828a8f67202c3d947b98e7e1f3a3dbc7d70f711c4e38987b69d6307fc7584eb78f221f2c3ac4e7d8ada39f2758c56f1d613ad61598ea29d671e2c40287e69d630e5410c47ed85660b6238ac7150fd93abe1bd82e09d5b03b410c4eab847a08fc1c04ea985660b2a753c3930cc21bd2752c7810e7f201c39f47698e021da41584ea3849e0e2c1624ea1829208aa74fc3af0762155274ec841107a009274dc4bd09d13a661758e9785660e2c1c04e95871a05ac10b4e93843208541c681769d230d640fa4e8f8402066c1154e8d8bfa0f2a745c7510f0f200c3ae47198e321e1a3edc7010fb616ea744c14100493a1e100822c9d0b1dfc741c80b0e8d3a06409874d8fae1d32404c80b101139fe1c582c69cfb07fc07887458722086238bc7170e89085e0ff82168b2f07ec2ae8387041516560fe8577043914ce2cb85330b2939ee327837f0aa9) (q (ReplayFast.packedGroup 6 0x92a82dc04b20b512062f58480a10f0a4c13246818d020bd2842c7210eea0d42107c045041d420e300804f2051420603b832f051541fe02585ff0626099283ec049078d41ee2f08248a0f3180402783cca0ef0dac3c0839ea0eb00a479250738aaa41c60a284c2a0df00a4836c055010541ae1478eb8a0d313cc20787fca0cf013c1e544ef890613bc2758554a0cb10343ef50638be6108c3ef5061809e125282fc04d1d191f7e02487dea0bb00bc792502b8bd2092224ac2932055124e2498494a0b70a742fa830b04c9416630987d4a0af0bfc82ac5e90495414e17583409dcf3b9c1a85051899640b2827c61304dd41360418f2d04dd412e3168288a09300a402a8f9b1e420202058c06d01613c460f08f10a08f017c820504580720bf41254f778866010414f8f76a087018c1918fc2a08302e43fd47a38f621e8a81fc5ff04c940d601d83f5206a092a805d00b015d40f61758397068140ee2a08500a073065c0a55037853e0104036902aa06b3b643f38f5ea06700ec2f5902f05fa40c63c98711049540be26583bea05b17ac7898eb7077d40ae31085f520530a2c14482651d32098a0bfc17f0dfd409e30082628f370714385cfbd09ba1c2c3cd502580d6077c0554ee19e0e178477050238b0a13f2810c58904552cd61a3834306462cd27eac38d0ada085a240c03b1faa092a23dc47b0a8a120280fc61900ce1d9a80ec62d02320a2280dc2d50c4e3b1a405c2d5101540661cc83409f7b01947de50178cf63c7435587c30f1d405605c86151f51404e2c890118ed61f3a7d9c0611f653ba60a08ee8a01f0bac18a41078a92153c2504105820e0014082500d8a9a154c24e500b8a5e02aa39ac5e3017200d4068873507791bb62b386eca0131cfc2cb4f9d80c63e72803c7790e793dfe3f28f171df10f5e30583d70bbe3dfa3e5c6490f9540162f383bea0070e641174ff79fee040a800c0430be60f227ffc54b0b593ff61cc82269f0f0c8c7c34ffb85da052a7fcc29900da02ba7fbc7310e0d3fd62c182289fdb010c0378fec9fe701bc3f74ff18be60f2a225c44b018d3fbe63885549fdb0fbc2de83ca9fd716241144fe9801a3f927f3c5ef0c7d3f9603588049fc7017c7dd4fe18c4a0fba779c0611de51d9e3b38ef89fbf17e41e44fdb828220127e2c5490a9e12727bec397067d3de606980249de73be430c87669d5b160c7434e938ad208523fdc1030ff609ba3b3c79f0ece09ba533cf090b023f7a405c6270511201e2c08f64900b06d40dc83991007162474347fd8c5a0fba3f7c61f07dd1fae74f8fc4849b08c412647e383fe3a4a3f0c3fb14cd1f7e1d58fe08faf01547dd47d580b209ba2d9c0630b651f2e1d58f7c8f930e947bc47c784623bca105c1fb0415087e0fe821e8f8b15b475642478462091a122c2310489092e118824a841b07ec106420983f608221e0c3a30781088e0fe8222843b07f410e426b846609aa1ecc3a507b109b6119826c87b70e941ed478987fe3f6a3a7c7890e9d1db63eb876c8efb1f5c3ea470f8efa1c3a392c77d0e49111e3e584468e1b1f2c386479d8f961e72399c7cb0e651cae3e5872a8bdb1fbc2f647ab8fde1eaa3d0c7ef0f411dae403876a86d7201c1b547a7900e1e9a3bcc80b0ef11f0e3f587fc8e1320143844727900a1c9a37fc8030dfd17b63f185ec8b771f842dd47c18fbe16ea29fc7c90a7d1e8e3e2853e8ef31f0429f476d8f8e14fa3b5c7c30a7d111e3d1844686d71de41b542b18eda0ac2384c76b0561001e38480068e0f1c1c00346ff8dfe001a386c70d000d1c3e38780069f3701847cd4f7580f23dd27b6c1eb1ed93e360338f8c86730fec19c428d84760a3279cc5e5049113b61d884ec9df3019c79c470587561c12771c3ab1dc53bde1d58ef89daf01e476b47458c423bda314c1ff0e89052e101814a851308ec144428784760a1a109c1ff042508560ff8214843707fc10d42678472099a132c23904c9098611c826084c708e4131428584760a121e3c3ab078d0f361d583cc87df0eb41f742f5847e0bd2261c3b1098508a61008228845f080411742278402089a1e4c3ab07910f161d583c4867701dc19d44fb8c5213ea77ac0771de91e3603d878c9db70eac76d4ea78ad63a9a7f0c46b07913c9e1bd8377067d3b260c98024859f0ffc79342718c1a08cc764827085930b241b882ce9fbf151425041f1829a07c27bdc3ff1ef53f7605c81029fb700e47bd4fd9823204e21a2c41d075a13c41a247bd8a82151424e475d8c161d743de8f5e9f0b17e47c24e99872e3a627ebc14703713f5617b81768f2b1f3c2c747678efa1d9a3aec233074a1d743ca827107b20c8426c81b89fa7112c23e4fd1889211f27e7c04308523dda793c03901fa3acc7bd4ec99e4e18ca19dc23b06763b227e6c54f0a0d3f2e11d83310c560a1a7e4c44909353e5611d8f949f8f1f3c3d7c8070f5d3dee1d185df1ef53ef61d28fbc9f8b19fc2aa814909850efe1d183be9f8708cc1384f9d846618347ce480180ee08ec19d88009f83182c1eb4eb984763ae27dfc11f00493ef626e83d89d730cbc75c4fbb8c1a09ba7cac62b1f293ed6794808483cb07947da4fb99e5a01fa7b9c7670b761df43f04eff80f23dca24ac4950aa913ee1d6807909f60fba251c5751dfd127e24f854b09453c7e2f98f1e9f6f) (ReplayFast.packedGroup 6 0xc0463f86cd18f531f663e8293052e31b263ec9010c360dcc1bf82cb04060814405828b18fa3b9485d874506ae0fc46068c930e6b115439a4c7d8c360a2c1b9837f059615342a88c6d1dea3e5461c8c7d0dbe31cc28084df03920d7451f517d86fa15447ca830d0d0d45e6267830316b145d60208c4ca2e745cc0278043179145ce5e7804118dd45461978f70a123122c6634cc5840608040df81cd038231b461c832f036532de2bb9150994f009c2a9854d0a8e154465380830002016c02b81d31fde30e477f8c72994f009c2a9854d0a8e154463b90b500fe302402d8fef091636a263bc1cd03a6071c6118c731872013477f8c6f07ee31c25fec205040245f25edc455163124063398c64911b188414444f189e20d02380cc6306e60dfc16585470aa60814101888d1dca11fc11c802504821c041bc917517b52236380837306fe0b2c1018379040a329c480916f05b208ec012888d196e0eac22a8c54911b07fc4468bfd18ee03348bc4cb78ce62ffa653c70106e60dfc165855304060de42a3820508fe0eac012823b17b70b648b74903840a080425581288e030de41b9837f059645cc38082d722dd1d9e101820512051c063b3837306fe0b2c8b985530a8e124423e84970922080c1028ca712022f6c1d58ee5190a32c40128da90c32019c2e28f3907921d441f88700994f12445fb4c8b9e5a020a481c2630472170c012490184060814480890300492f6e5fb8455193d1d9e1b9837f059645cc101820519161d9c01282390b8a23446628ca7212232dc30c8bfd047231dc46880330b8a460c1e483f110523c940538bdaa307154c2a3847d095620a2848c5530a8e460c84883c8a307104c20882a6998b322c11c8c7717fa42e43a88787198a46042448cb6a3031864033826e8ecf0dcc1bf82cb22e6322c5fe83ab075a329c65b80350c32019c3b38c770bd63c4c66bc7510f0e09ba3b3cc8b075a32dc30c83ab194e00d42e182630ece335c14f8bdb07ee3c923b3cc8b075a32dc03386190756329c1fa8766a2fb04bc09451738406081411d802507560eb42e1917317fa329c65b803522fa31dc131829105262f6c66b840322ff182c792517d8756329c01a9179a2fa335c1d58ca70bd600d41d68cb711aa0a645ed83f722f145f641683ad196e0eac65383f50f8e23fc46a8759014e1c8c5ed805b010545ce2a38553075611fc481917d22e6151c2a983ab08fe240c8be837322f6300a8bec3ab06e6151c22a8677194a32bc8bdc6cd0de945e602d90a6a2eb170c1d59175120611546378263052645de33b8ca4a2eb2fb4131829322e719dc5fd51718cea2ffa8b7c203040a23cc4778024a2db021485a805b17ca122c5fa50838c5a01ec841430d861a09823c1c32b073e1dbc3c1516b847a08ec16b51698aba433a8b3ceb1008a44ba8b2c1a7035a00928b1c57503f615743b546a187560ebc23b46998d321a842ec51618732161c0d7822aa2bf0e640cd8226a2bb161c0ce8228a2b70e640d58226a2b31ee42c951578bfa417c1e5915581da086a8a9c54f0a9614028a8c21f229f1d1c2c8514d90123a0c892821f0cca03fc2524e5f8b0a3f342524e4f889211fa69ace4f1a6a0fdc72f514b872a1bc22d4c57f0a4216a288ac56f222944be2b7912ea2930d948a0514782d60c6a8a2c5ff04cd450e2b78e94a28309d415142df8d12134a16dc2df06ee0b6a89fc585032e14a42805121871a448289ec2730685088e0be80ff044544ee13991399e4e0b6289bc6fd0de544d60d081f4a267203c37c513181ce3ac2897c395042d44b60738214a2570fa47b2512980e60a12893c7ff093d44962be86faa247113c063512182d6084a7c0c5c91f01447e2b4831ea23b1a0c2614ec5865e01dc7624ecd81fe3b3288dc56921bd44662558138a22f17fc2fd86f4a22b0e5437951138dfa16aa888c44908ed443e296831ea21b1bf4885c69d0de143fe22790fea21309fc7aa51078ad214b437e90d4a20b046416b44e98f6e13a2881c17d03e1440607091009f3314b47cc510181aa009287fc10d018d43f612782a2a1f717e41e550f98d4605f41a150f784f20cf287ac3930dfa43ce2b386f0a1e314b4877c6fd21b943b63b7874aa1d7189c14350e9872215a486050d78ad2435a873c24f21ca1ba416350e5849e0c5a871c0e51d6143861f385d8a1bf12c40dd50dd8ace435286dc509063d43660398024a1af14b486ac5810b55434e2c084b10ace16b2868c0e9059543161cd90c4a19f055410550cd86f60b1a865c76d102543262bf85210b55431e35486f8a18b045475650c3822a0b723dbc7b7102543060728f46a17f05f43518340a17b09cc16b50bb8bea0982790c05907f618640428f2107b142e62f582489ea707647a950b78bea01041314ff3883e3fca773d05705fe3b9a85ac05500fd42ce0e6904521631d4c00050af828207740228176a15b00ec82b8eb71e3942ae022817903fe08442aa4e8980e23a22854c61904dd429e7958248a14b050c17a50a380e6406a850c02d1e5641ea84fc1d30001427630d909b8bea18fa84cc02f03a63ed67da8f1ca00b133c802480b80e6202a84bc60d01f9083e022820f02f23aac7bc5095817209ac849c101030e1c0a848c48908f9423e0158401205d423617e8244a0cf1804833508b8bd20c0c03f90898ea6))) (q (q (ReplayFast.packedGroup 6 0x338e33a8c64989319d46544c258e3a01fa0bccbc718b631246718029184a05e4762d17f197105e66128bc702f2316c6248ce3040a080c11c83ad004a012c1bf837909163b0c762871b0f0e1cdc66884150cea306402a87d7191a18b43fe8ed709b23d8660c8c31188e1f5c09f81c1191a06441908ec699a319d46684edd80aa015c60a8ed718093b16014800120de020c0df8c1500ae42c46024cb98cea32e2612cbc718b631246718c250922122460880b900aa339e837871b0e5a040a612cbc718b631246128ce3840a080c7728bf30cea2ffc0178ce29893316c5e3867518922fb45ff802d19c712248bf8bf4997b2fcc198c5f90661312633a8c5b178e00a4624848918c9323e8588c3c989345fc31885530a9a151c2a88fef214219d402c805500ae32e46418c11187e202c80d832f05593096014917e983f154c2a6849a97d302e47d9430f80c23ea20bcc203040a05e41878bbf179e3b945e4907b0cea3b645ee87e7040a080c7728bc90bc23d7c671430f861e31525f3c489193919f60df81cf19ce309a187c09b06fe080c1b981ff040a3b94162830f17da1784016867d0fce1fa476c8723049645b417b81bf0392073c5f48be7009a3d8233ec20504063b945f685e10cea3d7c5ff8bf509122fda187c5f9061e08141018ee50bf219d463c8da9066311a404343139dba3e82187c02920f6428433a87550eb2001402d87290e4603442288663184a192465c4179813605e438e87231d761fa433e80fc82f305e418985df061e3aec3f3867501fa3e847af860d183e30945fa8cb9197a320c837833121463042612cc2517ee331c837849718253096244848b17fe41bc60c4c1f993632542448c96861f00bc1d987891e3a31440008083037e0c3c02c81ff191e3e8c612430f8106016c00081c9037e080c102823b183e0a3c1878c2900a24612187c1ff04020c3a60fc1ff0402000404181bf0392016c60f830f9d8a02d41878c48983f30a475c8c1e99cf080c0ff804b02e505e61898bbf179a05e4304860d17c22f2c7ca828f179241ec3ac87910cf905e601a85df040607fc31982cf0fce2f0c75d8ed91e3a42e45ef8bc9061e012c0bc43138bbe080c0ff8ce70c660b3c3f387e91d763b64391909f177e2f0c01a90b91e3a2f245ef804b062605e2673c6070c16461c38e8ce7213e338a8c3cebb0cf946161d68024a2db45b45fb4ce7a13e2f7233ec60d0c16182430391870cfa2f74671cbd109122f4a33ecf8f230a19f466f8489199119f633e86e919cd19f62fb867d0d72338c64891898c923cba8c2ccbd230a32fa8c3c3ad17a232f465f8f8f230b1ae465d5177840607fc0b951738bf232b2858c203040213cc0da4fa18c1218ca2ebc203040a17542eb4cc58bf21084656c469079131f602d8c7783a60212611c203040a3e825edc3730a8e1b4c36c86f083c7080c1bc837d040206d40de81e3067d24063a9807e8e0342c479c409b8136318a0a7c057038201fa04dc70106e60dfc16585530a8e24040a78bdb18ee308c021847f18fa026c6568c9f086245da656c455138531f62a38043007e154c23f8bdb18fa11545b68cad185a33146148489185532b62658c5e98fb010c62a4c2386e60dfc1658701029e2f6c63e917308aa2f3c6118caca2e7053c480870106e60dfc1658bdb18ee2f4c63e848917a22f5c0138cc522e63ce48c1c7550e5245e42488bc0a2f302e40684cc58aa6151c1d983f308fe2da263ec701029e0dcc1bf82cb17b62f4c2a98547198a0ecc22a847f18f933165e78423195b19dc5ec4c7d9202053c1b9837f05962f4c2488133138531de1b9837f05961c04480814f178e2f6c0218c550a8e154c021847f007e115463e8c2b08aa151c2a9847f085e12245b48c2907ea30bc3698c7698fb316c217848916d231f4653cc5907ea318263ec041007e1b4c0ff8a9b06e60df418e8cc516ad2f6e5df8043008200fc33b8bfb17b61b346014bdb97ce2fb45f9837306fa300418e9178829f2fac480870117b631f4653814f0cee124460b414f80b60e9401380b90cee32b4652804f009a31d461782311e721d443aa87590dfe1ca439180cf029e01fa656c3f70e69329e2448677196931f65ed867719852f6e5ed89010e02151c1b986f50bca09243ac87230eaa1ca40138c7d01a2001405c90a700fe1b3436a86d319aa0fec0e98c95092e303263fccb107f6330263ec5e5004e329c61183f108461044853805b1961308e2288ef697b71c04013837306fe0b2c2a982030a8e08146118bdb18fa3b940258255053a11fc63b8c7f08aa324c6408c27039a016403f871b0f0e022435d8cac98ff07fc54d8b5718fe33160af8b6c98ff309c31e86d316d210046164c7d80fa0dcc2a382a30daa1bd25edcbdb18ee1b3463f4c7786e6151c37a4bdb8e020dcc1bf82cb0aa6080c2a382051dca012c2fa90bb08fe31dc5ed830d0de92f6e5ed8c9298ef0dcc1be83471989308e480870106e60dfc16585530406151c1be820518fa0d1c63b8c231dca012c85d847f198b0c6458c8ca78d9a11546574c238c360a2c4058c090172308a63bcc7d12021c040138293194e30246d480b918ee1c7439380d108a2115463784231ded329e2488da898ef0154013808318ee42d2611c0270642329c38e87210e4e1dd4068845518de01346118cc506a2) (ReplayFast.packedGroup 6 0x1544126847904c2192433182c50472176434a86870d821bc2130c029190a0164041871b0f0e413c663424d80a22f641bf820306e608147728411058a0934130805919090986642802901061c6c3c3820504063b948278c79214e2c5c2f482a30daa337a126c411092e04dc4e041e9826626c20dec029205905fe10181ff00960c2c0f4817080a305e4630817f01360dfc101837306f208142f78051058a08e477281bd177e2f745e7824d04c22f4419c82510526009416c8be30c2e0fcc36c8bd68c2f2fa448e864117810ce65ee8611040a080c7728bcf006a0dfc1bc863f07e210b45f48bd71782190416c828b06420ce45f086c117c50ce631f83f109b6405c5ef86d520fe2f343c58bc2849b08141018ee506fe0de4310861f0c3a308c16c804b197e2f0c5f08bd1179e15342a88bd709fa132c26d8b96837b06f40bf85530a9a093430f84a4849b06f41bf817f06e60144162809b0bde0984126430d97de32346418be91815098611c8203040a0eb420b802504a218fa0dec20504060dcc1bf8051058a3b94245901503790926014802f17e506f6245820504060dcc1bf8051058a3b940bf8c5518b200bc02d8f2318ca122c62c86111f2d01460bf809b061a092402884a706fe0de40de82d905ba1d147d98c690db21b0419c424d8aa6153425241bd80a2240c09989ba80a30dcc2a381bd0de21b6c04d854706e606f43788205040617bc33185d10ba60094013830d049205fc1bf837906fa0144126804b04c2095416c86170d820cfc5a48b4b168e2d145a68349076a324a30bc3f1085a105c32087670ed21c7438d8ebb1e2e1f5430b867d19451f5665d8cdf1f36306a3b4c0830faa016c64a476780021c7475d876717e6185c60047678ece185c6548c9d2092303a3b3ccbb19be412460d4617a00a3e3c616405181360dcc0de8205040617bc33185d10ba60094013830d049207fc1be8051062e1d9c05a81bf07e210b430b8c6f18e631ec0008f291f1d1d9e1b981bd01360c3410282030bde198c2e885d3004a151c378802704922f6c36086fd067204cc25c4617885a105c3b387d50e3a3b6482b8cab217230020dec2050406026c2f786630ba2174c0128027061a09240bf837f06f21ba40de83f1085a105c30b864105b2093436a87670fc21da43ea47e198f231c43edc6111e491f56041800100b6074c659476998061c7476c90b9195d1d9e5f88c95192631b402d85eb214d19061028201095e04a230bc1bd082e15340bf8553094906f604d86e9040a080c2f786630ba2174c01280270b8e0c34124817f0aa60dfc0ff854d06f20df436986bb0d3a1b540de824d00a202d419c82dd1d8e0d040d187ef09490ce62458fef18ce316419c8c5e837b026c186824902fe080c2a6837906fa1544100833f0c2e122c27e81bd03ea30dc62c87e118bd185e3b38ce1191a306430b86408ecf32443098c1d0c8301543ea86410eca02e43918bf917e61004041464180aa1fea186c5ef08d2108c1e2424982fe2efc124809a85d33c340684249979e17bc1bf83790492093416c82e9053a0c3482d8bdf1786133c5a642e997c61ba45e68bcf17be09848b7804b04aa2f0c267830116fd09861b9837d21761d9c0258318849b0dcc1be8621052642ec3b3828b0d3a012c1ab831884932f742f78bc904921144331864105d217bc5e482610492114433186410bd608c401a83a306e60df485c8751178a2f345f186e90ed22f7c18b87db05fe18441268bd1076a105c5aa4bc58a9a154414b8f9521021b7c5f08bc50a022f5c26f8b1c8ed31ba45ef867b0d822f82174cbc90bd608c41d18bdd06fe07e40ff837917960b6430990b916262a4c3a882a301961e1c3ed83470ed209b4174838720ed09865e486050c42187c5e58bd100ce335c85c42498bd609841244cd38db61b5437842618bd600d43aa87590e521e448bc83bd1782122c6a88bd082ff026c324817f06622f642f7808708a2334c1308fa9177e2f245e790b90066460a7d4c09b09120cc47d4901597b63fbe7f783fb07ee328a7f7cc9d080232ca7d9c02d00522fb27d4c09b0bde021c253809b0c9217bc0438cd30476186c1b9854706fa15447d486f10d821a1c2ec84ab10813ea634a88ff0bb1098630d829304c1334e30d8fa297b305e4630426184720dcc1be876704c2004402586990bb20c648be8fa282ff05e40bf8c608673016c791833882ff2f1c0bc837306fe0b140bf8fa917b2122404d86490c363e8c2488745085a2fe46598cd3182a016c80a4fa98c36026c324837306fe0b142fd82390a8e2f647d48fa30de21a5434e85d90022421a7d4c4890aa214242a684fd0c360dcc1bf82c5013617ec11c864906fa1b3434385d91f461d1425784ad10aa213c285884a9f470dfc1bc866f09220b5a5ecc3730a8e1b0435d86f082ff08141018ee5091205fc5e88bcf17b235461f98bd7197f1b645f1417f82fe0fdc2008cb519661b6465f417f993a32941fd8ca30db232ba0bcc09b06fe080c1b9820502f2338c0bf882b1dca0b14198482b891220ac20183fd17cd20ae5e883f5179d05fe5e9837306fe081410181791f423b941628ce307e2080420283fd19822fdc6a88da9196208c483d84971fc21d443ac8137182613cc391882b133a02e402a8c4102fe42d27d0cbd30806327a76bc13d0251)) (q (ReplayFast.packedGroup 6 0x24be03c8075182631045fb8c8517e200a405c892e97e341bc5f54be38c9218943374be188d23b6a5efc37900a201d41bf807b05ae07a603e81e887c30f8421b4bd9808e2f6252bc4cd0602295a5eec04d22ed02ae0ec80aa97b317ec161826297a724dc0af88b0979b11bc7a04bcb825601425e4c66101e52f16004803d00a12f0e34e831c8c1b080c102860c978301a48064bbf8aa615347878050925f131438d4901838e0c8c85a8f2d04d5002e1bf837303fe081407a800b008e0b1a46fc1ff040a03cc25580fa8cfb04c401e80ae8baf080c102823b00f600922dbc5eb00763cac78945158aa607fc2a38205001603cc0248476898b08cc396878704de09ac08085b7030e1bfa25bc57d043d1016663904f19090a6e742839e84e3100c2028ca2814301ec825409b8a2a060c621409988aa45e2043c1c909ba3c82028c09b00a2316c3c884b7010e029c050837f04060dcc1028099004a08e416288288133316c02880870832026c3c884b70152029c21883f106fe0dcc40d8c5518c231642ef8099058a20b204cc2910536313c6288067069a09c2043c09b00a2316c3c884b706fe0dcc0438099058a094c128824f0cb208e414f829b1846175c2ec83ad10be080c1028e9d125e3144051834f10e5026604d805118b61e4425b8203040a026411c804105220a7c01283ad0f22080c10284c510be3a72262c37f06f204bc16b885f1691026604d805118b61e4462a805118b6026c3c884b7010e2fac262845106fe0de401a8c4d21721d543949179013113162288c4d18aa00ec2f58901217102666038bfd0922122c16c8299194d021e62d809b06e60dfc02884c500820b1404c80870f2212dc1bc867d05b20a646718c608133026c2fb85ef0b7e16f41b9837f00a2131402082c518b61e4425b80990a8e12e437885a5013200fc020837f06f226ec7618bc111be3e8a472cbbf11ca0fd41ff8cb2978300fc020837f06f20b6446fc29511bd2efe64e8ca507f2328a472cbc51969237e6308c4d18b2308462a8c5f18a20fd481944c584060814262860d8b86171401244c58136014462d8791096e0dfc1018373040a237c01285d10c1a0a7c262460d840a080c46f80250ba2026c3318beb040a080c46f8025075a026c0288c5b0f2212dc2a9837f06e615341bc82c5052223943068c9d1902182c0338bbf0f2232042489041181d23961d68c89196a186403388e50922410460b48e5875a154c1bf854d06f22efa306c3ad06fe0de430682d9123a0fd465c460d875a0dfc1bc849105ae24741fa8c831822183482348df81360dfc1b982390ba613123c8c5f90086109465644b786fe0dcc25b8239058a234225bc37306fe014425b8041058a00fc0138bc31782316c8ba8beb18aa308483d87590f223dec62f842f162e329c2448ce2896f080c1028025075a2f0462d8051104e12dc46f885f994e315225bc42f096e0294476885f18be14644724bc587e6333a5e1cc611783316c028809b0aa60dfc2a683790bde10c431f861b0c42187c5dfc2d917fa1292480ceb707791fee01283ad09391f861d6849a8fab107c31f467d9376026458944c5858a198a0dec3cf183d05e6480908c80a301445e981bd1962016c3f08bf702f2330c2a9854d0936127433e8f93190a1f542628da88cfb01440de8bd302f219f466147e1840608147d98ee504911f56149880a8ed30dcc2a3863f19a60a8a33ecbdb18fd185e63c8c9b20b630c2262cf3d214d06f60bc81bd18c1093634a86f0837b081410183ad049a08ec012805101360dfc1b9837d0aa217bc0de86491e5e131414982c50cc63c541e187fd0d5a0882262c5ef075a1924797837d0aa21ffc35782218d2a1a1a0dec24d00a20dfc2a683790aa206f414b8eb920961ffc36f8f9505ba140480e8bd31982310466584df03920d744c241bd8cfa01440de82210db207e45e9422180a233320fcccc10802327a0dec051199a185c0de841b0cfa081410183ad049a08ec012802700a2327c64b8cc1213e1c7475d8f1d0d9a33220dec05117a601442a68553094209340de82930ed106f6028854d0aa6128407f8201049a1ff42a3867d08f20dfc0fc837303fe0b143ea817d1dfe2fac3f087fb15322b8c5b485630afa088448184530e9206f43b584c51981240e64981d319451fee63681d318e51f86000871d1db2315485c8c4c8fab15342a984a106f20df44e081190f1a1ad41a0478b85fa294a3b4d04b023226d23b3c54d0aa20a5c75c86c90a0119f6028824d06e60dfc10282031dca0b145e9854d0aa6104425087fd040a080c1d6823b004a0134772802706e60df46d48c2b0cfa33040e787671dea0c5464b82fd137a28d408c81a30f191d9e33e8cc1039e15342a88c410a02015c84586bb199119f677f8c4100ae070484586d3199119061bc837d1de23bfc1a0424d80a209345e9461780a22f4a130c0831e5a413a126c24d00a22fda126c051049a0eb45ec861f04c2190430b8cc68c830dcc1bf820504063b94162805106f2125c09b82d71375185e1bf820500a2154c2a683790402199430b426187e201442a9837f0a9a0de42a38205040211e4130861785b23b5c250433980b23ee48274261813617bc1bf820306e6081432486630c7e0b141288239004909360288bd90c3e026c2f783ad0aa60dfc1b9854706fa) (ReplayFast.packedGroup 6 0x424a138c05b01061c843ba871b1e2e1e1c38e8051074a009c63180010bde154c1bf854d06f2151c2a8827105ba0ab431080771e4a16bc2dc861117fe3b7c62390a7017213143818293210e04fc14382f70c2e0c840e3835084e301440398270855b0f3c854830c84e33e4c138414f8bde0dfc1bc86490c3618fc337814f092209d416b414f8aa615340a7866e84fb0ef475b8f12829f049424e4101884645ca013c00900a201240228101000209f40a78047004e317c6108c4d20a2315213ec00900a2012480a42718fb632320a7cbdb00010406000807d18c60404134814f18b50406000861f0012014402380450092318c1bf83730a9a0de41be85510202313c13884171dda3b0c7f3878d052e1ad418a86410a02068c156827d18de324c481878a84fb1cdc0e78ed484e30404000800900a2011c022804904e209f436d8ccc8e6f328c6398c990dff17ac859441b8bd64112198c33112f6055c4c7433182be05644b842ad801201440228c2084fb327c6158da9192e40cc660427180120dcc1be8ef11dfe106c36f83150c8230ac6d48ccb1882325c17e83271735053e30f800900a2011c101854d0aa2080420b8eed1fce0a8c1b286c906b61b7c0d985008203000430f800900a2011c03e8c6307e20404200814f190e3f9c118c6df0545053e200800100120fc43f7861f00a2011c0228049004e318c1bf837306f20df40a78ec31fce1e3414b86b5062a19041a08c73185a32640d182fd039a290a0a7c1f9185636a477f86df0bd6310464b814f0ea64112080c00900a201140248c27190204040e78231194504060048051008e01246378045184e00041f887ef004e0dfc1bc810103f21d9c2458ec31926303c3c682fd216a0c8484241019dfe30f402b908b0da632aa000c07d18c6040400083f11f0a31842018fa110563122118c1bf0382323a0f4c239008e0092000cc61020201f463181ff040a07a41d68001004e00bc016802b0bae098411880fb055a09f2000c1e9020200041388331075a0f3c2eb804917ce327a138c10103d200041d682710bae012462442ad8bf24192000c00103d20ab4198c489190a016424484971826322c3eb42ad800209c60f4833100aa020c38d87871f7609c2000c10103d20eb42eb8045000230ac33a8489186100060f483ad0bae040402380010e3a1c6c75d8ed90f0e1cdc3c482ad09121f1c6d442ad875a175c023804500fa0dfc1bc87c905ba02843c682ad065e18b437f807b0cea33446638f61082a13643fe47c981fe0cc2000c62d0106000402a81cf0dfe125c198c67506611bfe02a8edd18250cc62a9854d0a8e15448488ede86170164627423198de309c2fd8bd90586099c18582aa83d3040463181e90462009c017802d04c207fc10280fb058631bc2fc83cc846308c48bf8c6303fe0814658846f179a04b407d8c110586015463880830ea61f1a118cc630c9200243e4833108a2038c37f8ebb046209823e4c0470012038437f8ed90f8e313237fc6ff0f2e3f0462c46ff840a080402d805900aa320c60882d502510cc6023804500920804198871d0106000402d805900ae06fc64e8c2918e2320c61f85df2166454464a433198c63b641988c2718de17841258663060617dc65543319d76177c8bf8c2918e242cc8028789192a32ec36b8cb283d304040f48ec484fb0b0c6d4426188de11d464f41e998c6009c017802d0cea07fc1028ca918f211d40bfc2c301f50406028810100e607a41388051020201cc0f48c6302fe09f41308331005245c2198c05100a61f22130c05100a62fec6448cd90052098213ec05100120cc413e8bdf196909f61fe827c83d30404248817f02021bfc028807300a61f2c65a8c8303d23eea3e5c05100a61f2c5fd8c890052186482647cb80a2014c3e541e980a2014c3b2872303d2020a3e5cbf7190a00a43e4cc8b1f751bfe66183fd196107a60148bea820305fc028805318c604040f48cb518222fd405c8ce704fb32c41f8840317c232720f4c05100a607a41fe860b20ea182c1fe8be51e762fc2118c5df077907a660b8bfb00a2318c0048bdf00a600a4041871b0e5a3f72080c17f00a2014c631837f06f208047998fb30662020c38e871b1db23c5c13e83a503d20b5c13f82dd00ee09d40808c7517f6305c6228231214e02e438185af15a206241ec4101874a01440298fb301061c6c3968f171e66182c1ec87c918122fb461c80b9020206240c788db0dfd1f2602880530c16318c850905d197a2fda13eccb50f8e31c20f4c1e91f66318c0bf833122fe014403e82a704fa01dc0298fb318c605fc19880830e363c5c38e8ed9002e31d45fd8c17188a42e48538be90f9232942f48cd919ba1f2c66d43319e660144004833107fa2f7e5ef8cc2866332d42018cb1193a0cc465c4bdf87fa0fec1fb8ccf198a3292262cc091f3631e20bfc07d00a201ec0bf82a706f201d41bf82d71e662c4a0bfc05100ea01ec03c805300fa2f7c1558bf3091205fc2628c190cea305a262cbf10e361e1c13887d720b23362138cc890cea32320bfcc6307e22f841248bf9098a100c1388c81187a05fc3eb8c270eca1c8c0a744c597f209245fd8c451912329405c840109892fe660b8403181d2fce028800917e60fc403e8c63198643ec7d044c5898a333c38d817f029e30ba5f9c05300f6)))) (q (q (ReplayFast.packedGroup 6 0x24025efc05918ed2f6e1fd8c7c979b17ac81a43d787ea0f5a39bc5fd0e6d10a62b984289797130489f4bc98712433a5e0c38b21c92efe01b908c970b00e4817492f80be09ba158c23505611c2611a8708888f0e9c223491b8afa1be23b3c5810ecd0c2e1c7830a853b159414e491980f242c248bc4011f1d240e01c900491cb01ac7a948df872243023e2c07920d119060ff87c48613162432042618bf609820a1c3090285078e2fe81e28baf0eb42eb48db809e409a42fc56f229520ae14f90b68ffb10ac80047fb80f61ff23edc1ff072a1bd432d86550aaa12fc2ec47d79d0620242be86f9043a1a8c0be85008f97156c2c947c99db63e14162478b9e8e459c07b478984e63d523b4c579218d1d9e22484a909411cde1e2856d22ad1c862be8e831012087419386f88c830e6c093822e8c2f15d42c845b781ca44822a9c7cd0b2115362b9855d0b2114160d78ffc898b15ec0c1821c8903144c29944718b12045c74344678b22118e77d86f88853142c74d4405872e42f21dec45f0b250c360cd839906790c2e34e86ee85ab0b6416e80bf21b10ab61c58361049e4334872429d889212a423e428d809a43ea13ec56d1e8d09c6330817a84c3011c1618266849311242aa8467094108c623184710aa907e6146822a8287050c34041e99db212020f1c04d079906f62f98504829f17cc20883ca825b188414c863e825701ac0a081d903710256101820503d1023e03c84fb09e6078a013c4a71ec900060008bc7012a009c0348bca804f04ac631808f07e204b4037814f0766009c472414f98c604ac096806f0aa615340a78ca30f2212720a7cc6302560254047812d00da0234035806f029e1e4404d414f8a9a154409584ff06f20dfc16b8cb118821374593412d978a08c4028409b98aa317c1f98c58811f02545e28c630aa6080c2a68205011e0144096809b0ff60de48b5891881372f142a982030a9a081405387fb06f245ac46b408f86fe0de4047806d011a0b5c5924095812a01445e28c6304c2026c1f88f4108ea11440968c9f03f236a204ac09b00da0254034837906fe0b5c4d8409b825606f4028837900da0dfc03482d700de15342a8806b09fe08044e789b113aa267c048809b12f1009e0a7806f004d07e62f581f8837b318c5e2823082ff17ac01d81bc825705fc095806f178a01446318231825a316a0f5c0ad015e07ac152412b80022f1c124812b18c62f14138827d00a23e14156829d00a2318c2a9854d093a04641308230855b08042a9854d040a12745e58128853b32c41fa8c9e84fb2f04138cbc502562f6c631837f06f21e44096805100da01a416b885f164a02344e7424997b63182095cbdb0aa615341f8817f085210bc5e2812b196a092480f8c89093a154c2a68bcb05aa126a124c06d00d232247798c1682570924095827084c307fc10282608257023c095805084e3318c0ff8205177e098616180f284932efc1f8812b046307fc10280f508a2327c2ef8da903f300ec13e412b8aa6153409541bda00a0c0c818412b825612720bfc001178d04b60988bcc820300ec2f58f12804f154c2a68069094900066318001004e04b40bf8bdb1fde040463f417f804e0004631855306fe15341bc83ad0bae06f4028807505ae09c425083ad004e175c6318001025a04040bf8c810802321c36c8c9082ff000409683ad004e175c0de805100f201d4631837906fe0b5c138810102fe17bc30f83f103f218fc029807d17b608c414e8768846308c42008ca912060ce2118cc43120232620fccc0f1816306460284010672071c60a86df181906f609683f118c63e141d680270bae000403e837f04060de410281bd091601d424b81f9004a0b6411c823111ad06f663183ad004e175c000861f06fe0de416b8f5b0aa61534250812d07e2318c7c283ad004e175c000861f0bde01f40ff820508de18fc07d82c305461b7c36d8c5508023352096c02718c600041bf820303fe0de410281bd020205fc09683ad0bae105c24582d709122464012805300f2092423780fb05860ef2124c37906fe0b5c48b891b06fa020c38e871b0f0e1cb4124904f17de302c61d8c91055a1b6c19e8b848493154c2a685470aa22ffc6468edf212a311a0dec1bd025b04b462c41bd837a009c0008c63075a175c7cf8261080a0c2c62a83ad0bae0814101802504720c3401780830e361e1c827849704910c361868c80880b0de41d680270bae0dfc16b8205040609840128001123218f446b430d8b6e31aa130c1bd0002318c7cf83ad004e175c1bf837900a601d416b826104e3187c7ad4261993e10140178c8a849331e42db8ca8837b009c096805100a6006465885d7125d04b6013800118c604b4014817f17ee04b40168c4d18c6009c096802f03fe0814161826101f505fe016802f03fe0814080824918de11bc0bf412d80b6009c0008c6303fe0814138830d037a04042378bcd025a03ec16180830e363c5c26285b7181e3e6c65441bd861a06f22dcc29317b10b56102820105aa01cc09443bd98aa16dc626430d804e09c463180010c360c3402d80830e3a3b646318649079e154c2a6866f02323c9424e85af11be0b0c7898c4c861b07fc1028bc901e909c6631800104e2014400b85ef0c36006432485d906fa154411080170c36006432483730a8e1b040ba42ad8172) (q (ReplayFast.packedGroup 6 0x40c628e8517130540be28c8bba9f5b016c1eb4c09871a306c6048faca05b1944000501589824052813c55b0ab227d280fcedb078a1c142fe831a980b15bc602501d8be217d418b425584aa013418d501b8aba156c2ac8ac6863b013c18e430787160c1a80cc55b0ab2256234cc38f0d321bd280bc9730a3226a2233c57508cd11de2b5847690030e346048319062e08e460d462b8ada11da0fcc62b100207e2802c2392009038e0718024a02b0bb481c500d8e7e0832608c0451821401611d82a2a00317e41e24c018bf230027fec00b00a13f763a3821c9f9715dc8a7821c863b0e2c024804d06393efe1f785c909853eee0ce852709fd3ee60388073192109f6073827c9f6715dc2c98747043d3ebe14d821e9f5b086c012854302953ea62a784a49f4714644f84fa18ae6139261ec8091d060acc1cb8c3c9ef70d7405186371ef53e7e08b915c9f2f045c8af4f95873211c27c7c27322093dee13d82aa998b0d6c1398f27080904a60948cc496632cdc1a48b3098e70944639421381d605a41094129803600540944f738cba1a6c3774f61824a0b6a7a4d12f02c63d248af4f538ada05a47a94ec7832a3b1a7acc3971d7107560ea821c9ea703b410a478985e21e227a4d167182509b60d78308846708cc7b9826c9e871ab425f84fc996b047465a80249d5710bc7d7478986b61e22742c5851d0a2f9a62fd12f22ce05da621c52509710cfe1cb82730afa1e24621833e8c8316240ff8eab0ada19042248ea118bd09c61c98270849b0e4c1264f3d87260e0279dc4911fa13cce1c986611d2e3a9a179c2f3067d3cbe139839718ed3cb614982da8fdb09cc1cb87ec9e571064056478385c61e0a794cfad05451e0e1a487829e470ed42034f219d06202461e4f1589721272787c6650ded3c3623f82cc9de31cfc74e4ee5869e32f45e44edf847208ec1524edd830a0cb276bc2f106813b56202837b0f113b260cd913c9d8f0bc43c4432d8d520cb43b44ec584fe0b5a761c2f107013ae67418809187e0dec61e4eb78d6a068c3df80a119293a761c4856102be082a74dc73f04153a5e16582c7008e40fa349c38f22151a360238045062916c634985b10d193a1625283dd09713a0600481729c7b0e3c66486f484c703e41314df38632012c18b4df18026002407b401f803e00440794d518e421cf2673c57d0439338e1cf8e850f19338615c80db089531ae1ee858518d5337e33280ff05b5337689382da84bf05bc12f831a989f313c37d4cdb8572448a16cc23d04760b6234fd0ed0655098e18a85ff04c51a5e175869f0d2e2fca335c66b0cda176266cc1ab034a009266bc1270612334e657807705ad0ca62be891b06520872657ccaf05b9308e2b6838d18451ede3db84e499a313042aa4c5f8b123a7c62f4ccf8e961cec0eb4c6f8942127c22690e092c70e64637495f92be258c0124c3f8afa3a0c4048c3e8bff0c542ff83188a0f1a8c2834ccd80f206e263ac39918e92fde1758bf6999705348974cc9862e17ec60641d58e961cec0ea4cc78a7a115a662c0710365330e0248f589983161c11747178e2e204a65fc37506c22f0265ecea5073d32ee25c8dec99730acc1634cb18ac232c265ac1991fd532ce2b083871963055c1054caf8cda0a2c16b4cad833e4422183c37b060e0b1a655c69d1d4d32a61e6907900920b12653c38b04b231ca652c011004605ca651c6270cdd327e161831698871a8c0be8c428a97152c64ec0d9018d326e08e8fea993312fc35686970d0d31062be8c412249325e6dc83251b913256294850299270fd46934c9185d60cf2647c3b51c99323611580711d0d322e1c5816f01d6084a644c8090ed1321e2a08545094932162c2849a990700f40564c818af61da40c78c40861b37c46f986711bdd0c1618283808513066c18683410c560a24039822698ff0e2c12c816f062931f60be852903e931ee03581b898ef0acc16b87ed01fe199463b84b698f301b41454c779d02449263ac1ab21ed31ce07582c498e3143c74d4c6f8d6a06bc1a0478d8afa14da142cfcb21d61e34142912900ee397a636c56d1fa131ae7e284fe946328c41a68b3698cb09a416d4c638d46246a630c3871541317e08e8e8697f716143fd447f889211fc5fd906698b30ddc1664c4f97fe2052624c3dd093d311e3ff850287cb06841f28502988b0ed422d4c4392363106740821c987f246c85f821c981308fc6044c3da24a3b3425b4c3b833a0c2261cc2b7070130c61c5825b0d3e0c5a617c1991d91048e03480ae823b048c08e4c2d824a3efa615c20305da3a5a609c121182530a612c816d0635309e7128d9b064638f2611c16f22a9307e12c8f42983b01dc1444c1b82ce05bc0124c1983360c2260bc38b06f60c141624be58a4a2f9260ac37b06e20c5a609c11b004930460b28024981f08ac75081b88d0f0bbc3434c0d862e0c6402582629817242c48785d898130bb40124c07809210fa602cf47042e01147a44bef85de0e0218ecbef06391f861d787e098070a6c29b4c0180920f325ffc719073d2ff67458fc297f7129c7e84bf9872203c41654bf787320e025fac18f0af608725f9c5d90d660a0419f4bf185d62f025f7c37b05991ace35786b30bb12fb6175901897d70e3410b4be78b0a12825f2c3dd0a052f8601b908a825b10c4096490180b2) (ReplayFast.packedGroup 6 0x3f678e8eb301f91c2e0e5870a8ee70c8426c812a8ee3016c01581cd010913c63ff84f10ff51d867d880848c871ac427e42338c8608ca3aac619125e1d4e7458100815f01b40208291015d1b260af89f08d1f177c1fa8f5e8c3b13242f3868e8b6b136c30a86aa8b67019427183da89f7186c31f44f58c2e09ae22f839e84ab0e3c2b3910c849700dc82a409980d600fc3dd40638d82367c0318099053236e204cc09907e2092c36486c70d82095467d8e57214634fa12ac6c10d8e026412a8c271aae34c212ac6c10d76092c1f8809900c61b1c6138d1f04aa122c68883f1005e100469b8e771c5642d43a2871d1c323b6482b42559cb6388c6928e4b0e8a122c7068d63005a42d4124c75320ad018e36080991bae1b0436386bb0496367c04c806307e20fcc12484fb1bc5092636086c70d76092c6cf809900c6100412a8249053e344212ac6c10d8e1aec1258d9f0132018c1f9840104d2398c7368da31a82122c19181cb1fe6122435a82db148a028c4e642498d821b1c35d824b1b3e026403183f30992095446e8d9705fe092212ac6c10d8e1aec1258d9f0132018c26485e70802095401d82ff20ae09243a887571b361e1c3fa848b0d1e35642da892e84ab1b0412582691b2236a468b832309163fcc24486b505b62e22031c26907e2395c73b8e6700c6309c69f8e6109f6122c6ca8d3680c70a7c70c803b20ae1d443c3806309f6398430c8067125e413c7074063a0ae1d443c38d9d0646018c135409981321b046f6424983960c8c1a8877104921e1c2d942498ee61dc43f987870ea902663b083f109f6367c12586c90d761b1c3608099029e335462581cb19ca0954026804303e6295c619409987e21d84243848b0c3a0264004848907de13d41248ef6813302641e5476181320fc43b0804307951d863b086c10d8e37e41fd8de29c1f359c6d0c4911ce91d863608d108e5324bc8bc87290ec1367e1f880990c3a18fa6cac401005e38ac4808d9c9aaf392c2008e609a6f359c2008d629a3f34dc73384011ca1309e6138d3f07ee395a613c3f307f6349246ece0f1c31236646e834911b11a4603480ac8c77016404145db8c321a42125c6c10d92372204cc5f30bde17d436486bb0d82092c3b98ed90132390c70d8e591df639e204cc6c10d761b242ed85f50be642c404c824b0ee63b646138d9f0c763832613ce0f0c760fcc01d8e3920ae398a31dce351cb616c617f82468497092c04c90b10be617d436486bb0d82383c6eb83f31c7216c4731424b8132092c31d85f30bea18e436486bb0c3a1b047f986b518f2355c61387f70e22347a6abc4fb1c6a396c7068d951aae388a613c5f50d82309c3a88d1f9a3e367e0808da9091219cc70e4d1f8bde17d436081011c35309e3c38d1f0c3a18ec1258ff30d6a31e431c86c90d82309a6abc1cb06460bfc1a84c2789f619cc6ab8c271b4212246cd4d579c4a12247174c2789f6018c1358323184e12247224d1f8f0e187431d824b1fe61ad463c863909f617cc2f785f50bb61b2435d86c70d82390c70d909f1c5a39e46cf82ff0eab1a3c2da9042813317bc36386c1013239cc73384890ce639d204cc0990d821b1c73040998d821b1c30e86bb0d9218e42fa85ef0be618ec1258e571a3e1d443c387550e5239cc73b8e411c3200ec7338099016606fc773832118f246047154099826204bc6ab80991acd347e36086c70bea17cc68f8e56a16f384471f8e711df700ec82b4d1f82023862125c5f30d8e1b041258e570d821b1c1258d3f0d821b1c36486392162092c720863b0bea1aec01783f71c32428c73b8ee706423bea125d0b10c7617cc2fa86390bb61b2435d86c1049642dc6a08d171a3e16c601d84c905fe16c482b50b78d821aec36485db0c7217d42f9863b21623494125c3fb0802383472d8e3503a600b417f824b1dce1d443ab83210f0e1fd434585b51b9613ec3ff8e232086365279bcf37049542ce17f8e54a16318ec31c86c11ee62c5a854c50b0a993bee73084fb0ffe36741918e2a9a2b15dc2c98efb1235344e68983f31a29427e84f8e7888c715d42314e81802a3a0267dccfb03a6100471a4cfb9a4a347c1f981cb1a6213ec67d50a387ee071c73084fb1b39427e73984c91cb116c679b85b0a12b1ee42c74e0f9c1e0fcc706509383023f2a848c6fd10bd3b761718edca11b12b4784508b8d3a4132843c55d0ab2265a842c45f0a6542061c4820a9d7f0e6c75f4bdb805a2f6a7b9c3931ee53b1e1ac8ec6a0f30e248b44cdb823e336a3edc37f000219441b982ca8ebb019c3ae42d98ade1f6a16ac2d905a941de2be914ca0df0e2c8734b3582fa2cd2832c38720c93bf62ba8efd0b2141a618b905f06293eae0d18faa8e2f1c5c2cb493992a224e464088c08a23144428b8966a0cb32f4106501582ca40527d4c58509fd15262a48fa8a0b301e41f74fdd9fba164a818c57722b130063e7859288eb11d46004fa3a0623e8a19dc33b09f92cee2ad855916750c7618e83c6a0a316f41f7504d871e1bd2231c4630b25412e1ba836d062d03de00d800d01ed41260a281729c9308e47244c1f87160b1c60f82caa08b15bc37a43df87be18ba5fbc20117ed3e8e7d1897ea0830b0c8a3503f8aea164a81cc3870419392611e82c69a47392469183f51a5139261fe84031c9140d62ad85591721))) (q (q (ReplayFast.packedGroup 6 0x228a40bc27d21c6205a42ac5890bc908ce1d683b10a52161c11945c381ce11e22d8c6a320a509be13788b110aa438c487426f870e09bc2d8820b0e7a1cfc3c085c310a917562978cfa8b8717442e585c30baa0e7c605892b11da0acc08c822d080a233c39089468feb0bac3ab45b18ac225aa137c7f504de16c2420c56d01ce086a40bc66322291fd666588b08ec715b489647578d3a18761c7831884df21543b1861d0a5e25541d683ab0eae372c68183fd04dd1d5e30e852f12aa25ac0a684cf0eae44bc34e8bd28f870fdc6854757875a0eac6868ddf07ee374a35dc6c70551191e25584768c3b00144aa814d12d644bc458815f126e0d8c30e46458b0e3eea30ec855014a07da2f2c1ff0ade3a7a2dacea5041516ce1b0824f063516c64b58157110116be0be86a30a0516866fc8dd70996360a2cec50b0b2114362ba86f889ff15942548f0888db13fc002846d108113fe2b3908c84cb0a7c132446fa24a2092236c5810ba2172c1d683af0962127463485a087ff0e2477242478ace0ebc1d88246874300640088f4100a1091e100846e8467067427f4005800a091c1fc8233075609be2da8dd0848f0eac11983ad1b9508ce00283f307fe0eb42da8ddc80c7160c2b485aa800b3794031850d000a16cc14f8e190a2208cc03380630756395c08087550ea2359c3c3904f1b4108ce03180050a1a16cc14c8e2a80c716cc36086cd0a1a00141508299053e11b428883ab00c61864033859d04de1d7c76c82331c1638cc72a85e50b6108ce28680050b660a6415086c10a2211b414f86cd00c61864123806704de1d7c76c83ab0b3a0e842f181011ac2382470a8e170cf60c9424882331c2516767298e111bfa38fc738803b0f860222123c5110a1a11b400285b3053e0a6415086cd0d82018c30c83ab125e1d7c76c8247216e394a123c5110a1a00142d9829f05320a8436686c100c61864497875f1db20eac2ce85e5048e1d548598e328b3b143400285b3053e36aa031c3ab1c42387c7038e271c5217ac01d8f1305fe19ec031446f8b061552236c00507e21944000846d026211bc2ce44c78a82085a236c4c70c3a11b4228850d0ca2000400283f100220ebc1d583b10aaa1914323848d1cde355414f8ff91c2616bc2478d648c8f12ac30e45af806645e439587591e2604042d787291c41191630e84ab075e187423683b10ca200042638555091e37bc00883f1000a19947fc82db0cc226ea30ec61d0ca200041f8859c898f14441d584c68c3b14442868005075618746e78dab07ea0a7c6f7461d8a220eac2638005025e143428883ab1bde373c6ae82990eaa36d22cec59d097116ce1d58dcf0a220fd46f74511875a376a286c3ad1bb60fc42e585c30c7e0eac6f784c787ea373a223c6150b650016619800507f6325a002cc33000a2f445e783ad07e60ffc69586bb17ae1432002cbcf000a13642868c3287b7046466240638eae1fd434540058a2234ec30e896717a2131c1da8bcf12de156440b83ab075a348c69c85e71a522f541d0857500c63c1469e87cd0fa6185433d87790e2a001432386450cf100163ee87c10f2e111c00283da8c3b14441d583ad1a4634e41d683b10b0a018c27e4511979e14341d68bd107e634b42e185cb07e20eb45e883f307fe34ac31f84c9179e25ac28e887b06ca3eac68d893f075a0fcc1ff8d2b07560d240318d2f0cf60c9430e8d190526344a286c51112de14344b54bd7875a0ec48114bd18756340a5e7cbd717a20fcc1fd83ab180e2f3c2ce4bd197ae301c1d68d1117a21672688cbd7192f0eac1d684011b9530ce1d683ab1b9e376c1fb8d0897af2f5c619859d8b3a4372619cd33075a0eac72683f71cb92f5e1d683ab1fde2f5a5fec5771fb91f867c38dc68d430e6c74345a38aca1a822d0c5810fc113762c0855481370eb41d584dd1896026a26ecbfd075e0ec42ce84dd0b3616842aa44dd875a16d426e459d875e0ec42ce85a30aa92ff661983ad1bc60fcc6258df88ec7028c47645b587e2172c2e183ad0b6a1d8c6f1863f0d9a018c36c86db1bbe37846ed8dbd0cf61004682829f1b4e0bfc30e47638b6a0fc42e585c307ee0fcc3b18df91a22018c36986df1c0a380c31f8dc9053e0a646d78db9192e00ec7c687c39d16415a3b1c5b507e60fdc1f885cb0b86018c36686d90db634246fa8df71b82185431f829f053236ac6da803b00ce0c945fe90568b6b0fc42e585c3075a0eac6eb8dcb0c7e1b3403186d90db6374c6ea8dcf1b7619ec30a83fb1a060a646d88067064a3f0c3b187c30b69301e60383ad0756347a649c4031925347e69083f31a4d301e2008c069a2f08d411b836a9897312c62d8ce51bd933562578cd499f70eb41d58c558c7a02a421d4c3399f630cc1d5859d0b46315474f4cfb87563732672c5a10b363a7a66ac3ad075e162466a47418e821ec42684cd5822e1272634c1190cdd312e2d28c690b32167c74f4c338756375a603c3ad07560fec72343c1899e0f0201ec03d180d309e2de85c70cc518762f4803b1e6e18720f2c06d03c9015e02b802d038e02120b0c4cf12060c040b048dd8b0616aa26ec8dd1bc9136e26d8d8709be378226dc4dd09b6363252bc4cd1ae213246bf44cd899a132c6e949f18bca3c4a46dcedb01d2236a46ecde707f237623ddc04f0bae420a055c06b0155) (ReplayFast.packedGroup 6 0x212e7418809096e1bec07f86650ecd12d62b284b50b5920ee0248475079a17f437a4005800a3a22400c00510011a660028698906b0014604482d800a3042413c005183520960028cd8903f001465a481b800a30ba408c00519351fd60028f488d2f001434b466b800a19aa3d8c00518dd1ea60028c2c823b001408e474d800a304a16ac00505a91c5600291888def00145f942d9800a0b62359c0050d651a860029164841f0014107468d800a440233cc0051e7d05d600281748bb300142ec4025800a0092091c12f02451796025849484cb010413245d583ba3ba22e8c043078d07a60a081d9007e07a22d1c349073d16861a68ce28b3b01b414c81e68a23070c5288a17031e296224fc131190512360a28ea106da085a1d6c34f126d0a3623e828d1e150e86002839705660bac74c8c2b040a1f6c34680251f723b12187c3e71cbd038e1bd83710629035e00280d701c509be00280df1ef108ce6c28d01038235ba04ac0050bf64622011c005012a0142001c30f00063c9200fc00d1edd00667328d5308aa3932008c35520790016002801904de00442ac83a11095004600887cd003240fc137400580221f34002801904de15d44a785590b2500461d68011003209bc404850d0d463a0c00f859502fa32541198005004624e41ae8f591239008e00885d5075a006413788090a1a1a8c741801f0b2a05f464a88e709be138c008852f0a21007e0028233002223042ea88b2800b168400880050a52142400c826f0b4614cc3e685d1004608cc00c826f0aea001428485330f9a3a0c10f80ff1012143424685950fa61e8400f83ad0bca138c33c8c3d0b3a127c2558631127519e600c826f000a142429987d30f42007c1d68923093e12ac4908631876a18ae33a84068bcb249461e89408047006413785751d06087c07f88090a1a007c1d686a90e42008c64388df1159174600c826f000a142400885290a661f34404850d0ba21aa448445d1803209bc00285090a661f34404850d0d46004429485a10b463a0c2ca817d11f60d741a188f304e623522d1c0050a1200641378233003e2324465855908ce22ec35488bf072e046475e88b88b4308cc412801904de001428483f10a661f347418575043e03fc00f83ad093e12e441683ab84e21b3c7534233875616240088e8f045a08cc42a88a90aea164c3e68809124a1da448a446d822a457a22fc7b10f51004600883ab84de0066625846c8023004400c881b0a32212a008c0190022207c40d8575003e179441a882d104e1fb4299883b0f9a3a0c40485370ed220942c3884e8047157430b845f1e3500461038023002205cc1d585a30a12174443d8a570a16168435c8bd710f917462ba83870aba3b942c987cf0fb21cfc38c85d11e35168e1038023002205cc2ae80190c2e1f3c3ec873f0e32168c78d881b0ba30d1c1c38cb1069a24cc3fa893e8b5f40243e74557822a0e6c75e43af870a0eba237ce83101216542d786f88763156c1de43af869e0e7a123c39b218506d638c8397073e0d1c75c409b8b0e0ec200cc09b00320fc4002853104de142400f83ad075e14cc3e6858520ee129408b81191175026e04d801980460064237826f08da14ac290887312a2091c46081b5030630dc6728d8e88df0eb41d7846f0aea155c43988c10ba212ac4a5855b0f9622c43e689510b0a41da2e8c01f075a127c08c891c8aaf0eb400f84af093e046407f83a10aea164c3e68e83096e22ea237c58908dd0e8680c83a1115111be1008cd510e6179474f889f0aae0e1c237894f1146185a1d0c4b30741172e07282c488df1424002846e8b871cfc3e7903e8b4741e474e887a8b3b259c3b4893e8933046416d448da24a1bec2bc88ca88df253c28c8872886b045428243b1822a1a821d0c3af0756170a00fc3a10b9617443378435003e142433283ad075e0eac1d881190f7a127423c858101ce09bc77e88a904dd0ec6332801f0ba2172c337843507420ec4246826f08de204c3be85090a6512362c085650b4619440008e9e88ef40343e74209829a032410443a18742126421a801f1bda0eb41d58d5b1b9a376436c806107ae379a1d0c5cb0ba219bc21a83ad075e12742f2811907423a7c2b38880886b007c246843508ee167c25483a11d3d11de2e585d10cde08b41378435003e142433285330f9a20242374435891a1994258826f0956243c25143b1875a0ebc2c481270939007e33285d10b9619bc00f8477045a11b413784350aea18ac409874d0efa1f2c236826f0aea0eb41d888c5043a05f47d4895d12b215642ce462b88da09bc21bc5750df510d61d683af0756129c21b84350c5618c432885e5225e15c42c288e50cf21bdc89286a31196136c6f2467990221c5433c4477845a11b41378005118215d489288130efa1f2c4a58e7d11fd007e2e885cb0cde11b413780050cca251c00f889f0aba128a00fc22d08da09bc1d683ab094e10dc00f8119014a009c2b88585194a22a40118019036a0eac1d6843508da09bc2c987cd101211dc7b186db1bd911de892885c803f0ebc1d5801f0cc211da00fc3af0756007c2b58478928f11b4440c26f0cca220425145c38ada170a49bc29b098924ae1ad913c921f155c44081ff1d3d22a62ae8559115123b61fe8d20919f1eac3e948b18a26453c26248a38f7232c2440c55d0ab6)) (q (ReplayFast.packedGroup 6 0x1a43a88d5f0f0e24ba3b9cdfb1a9e04bc1f883f51baa1d56235907c810700b438d8082825f17847a740338c3204c40978d4f1abe00cc49787290eaa1d7c2288dd51db21ff43e38dfa82ff1dcc6c0817f206638043698df68ee7186403381e90ebe1e5c7e187730bb51f866f087e105423db46fb88838a06136c59c47e18fc23632440c48b05b521ce7de8d8c90df36040f487e6900b0024006848b100a3fd2434c3952089215e01784011f69214620090989087003400481b8832304fc19381c3032102c602080b0906f080c34687da90530e5c8b588288a9b41e43dc854c906320941844829872e0acc16b827f072620a434682031d8520a61c9839705661f6c410ceef10e5205e1b18756838b0e1c3bf87811d061cfc2ca81c504151ec6332823c8b970d5c2e544798ada11e21d6c38507590f0601c83c086970d2c76e4783872e3e3a368c35d121d02ae01f80aa8d2f161c44f459d801a2202181c4330b39079614a81e484970c0c12542658bea09922e6cc8d181d172e1cb86968b8b16143d8447784d22cd218ed00106390ba61c2878284d70e6c66b423f8066429a11ec44909562f9a07dcb3b0aba15645478e7d163503d6135859081e70e4c33090d0801f0e4c368823d047e003c79e40a78722172a00ec0f3073d005e01982e91e25003e23b836d01ea003c47b8399003a005c1b6823d047223bc49982c50192205a00ec0f511ee224407a88f721c623ba00bc017003a1a7446c401d847e08e41a38017062e236200bc347047a08fc053891d20de21ba007c00f12660082007c0f5001e438c010400f88ee03d411e823f002e0d1c2e6800f11de235c448891f123a41bc2b1886907fe244a007c34708ee0db407a823f04720e5c0078e490dd20c5c46c891d10dd003e11d811905b617140078239003a03ec6a48d470272350c2578489079235343aa8d4a8b9b0db411e823901920b14010c0a711a1005e1b680f5047608f411c8821070e0e7c3bf8e831012005c06482c511de242445a4017801e005c010801d20ca174c2ae85cd12bd208611d88871122220c1cb811911360b6c3329125188220540c0871910ae0e7c48e835f070a225240bc91f0ba7158c832447786da174c07a88171242221c2e6892111d20db44718561070e08f411c88d104e20b142ba88e1019211dc3e548178ba6003c010823f047205cc6c18bc3106d174e07a85d30b8a205a07ac0f50476222441085cd10a220c44148e7d1086156c7d98cdf0945222647d839b106105ee8bd817a81eb003c00e8889105224cc07a45cd84aa1732444c23d047220a41c982c490d71ae4753486386ba3ada400c3870ac6082a36dc50b1f951b468168e4886270d4c47942a7822e12c453340f38efe3a0c4048908814f029c1b2891d1051029e11d800f002e008411c801d1002029c48a80f306c205c443186d10d8a1b6c15380ad07e222246bf8d791ad636046a285e9062640aa431c021001e05c44448d82814f2004007802111f205c405388371b05029e40088f9047608e44358edf054e0d6c053886290d723f443546d18d9a1b4476f48638b9a2294431486b90de00840078171002e08e436d86cd0db223bc47b81b31ade3d8c6d28dc5060621aa47ec35b1dbe1b0449188ee91f320041b0838f11fd218e43188f911fa242a400c00f002e007449883610d3a200247ec8fd073e147484249318042317a496c5770a6d24961c38cbd1965242625b8cdf224923de11d823d073624da452c38511ed21de28c884e906f20dc4928876906f20dc4528930842b15bc10a486f921221ba47cc863069a23e2437c92d069e21ba49bc11505ad24ce33083931c912496492886a91531594454492582be215a452c155114913fe29684fe924708ec11f8f7c92430d9448ec0a32009245611d800f002e08e47948ede908f02b415345cd8b9a20f637e90d2906f055c0ac88948b9b43bc295883d21de14b40108c5f0a56003c00b80ad108e173429083ef0b8a0f2c0bb8239106e21ac42b815f122920de11c883702b2245648a8d7307ee35c248accf119de33ac1fa8cf30dbe1b4c67682ff19e9211e37e856721be211a487c1a30f7d12b62c084ad0b4d24261a4834d10d523fe0078021047e08e40b9831491f708fc11e81ff072a0e02444c8f710c60554444409d813a094415148f384e63baa3dec07100f21ef216ec2dd0e2a0b5a473c6b51989009e2c283dd004d0a6e14d821c9163004c00488b091ab19845fc48cb88b2232629e84d0896b160c25a48c587363ab2460c4ab1fa122fe0c185131f9522ee08b8fea91730e6c08a822691671bf488d457f8afe444a458c5831036043c11448ad8a261642454c581095216b2451c573109d227e26081a70a01220600d801510011536289854c90fb0324751487b98f60034788458f87ba3ea2269c50b097a163c7e384d2812b0acc04a487385663af404ac2d71d520254162411f8566036408f91228b6b0e1c2da8f1a90bb0ed422b45119d061652002c5831d5a001411542c1999e087215ec2bd05820e0217ec2fd0a21027e04f80930049215635a81a319290efe01a83be8def02fc02280048c933a1c1b68f468c47171c1ab82eb0b9216f437b424d872609347b986f30cae17620bac6230de619240ba402980aa00a403f484f8ab21642425c57d109511e61e180ed08f1) (ReplayFast.packedGroup 6 0x319c3fd8de107ee02dc6fb86d31c02033c6c681791b5a179403980611abd05e60018dd5005e0ce41248056819f188405b8df70da638040968d0f0006375401684d90ff637841fb8fe718ce3bd403b86d91b8e17946d682ff06162cb205bc12d1a1e000c6ea802d09b21fec6f083f70c423f9c6fe823b18ce136c77a8077183a371c2f280b703a636b46af8701019d04b601684d9060610c47f98df70132136a016c02d1bd604b4687843103c904b60018dd51dea363402f878f1da21b7c36a8df71c0210040e484c90a3d017e0018dd50dbe1b546fb89171c0100de36a8e00805b37ac02f8d5f006e00b46878dc70c4202dc0508c1d050e37846c681c7000637541fb8b3910c628b205bc6211fce371c0018dd518ce01846f0807b17f61fec3ff85e509060e5c6d680b7080237dc77f84f10da613ac81e836f06f60bc470090ab05fe0b3458a40b78006375431f85f11c02381485686d91bed01860018dd507ee00bc836871d0e363b6478b81011f3636b484e8dfe80bf00b468780031baa319c039880b0bca37fc6d68deb091637841fb805b0c22040478c83d8806f00dc6f084171bd500de6f5802d1a1e016c1f88dc7000637542168df707aa1e5c3cf8ebb0e4a245c5ed8e0120fe36b2016c23b00da00fc446802d0132050405583f1083e00940858de1016e357c030879907a900b6036888d0c4231e41cb903d068200b4019c4311bd500b601f823b00da188463c82f1004a0dec446839718ce3fe410790fe800700b468780371bf617cc0018db7025a37aa001c05f000600dc6fd8f8b1bee00b4687842b02f2026426d85031b1a00cc6d6905b08ee371a0bcc0371bf600b4687814f853e01fa027cf5f1bc100de027802d006d017e0168d0f037a104c0278dfa805b017c6fd802d1b5a077c833402d8006013402f8dfb005a053c6f0402d8006017c6fd8f8b1bee0fec02d83cf005a05e46c684db03921d820bcc0331b6e000c02f8dfb1f1637dc77a8dc702f2380482f81df884637aa0bcc5e9005a2f6c17f908880572f6401540d19b1a1bdc6af405f80be3784305804f07e2034483a8d4e81a311d401540cf8dee353a02fc05f009d01fe0198dac809f000c02690fb005500a60198db68007000c6af8029002f37ec6f5867503bd000e00b8003006f343c2128dea8007005c1f880031b5a00a46fd8055214200dc0f58d4e806f00a433b8dfa802f000c6d680291bf6005c68780550cee37f47c28d4f214219d41fe8deb1bfe12246f040178086005c01b8d4e802f178405c80170cee11447ef8dfc806f3e14015c6771bf9000e6c08601000600c40158d4f1a1e37ac21287de8007180402780ff18ce000c6878037052201b43dd90291bc2189c6ff807f07e22fa46a78bd9064101fe1488edb015e236c88c40378006343c30080291bf636dc7f1875f0e4e37ac2128edb0fbe11448bc8d4e8007180402780291bf6360401b81cd0382371c6c680031b6e3f8c3b287230c760fc41e54003865e0a3c83580770516378430283fd000500de83380371bc2017e2068dea806f419c1f890b50e363c5c02a8fc08053360403f8d5f006e37840de8d0f00aa053c15080491b5a353c05c8103017200ac39787310e4e3b6438f80cf048a0554014403780fe357c2f98d811bd6418c2118d4f006205e46db80d10ffa0f2476d8d0f001236b402f80371bed03460bc8db720c6353c05c84230be611442348dfd01a21cac3ac86731bfe13ec1498f391b5905e68318d4f084618640198dad1db6114439440878ce637fa03fcd8100fe01c4034807500e636346878de11b6e00ac04384111bed01fe03f8dad02f237dc213906688231b6470243218ce637f20bcc07f1b5a0a840bc8de085431044833417980fe36b40bc8d0f18ce41846db8d81039e00ac02c83fb1f1105e6027829f0856048c6f5407f9b0200cc6db8deb0916108c6f0805f1bee00dc68782990086048a01bc037039e016c5f0807f1c021c7476c8bbf0daa371a02fc0371e3e343c02d82a1052e371c02f817885433c7c687862105161b4c36f83211c02371c02f8ee683d711d46fe40678542371a02fc1d3039a37dc7c58d80806700cc6f080671a1e017c6ea81bd03d637ea24bc4890cea37fa02fcdeb00be357c019848b1bc1017e6f5805f006637842448dff0ea6413a120ced90201019e03382411ba907ae0198de1010719d40f5406780b200cc6f080671bf6020c8278fe31bfe125c6af4083805a1d7c3c38ed9010641ec4f883f11a9e3e146fe46138c2637823a8cd5f0c27122c6f5406780ce37aa19cc6df1b8d09060198de104820402150c6df1bed090602c87510f0e413c0f5cdff02ff12246f54067806637842458d5f20c6353c033812f891237fa033c613208d00ce120812f02fe0fc40198d0f005a0fdc1fd8dd51bee17cc7c58d810dbe343c1348dc70546073427d83391bfd00ce0bf812f0c32019c0f58dd500760fcc6f58df700663db46e382a10ebe1dce76c905707f31b4c70042a1a09e24bc6ff84911abd07ae0bf83f1025e010c7f841df892237fa0bfc12f048207ac6878deb006610c40bf8dd50f22418c16489c082ff04bc0f58d0f1bd610c401983cf0fc205fc6e382a103be02ca0f5c02d1f2504be6fd812f1bf61864120826907e20ff41fa83f91a1e37ac6ea8df700661dcc02181eb20f6))))) (q (q (q (ReplayFast.packedGroup 6 0x15b404c823b83fe12342aa42398ab640fa107c395180907ae2548f6483d30e447a341e586ea3aba0f0c6370c6a188430d8b25093226d20efc6a908cd076629688dc83a716042548fc8816302c40e98a0902be29920e9c15502b22b0a058cab114a6055c5d3402f852202c2007c00f005d073e00788368393003c41841bd801e22c204fc00f013d05d6007817482ff003c1264005801e00120bcc00f0c45058600783a0829f003c13740d7801e035a097c00f0d3104b600788348257003c4164123801e209a090c00f10490476007881e8237003c40d4101801e204207ec00f0fe9034600785ca819f003c33540b7801e1712055c00f0f510266007811c810f003c3a64085801e0b62041c00f0d65020600786a080ff003c3464073801e1762012c00f004901b62c182a7022e3f8424e40218a8208aa007c00f004101ae1c6827c80cf039c2b68589022e1922032c4ab01ce31b2030c52b2119017e0be850680b313b42aa40579d06202467390f9123501561cd8f3c809f094c65c403b84ea3d8201cc7ff067500de2b586f4806b1bf4376402f8242046c01288250f1100a619b83330701005e02e80b91fed000e0148dfb0006375400b8deb07ea125c6f0402b898e08aa00bc0291bf600bc6fb80171bd610546f0860b00063754015905d1a1d00be0148dfb0cea37fc01480030056005c284843f091210ea015c017005237ec0018dd5005636dc6f5842f1bee425c00b8deb083237840158f7f1b6d00ae00b80291bf600ac3058de1083237aa015c0031baa00a46fd85df005619d46ff8deb0912013c0018dd5005237ec2ef87e71d761f9478b8017085e10646fb8de101fa2e147de8e011b0236340ec81e902821d6c6d6402b800637540148dfb006a353c01d8dad052200aa00bc017006e37aa00bcdeb0006375400b8d0f005e1fa439180550072378202ac0031baa005c68780291f5a37ea01bc0031baa00a46fd85df1ebe18cc01b8de08073122c8368d5e806f00a46fd8607025d005e01c80171b6e01b402a81e71b0200dc6f080291bf6000c6ea868f0fce3aec4818e010d9e381202ac0291bf600dc6f0860b002e36dc0018dd505220a546d68dc700aa1a3c770886e80ab363403280291bf6000c1eb8dd4807300a46fd80371bc2182c00b8db7000637546fb803905220a546d68dc720661a3c6c087e70fca07a478b8872807337dc0148dfb006e378430580031baa220c04c82cf1b01005e01b8de1002e3bcc6af40178052005a01bc029010637ea019c5cf0cc500b60f0887a805300b46db807f006637dc36f80371a1e00cc6fb8f771b1a01546c0813f0006375401c80291b8e070c0b083f880ab00dc68780331bee3ddc6c684330052015c0168db720b6371c1a18323166500ce01b8d0f00ae01546f0882b047200a40168db70006375428480331b02416c83f805f1c02136428185e70992176c035814101561e5c3468ebb00cd00ce0018dd5099600cc30d8dff005a36dc01b8d0f00ae01546f08619008200a43cd8d8d00d637ac218812300c2357c5f48d4e806700cc02c4067877e353a019c0370066343a02fcdc7005a36dc01b8d0f00ae01546f08619105609941c580290006375483f8e0109921c2c6c6812b11ca3c9c5fb405980ae426a02ac5f50c3e1f52014c057000637541f880551bee0fcc6f0861f0052426c6d64057806e343c016814f1b6d015636f80291b5a0fc46f5802d006e343c02081230bea13ec6db8dc71eee3634191834305b62c8a01bc0551b8e000c6ea802d1b6e015c02f8d81039e016442b803680bf01546e3802d1b6e416c03f405780ce01560168db700b2000c6ea802f00be01543b287230f3a2f7c0428df7038e363477f805680bf000c6ea802f005a36dc1fb84011bc237dc6f58eff091636344808d5e80ab00b46db805900be37840bf805480bf00b48c08db680af3be46f040559b6e413c6ff4029805200b60018dd5005a0a6414982971a1e36b46e3802f00aa0fdc2008de11bee37ac77f848b1b1a357c0e390b50ee61c7202ac0551b02000c6ea802d052636b42f582991a1e0a5c6e3823b00be378402d823f1a9e015c38e8ed900e5015e0018dd5005e41b402b80d080e7000c6ea802d052604046d6405f8006375401682931b5a017c120871c80bf000c6ea802d0532343c017906d0ea101560018dd5005a0a64687802f052e371c1498dad039a106c3ac8723216a357c30983f70ee100b605b80871a1e000c6ea802d1b0200e40398d5f00aa1e4c39290b480ab01cc6f580b7010e343c0168d810c42000c6ea80551bfa3f9c02f83f1085a371c0fb86ff12ea36b42dc813280ab021c68780731abe015405b802d1b02000c6ea8c670bc6423c6fb86d31c020f044818be108aa0fdc6d68d4f1bc2011c03dc07b092901ce6f580b7010e343c0018dd5005a360401c848b1bc20fdc02d80810e3a3aec4818072816f021c687802d1b0207340e08dc71dea3632043c02d1b02188463390371b5a02dc6a780cf1abe37ac2188fe71bfa04b46f08489010d04b60018dd508aa00e439a917907e61cac6fb87590da6092c70040cf8c42202c6ff8deb08623f9c19040b780da37ac030c4310cf900b66f5802d000637540968d0f00c210b420b8df71bc2136c02d8ef51b8e2144039ce010d9a3812030c12d1a1e00b426c80031baa) (q (ReplayFast.packedGroup 6 0xb8c1d08163008a01847478945020205f40ce832d12d90b3e0908226845f161c040822e853f0184049912f115d024e14f8093059d0a7e04983fb115615cc1e08885053e164c3e688090ed2224c60c889c87f7024c1e08885053e30ec44943c187520e9c0fe85772022164a14fc09310b201b428c88a681db05f414f409380da024c07690e322620a8443283a3074a147428c8513129a2594190c3dd1b9503b642485191031024e036809301da0c84424851707ba20fa190ceb1225e0fa412440ed8a120f04871912f1d620924037807903ea0d94469409380da0e8c1d2809301da372a049c3950ade14241d183a5225e3ac40b18dcb054211d4235809302f610f2076c39508021cdc19082148127024c75880db01da00921f9c14f1d610f5e2f885ef10d10ce61d483a703fa432c19c43c1909a142c424406d87ae15d4036839507e605341fd83c104fa2122200c04d20be43ec43443fb829a15d41d183a9074e0fec2ad858d0f9a1f3c3bc87a708ae194488a886903c61b3c65043fb8782255a1f9d12f00d90f061d183a907810f5e036806110a601842b788df12190e86030834f069221fc7478944864744543678868864311d4434431f8ade045c114864922ce034c040430399160262147c4c1034e059c7fd406d80c222bc167806c83d7199408c823c80db018445785750646221403688ab07520e9c2339013051e0d1c0f58859052e0d3444b82d9113907ae2c3819d1d1e30d4193889c80db0c8403081eb115e15cc19181eb00da0c7c442889d03360c0a190c1eb00c222bc167c559114d07ae03081eb10a601b41d082cf225e15cc1d183a9074a05340b4816307b2255c26887ad0f66139c0be83a9074e040446181fd0ef10b3e2b983a3074e156c1678eb0863f15e41d483a50d521edc3b4419f832a067c0a741eb80da0e84190912f22ce058c1ec83f303d6231c1eb893d0d520c7a0f5d12f1d62053406483f903d6230a1fcd12f1d62034c8b3811c87e744bc0b1814d22ce01841d183a9074a25a446684d107ae1eb44a287b30af21aa427243d980c20fcc4b4855f12c10c861d0832107b20fce2ac855b12ad0f661d083210af6154c2bd81fd07520e9c3bc43218af607f403083a307520e9c4b48961225e157c0a6832087ab043c1ea43d7a2be0da41eac10900490f261cd8087044d0f062ac84d10f5e1e521d0c06107420a421dfd12f1d62459c1df43a19cfa0e821dfc0db02390e862b988f1120e08b42ac8323116d01b6030806d10fe0e842ac88788743018443f831f00c221fc2b986a910e20c8c42d8f9510310da6087915a86470ea41d381fd20250c7e2b983a9074a3e843899132851f0ea41d3859101ea1f341b4877880db0a3c0368183030a05f4463893d0732408214bc385069e03d2147c28f0ae60e941d484e70e261f44299428f80da01844b4406d80c20a5c18f88af119a01b403083a30ade0e5415082171d62053423a80370d120a3c3d688090ed225141cc864085430e542b7883b042a01340f183cd0bf221a2036c06d09b201841d183a51b9e372c681841d0a6101b6030831f115e01b42af896100c20a46898885280db1364150857907460ea4148806d0f5a0e8218fc31f06450e860e084d0864715642bc83a9074e404a137c35704dd0c7e26c82a08607221440e889d0b12045c80142a180c20e8c1d28c5d18ae0a8462942cf819211643d38794859b13440a682148543103c29841eb87460ea41d381ea85230ea41d385790ef107ae2af81bd88b2117c268406d87520e94167406183d60a44296911f0a5a0184258910f0a8a159418f81bd1f3e01b2148c1eb077e12c41d082a10aca16a418190db05220b32181c2a10dfa12d2150c3a1054201844a488a10646255a148c29112ca0bfc18143bf854221d437e827110c90e8615083a1226221d21d0c56921b615a425885a905420e84898895b0522230a1d0c569096208ec7a24339853e09b626f891a83d7160419c82a100c2211440c856508920e8441182010aaa20cc184812704da05240f584f7199909b62c08309024e09b40d587671fc207aa1d0c2a1108a212c3bf83af04aa20e219dc6fd04e10ce615084ff10890c7e150831f11850c0e455829110b10b36442830310b508ee2b485830a5a3ac489791670dfa09548578177059a3fd4242823a866f05f445d4333878e0f14004905086431e8c26842a18542157c877852d0a120c8443c82910a422592150c3a707520c842be81fd05410cbe3448868852315ec1488f03098904760b1811c86430c8441e8822864311442b386fd03b201841d183a51bae37b46f190c9100a0f1a18fc31f0afa0c82191c51b05fd0c860fe83a307520e9c2b38321114e157c3bc87a508ae19444458393226d0c862b181fd07520e9c150c76d0ef2204c3d282a122490c7e2b3831f10890c0e46382ff87460ea40abc56102ae1d0465942d985d6258a167c2650f6a139a166c5830ad216b2153c6fd0b590a5e2be84c50a1e0a5a150c3a3074e19cc22b40618ace018214fc1fd07520e9c29f874f04390a5e3a5871305210a560a681f68527029409a429187520e940c184e6851f135429a84d6850f021c117426f85d61872132c3a707521daa129c4a9100d09361cb913a849737041938d8a8493058c0a742458b060484115424188d2400211fc5890892) (ReplayFast.packedGroup 6 0x2f2c0f481a310aa123428083dd07d212fc25c841106a611a400c89a683d315d423489a113460e141a480f481b339f481384670d46185c3ec8719017e16143e787a70ade0e440ff80d908b2085c0f48c5f0aaa03240a0844108ba0c8c8a9445f8cca01d4075cebf01d50a2e17a85c9051503ae4e583af12f103664c083af13b902fe73e90270c2e1f4439d84670d461f3415085750ade0e4417b8693211605ac64c8353017e085c0f4814d02ce104416183ed08be140c237817d036225cc0eb834d134502fe1c88587091a036405f80eb043513ae3e687d90e422ffa273c9f50a2e27ba272c9a50a2e26a226dc4591ed113562a1903a8997197c32c8072893b127401244c985660b12147c6cf0dba0c620b7cd35192623b47234081835a020433c80c681d705bc14740d981b203aa147c1ad034e0a3a04cc0990982124c7d444c78c6a18e403944b587ce1ac428144b38d5a1ae424a428787360a1a256c6ad06a5127633c844a81d703ac0404479856611e224ccfa708763c52246c6b107ce3f34246449781d600fc10a449586a621a2246c58b0d620f9c28185090a4a3bf425c8f5688f30e44639435f8a923ea2008c1a3002102461af824f0122450223bc52907ba315223ac3850b45065e0d0819688d316142ba858b09463ecc2c987cd0cca03fc3eb854f1d09104606c841085e30bc479e445f8b16149436c84b91bce37346d48bcd1bb111661c88543098207a410b80eb02ed11560378f2a889b0fa464a43238ca20c8a21fcded188637e221ec34f0a3203d2219c0ad1e2201a411440878b0e0e6c743822b034e021a218c5590ab62c2a217c6bf10bd10b629383e488570fa42814427804a14a41f286c5084d065e0cb8024884f149c012809f22690c0e28b8c8e851f020433c8320817f0a3c18140758a52084c8ae819d192a1a5c7b380750a86009405f81e8884b1a8c78782da8287093c75182c90dd23052019c143214a21a42e08032884700540048176883f14645b94261a28a0984434441d9986444220cc6fd1151105e00a83ee882b233c22d441181d600920b5c56f02d61a741b1908b2082085208ed12f02d20474758440f8e72001a19ac39706ae0bac1a083351ea905260a48ccc881b1a0c1ebc14909850b861ab903c824f15742ad8ac880530e4c1cd81ff05663bbc08f81270612072401480eb05c20a8410a80cf00960f5c34d865d0c050d4e32e865700e5038e1a9824f05d6038c5fb43c986b61a745f840e381c631d463f82b502ce0092015c39b05660e44109802b0792021c08d854b1d0d00ae0c9816300550fce1c4820c84270e4410943a987520fca022c1b90795005e0228016880301143834007808a001a1fdc0450e1d0fce02287c087b301143ee43c1808a16ea1d4c0450e190e9e0228702874b0a7487d8ece874714dc55f43a1a0fa1c1474943298a5612b2190c44f19390ac61a68c0283b3159c37e81d8848b2024631423b8732091405f8eac823b036408e41b9801a130a031c6fd0476018a0a3c1470371036e89781631d62459c1e480db023502ee05d82b1135506e603b81b8856308b44ea418b83fa3a0c40483290eed02ee4ea89c70642271c15881ff1d3227ac05d834d136e062c4c2433985d60d4c19f42b1938e0ac4190c9e101760d244db8f2f13d50ac64e38999056226da17fc2b311a90b663e687ca85630e2c1598f2f049e3a8c4f58cb9019219844fb80f18ac6174c6a89038817726dc4e38f2f056627ac05d89e1049e3a8c06480f1071632e44cc85d30cc227da078c9c7056626dc79789eb01762784751857d031603c44c289f70a6e3a0c3e682b10f9627f20c5c391049e32e41598ca71d4605ac1af831b062a0dd417682ef0bee31dc38a82d4817715f40fe838505c6313c1cf829b0cce1dfc0c58e830eee02ec25b42b193aa26dc79789eb0b420e1412a89e0817702ec081873305610a7e1bb8c3e83e7028c09b4061814607ca022c0610aea01142ae83a9074e458c600423f8d621b8a111c6b10d5a01ca030c06112d2088c43f804505fe143c4b68561047e24941ff8347069a24d416c894485230ae409042658b12045c2558fa4847f0184466857d12d20184022822310fe0e1c0fd83a9074e15848038cb08447011403082230ac225a2111c0611252018411f83a7075201140fd87790efe1cf41c3820d073e03241328223126909961a3806104ca233411f804503f60e9c1d4876d10261be43518349128a3b24475426580c208fc02281fb074e0ea43b688130df21a8c29f874f0ef21dfc78d8ce7096e24a419380ff128a3314475423f80c215f42bc88cd12da3e7c429422380c224344948eb511d5043632e86f481db113432b8e7a81270f7422484a7190901b62b684b303fe11242c2802708f21554086811309820092022c09300c222bc1488061012601b4076896d008a23342bd83d9067103b61ec809300c2011446681fd07520e9c2be876d04ca204c3a491251236199435184b701fe03b42c28061012622bc03685090a02140c8a984c107d20fcc74242118b0a0f9c321850304461522022c061012622bc758829f008a01840498969115e01b4108887f0a1e25b42c3832101b6020411f822886430184049896900da143c4b6851b12a622bc1d183a505420c82108c061012622bc14f82111d2a24d42c48e8f128a))) (q (q (ReplayFast.packedGroup 6 0xf9c0a683a903ae05f460b8ad3015a2f02152c3af15da3c6c15283a9869a2bbc1cec3c915a50cc61c3859703860e7a050cbe5014102de64c830f06a5028672f830f19320e3c34e835705d61efc8298df3062e02842eb83770e8a095c37086e500e602dc7c886eb09dd0c9e1da840908ae0704464432587720edc1d44323827e005a18fc4af18910c0e181831d802226ea181c587022e0c7c282857506060c745538a93022e14142c3831f0f961f6438c82850d3a2a1c1b0824f1782055418d82ed064303840b9431d8aea15742c987cf0fb21cfc38c8cb31e360d345c443038aea2814522855d070e164c3e787d90e7e1c645199039073e11d406483471486289c34e815485eb156c15fc55914d10af61a68f1a851f053414742a599662d32145ccb317922dfa142caa508ea2a8a138ccc709a1099e34980f702ed096e03f8ea28247048c10a422f84ce012c0238214815b1b1436e850280830a9415580410159002e000800b0fb508964d08e9d131107e6358862e83ef3b6c3e482c683d30034128828a801719440054081844e069c117844f0101078e37784ad0dc506ce0e38ce8836317042e4863e835f37d42678dce82f7080c7694155849e305475141299496145c52340eda1f63c2a063cf4b00e210aa055c2cb0bf60b1204cc27f03621efa049c0250822031a01ec2b50641006634e80aa8023024c00c803d07161a740088098815f13541a9908a80230bac35a839706ae004482980ab863237cc07c4099812608b42c2803d1956026434e8c99015e195c32e83530446033c1f384b509fa3e9c2528071098202ac0d98363185102be049803d0032422c2a2858b19560acc0578c1f1d0902be64c82b3019e096c73f409381da024c01e809985ee13642c58525015e12e40d186c30d9e1b7436c8de91b9a000c6df8de70cf6182404c87f10fe61fe43f3868f0d56376419384f31b1102662f3868a812700f4655803d02520d8c64c8099015e078c1ee8de307e237246fc80030dce0f94049888d1f0636e204cc0990d4600640fb4099807a04a404c803d02520d8c64c8f690a861a740aa409986c6162c25c809902f6139a094c129007a06bc64c81e38d6209c20d7c1291bf23e8c0f4803c825300640fc803d1932078c0d7858b0b0a0f745f28f690a861a7411280a90dca0d5c1b08f7102520f34812849884e30d4c18541e38032078c0fcc6a303ef421c23141e3807a06bc0f181e99ed2150c34941e3835e458401e8c990032421c7b485430d3a422c11283530dca0d84142832507bd06be7d1809883470f142fe831c82f7274c80f8303139d055611286e4825f15ac09740ed995600f2061caed02aa285205fc15f0b6901561598054816302d410d8d82815f162c65d40998b1602fa01ec03d0a52026405880ed015e12d4061858e815f006405740ed807a02c41ee85290132067432284b50187150c0bf40b18132162c1388cba813300f4294801902f6026421d80af8aea05f4843859317fa1f3c4c489a11de226a204cc17b007a14a40d7844910d602645e581a303423a9c2b586950d361a04058886b0b0a13f40768551018602bc79e80ab073906be2c5801902f600f42949087097207a46f2417b807a14a40ce843b007a006461d908702f61a8c4e789d30a2e119a0bdc529033a12d400c90870b0a454c26a8501015212fc0398353056e0c94327410d821a05ec1fa87c282f737742018d04821b372c6e883fd1a0503be1018cd0813321ac28184b50b0a21ac28084bf0996154426a8bcb08920fa407783230156122c04c8f4b08f903be43584b50b0a03bc08684d50a02393c25f84ca821b010c02681ee815f03bc05740dd8ad6124a057c3930cc215ac78640a987261a6c0864093815211dc31e836503ee078c372403d8b0a006405a80af07ba086c6c183930a4a3d0c21d81af0126009c25386610ad601c40bd8f3b057a00f406e81a7004906be00c821b016a02bc6c185251aee10ec8438469202e06bc0fc42bd8cc23a9c1de869b019d08961c986350d9a0f8a0fcc0af07ba006405a8d73087616147a183f1045a069c0d682f5044a1ae436081f91afe35e41d58d6c844b35d41ee8d73184210ec1c985851e860fc426c80030c2a0f4c3cb8ed9066208942488c391e7a35f42638d790ce235ec15e82bf1ad641ec6a2443b87260f742c28f430b1e140c2a186b90d620f8e1a986f4875717743ae433187ba3e9c00c901b0b163a14192c665094502be00c80ae81db15ac330832301de11fc16440b18b0a13dc1f3855500e6316c24480ec815f0cc41d58509016a162c26c84b9087e35d436186d90d9e1b7405880031bce37a46df86090bba19ec180868b0fe21fdc3fc87110d563c1c19383251b5236246d98edb015e13cc0b74331816a0cc21decf4b1e750cc67d1821b1aed0c8e24e80dd0049086e1988997130605544ef40d9872200942088169043502fe25c8de4803339f400c850901d6036405f8bcb06460f942088eb08647142481381e988d2139205fce7d003203ac15080bf0a12136c7d140d981d601d406c40eb8ade1ac4259817e81b30a8405f90270aea0ef4251866501d502fe284856f21161a740b58c990cba195c7d18353044618d41f186e50876140c1b084972049006673e82a1204e162c30b84671dfa1f643518719017e161422f80d90a52) (ReplayFast.packedGroup 6 0x29c096c119105228ea04cc099014e04b204cc0a1014e04c40d68099013615d413881c4813302640d386b50aea0f6c068839f189e1e14332877d063e0f3429940d1869e2cba04cc6b5072e07fc1c6835702f20bac64c82e101320aec03981a901a217fc12f8025062e0ae418241ada1c604c20d3c38516ad04c609880a7132a029c09880a1036a08b44d34131814e028409881150a0a0b4c55d834d073633040be81a7035a0ba4147839f0f0a1df42ba8877158d0ba655d82b300fe0b5c65782691d460ba455942d3870e157409880a10736045466081ad034e1414053857507fe102421581c590ee2db20dac3870aba15dc0e2859101ea0c447e541318142029c2ba81b514fa0b4c55d8537069a16840c0874b06ce0e14147876f151a2acc159832b1d460d846df8269026243f2169c0a705a602820b8c39705660e4c0b0817b02e10b4e35a83db151906d605080a7036a157421d82d30826185a21dc55d038a10ac30b41b58aba0ffc21d8ae5070e15740e281b50c2d10ee2ae816110522bec07f81c5196d10ae3e787d90e7e1c646598f1b069a2eca209c519038a2c2a204c2b31d7a01fc65786651d46313c1a68b9c836b1f340da87d8851f0e1c54d42718f9a3a0c572853716c109ae4ca8bc913b902061cd8115198206b40d38505056601fc04083931d8209aa133c3851379029e050822d014d07a666081a7035a01fc282820107263cf416281e90101068e5b18cb3152d029e053826712e6099c05380a10aea156c25185930cca1f3c3ec873f0f4e1ebc38c8119063e286c509839310523af450c837508ea285c0d18a1f0a2e0ed413889ff0b2e375c1478dce879f0f7c50c4267814e099c008897684cf029c13387cd0fa61e84050840910124494332805f063e0f3c51e8a39076a145c315440f868e3d6451b440984ce1f34404891b0d4644943328e83096e03fc0508c3d1d7a0b6c1ba836d0442013e159880912361a8c89286651d0612dc07f8ce702fa017c18787ff06a63e440278072844312fc11042ad82b6054400b42678aee1f2a0a7c38709d503de2b78eb122ce099c89740a781ee029c008899c81ef156c2bb85930f9a202489286651d0612dc07f80a7002202842c582ad1d62459c6f880f7029e00920e5c2730551053e0608e84824720247418ce7121205f462340ad872e3cd2053c239015a072c05087d90e320ebc3e787af0f4e1f3440480a715be1a7456883610aea1bec2ce86650076053c66d8122814f04641c880e51d52047c19880a707e3326409180cf06a60a0c16d40a7814e039410a804b01d6156c57e8f4d0a3209c45f283b515f10cc61c882b301ca02aa053c2b3014d09c61ca80e51d520854328814d04e10c9e1898e3c815b15dc3e583310aee072c2ad80a10f9a1f6474187190a6e16547d983af015a2d4c2b7908b16c6194402f8519079e0f741938b5e815b03fc0be8391056603940538ea901561944075821500962f941f88c99019e02b21f8c5770f9a3a0c29b855b173e2e6c02f8519079e0c9a198c5770f9615dc0e580a10f9a1f6474187190b2a087c1d7817d01fe0cc435a892b05c22c52198c39703fe0e4415980e510410c9e3e987a10f9e1ebc3d38326839702840e5833104721f3c39f8a7319662b9a1f2c7b904710cc62bb87cb055b15dc3e687cf0fb23a0c39f87190a6e16541d7817d06620f9454b86b5207a0d5c54a41cb84721f6438c87cd1012072c05082ad075e0b4c53b85750df6046434e86651d7a32fc53842d38fb21c643e7873f070e32cc1cf834d16090ab61ef80a082c30d5c0b041cb814215dc15687ca838b0e1c1f881c5073e1cf40e58510855b15dc15987cd0f9e1f6474188090e7e1c6429b8595043e0ebc0be833101fe20a45578f2119321a74484891b05a61a8c02f830f0ffe0d4c15643f18b2e0e1c0e281d1073d0f961d78a9487c711d453c431f82320c7a1efc11910510f4e5be8bc9154d0b261ee805e856f12bc63541298252147428c8b8e84bb01fc1a982cb05920adc33c825d00e5017e4048e830b0a41dc673891b0a9e017a1e6c51d205d0c460e185ae812719e404941e9801207a2071c39101c507162ae81c4860715cc181430586220c12130c04704c10ef628588a2876f004405d43ab88263fb21d4c2b3080901ee2eb807a86270e5c1894179872e05e2181c55909a50a962ba846e82c30e2c0b041918b2e074478d412d8022270a05bc55d070e03d2056ce5f21fe0fa409640a1815a064481a82a50aee164c3ec8719075e02845be84a30cca15dc2c987d90e320ebc3e68e830a6e2de435a821d02fa1f4c3d08fb301fe397c5f28b7f079e2dec28c8630814315dc2c987cd1d0608747d9817d0a6e03fc2b7908b0946118c33286a3016e02845a342a58aee29242ad85931f66128c23187cd0fa603fc33286a31d061e8410e817d0cea397c5f28a4b079e291c0948f22832302b42bb84d903ae164c7d987cd0f9e1f6407f8e830e7e1c6410e817d0322128c231878d075e0cc433286a31546028455241d78aba156c55341918aee29244338a050ab6118c2c98fb30f9a1f3c3ec8e830e7e1c6410e859720723c6c09f805d032200c4065840e815b0c0c5788a150ab615d42c987cf0fa21f6439f873b0e320ebc57682a514ea15bc579851919321a74845869315ba00440728353042a)) (q (ReplayFast.packedGroup 6 0xb0a091c245024502461c3847506920b8c3c082c3046a0daa00dc69d0122096c00d85b2859b15f41c38563041a1cf43a18e8310121eac673821f224a017433486670ce6116c22e844502061cbc39887090eee0b9c17283d907761002161c57d070e158c78d9065053616d43bf80cd027e3a0c00b821e809f405412d401d8b0a0e4c00e839f0efe1f5c25f804e857f0464632401b8036059215ac3590f060dec19f429f86f60a7a11fc73d1d3a2e62050c8b908da0e6c08a81930332028403f828a813b09cc76383a906b202720f1c52903c50276088810b013a00920f1c23f03c5096e159825a8517028c099405b880e016c14542b18266028c58f429381164522148c4af0a5e0f82145c3a7184905960b2816d004909ae257829284b7024412d425f86b23b5212cc2b521fd08de11a82370eed082612c8024838b29143548a4c81330e5c139835b01060bca01dca29145500be01d8987007600bc1168a4e805f00ec5368a411446293c15990e314220e4c08c882914c603c464080c914de04e409982c501563aa4257802f0cae0b6c63b8223019e0dd4110403b807602620b8c55f076a194419784d6813328cc51d809912ed03de1a48a06813303dc5018255146a431450980991e3611d41a38a371eb21cf474e8a3c81ef22cc37e80f6824f158c81c4099870e1dfc3c08e830e7e158c400820d00620262086c4bf04b900ee37e803a81630c1c74b403b8ace02c419490e912f20e4c2b3817f0de21604336803b0b4e39ac36986751cd100ee1c982a10ace05fc12a90e90de61bc40938629225e459c86a82c3084625fc369803b20160432093c66d0c5a220201dc66d0c6e09dc01d884681f70acc1cb82f08163434c12a80b0813321848628a1319ce0c8c25b4029830a060c5814019803202640408029038a0b34068c5130aea1aa412f853508cd00a65da80bb00520afc58640298aea06d41588ac907060e145c98b6f17522cf40728208803300642b7839501a203ec01480a7051500a604c801901a203ec7ca902702e21f6438c83af16fa00a45ab40fb8a26026409380fb0862119c3518af106262b6207dc8bf01f60ce481a41278a260264093826b15f613143a3853284d70eb44d341278132049c57d81831ed61a8c5be90e307b62c62093c099075a438c57240d18032020405d80990102438c5b74019824e144c04c8291073203441c782eb06ae406c00c85b108cd034604c901b0a2605c43e787d90e7e1c641d7846715661a8c78d80d107a60f6c135429185a609bc0a682910aba29f407d833903ad0a4614885af02e10b4e169855d14fa0eb455942d3852222fc1ff8afa824f02640408127159206d41ff8b0d17522e4c184838f05d60d5c00c41c58132144c2ba81c50a6a1564169825f16050b4e6408bb2838b22fc0b881c516050b361168b86857f08b45c9425f8ed2061412f42a3901e1c4c6384291917e29f20c8c665049905c62b988ac808f011c16a40e385ae01dc7eb8f3c815b0ae405640c38f9e1cfc07140a785d60e641008f3d056a0e2c61c80a68133030c04c81710322156c28984670d5226fc2ad851308ce1a8c4d78313137506460b880990322156c28984670d5222fc570822d168d0a2e34e80f92115064606182eb013205c4145855b0a26119c35188bf0ade06447ca8adc8517156c28984670d520a2c2ad86170f9e1cfc0d1428f86f60dc418c428b85d6156c28986170f9e1cfc23386a3117e0e3c34e826f06ae37cc0a6880114e62a4c5f6829117ed05c604c808102e22d3c2ba8b650f961f341168e830a6e2ba20b8c0c3010205c40618081083e0bac5a7855b08ce1a8c2b7819186261a741ab8e3c82e315d41d8817107ca064454f41718ab6119c3518b4f06262c72071c597029a09ba04cc0c30ab6020407181710a2622fc2338efd0d52199404c90e3139a3afc4d14209849e132204cc55b02e2144c23386a9117e026410489a28133156c28984670d52185c3e7873f0f9a202477e8665117e0a2c159824701322b5c1c3887d04190a2e5528b2306c21a7409841718176438c2ba83b10aea156c3e584a30f9a19940b88e830aae0a2c1d18a80851706d478d834d160d05c65c582bd1555038e061855b01020a2c45f817103fe3a641ce90e301c626c20b8c55b0516144c30b87cf0e7e0bac1c5869d07920d5c1378df3029a20040b88a8685170f240b08b2684e3032422982cc8187156c0408271051e144c2338efd0d52199406189d9137a272c3f689b28187156c28984670d5222fc0618adf1f2a2d4a061d0e30ab6144c77e866508ce1aa40618aaf15121fb455140c38ab6144c23386a91dfa199430b87cf0e7e22fc40080c30aae0a2a061caf715aa1fb4061428f84e215d42ad80bb0f96128c5c087cd0cca04647418b5b10520acc5d082470a6e2bfa138c57507620eba07ccbf706ae192c7658c14804303e4010400f88f2003c1d4426f8d3a09ba12fc6a909d1082611689cc838b32243e641ad84e61094662408d84fe02341514131849e0554104831a814f0d5c34e8c311be6020c09090528143045466988b8813322fc3b48a788103029c04c8981014e026415f8099014e028408c8081070e0e1451d8a0b14aa0394198811f0ade0fc4845408181420264053813114ba06b450e8081147506b62ba81a989d6164a098c0a10132) (ReplayFast.packedGroup 6 0x43e03580a71486006408791311545043e0538387028e199413240df87f22a8a048cb5b0a162d62035c0a700d6043c09480df012204445558aa515521aa43b4880f0e260cdc214411186c609145a7809102961cfc2cb814d0222205a0a5c80d0f9e1da48548b888253043c00c8a49149a156c2b9814b0b1a1f34404850d1f2a0712087c10f010101ae053811b014e01ac0948a0500d6055455580d102da2a920aac06b1552156428c8efd0cca045c11e4129814e04a40a5815482db0e6408b8589095607247b282cd044e3e9431287bd034a416433780d70c9a11ec87f83c30241055608b858909563e94332855d1df9052e0a585130a322e5a0a5ca4b0a162932094c0a70b0e045c2558fa5004e19942ae81291df902461cc82eb22be0d540cd828906d2024208dcf9f022e162445d81930332052a087c5290235037e74a912101be034c087411b823605b408d819d012e07ba0a5c4ab1eca035c7d2826b1fc1051e2ae85751dfa313c21b81d10e2d04d628590948163138c6f140a7816226ec1db89cb02d6029c84389cd02171aa423140e18ed227a2058c9790032272c65589ba812b065476b407f895643fc0d7813480ab15b4036402182823cc200ec02104c200841c9810b003a08040a382b3048e04541cd805517de025416b8c2b01c201fc313827500ee0d4c14380b10a824132088c37508e100760a38111021600740df8021053e052c0aa8a308297042c0888147053e00740df802102aa2b6c00e814b0b420e1c54841558d3a0acc1c9824f1d460d842d980e1209605ec0b94147828e2ca20a5cac1124a2ee20a3c10b003a06fc010869d06c216cc5e0815505da03941904111821600840b0802102160f24594410b8296007414f810b05620d340888ab9124a2eb2088c01d053e00840a5810b056606fc0888201022a0e6c02a82d703d2051c45c4111870a0ac42d0823e82170084159839310520e5c08a810b0222073c07d8eef00fe009412e82c50502094463b8ada85632e8c560812b176d08fe587812b1505052e00e829f02962e520b8c23f0a3605c20a5caad170604ae2b183fe803b0084130801c8237457480a83d4821f046c2a18541045608a41ba810f07aa04ac0a5426181d21984130429fa1c60082149ce83053e015c25b827901fe035c2258024844f045c11342718892191a130c56b118107ae0518e90811b0d6c04641498736045410085890612112425582bf0291026604c807280db01b442040f98b0a03ba010c02104e22dc45508b5101f22d9c0f5826105262902130c115117206640c980d7056107ae07c8b6716a200845b8856b04e23184575857d0b4232045208b7703d6313c1a3834916ba2c7c845869d0a52326432a865b00e6088c31b86e481f32d440108b710ad606ac5a8802116e215ac1388aa115d603e41308b5c81f30ad4520834f01f10ad615a8b1e8393045c2c484ab1f4a2f8c7b241ab822a14142c48309089212ac25081ab034a3d9406b8fe119b63c2c1e181c8859b0e6408b8589044e112425584a1035606947b280d717c62302041c35701050a2e224828a857f155427b8f64829316241008449022e089c255855502923f12041c69d05d6020c1934295827e05760ae8016851b03fc3d8428b81de1614255823d1eca2f8c1f480d71fa109c6010839504fa2dc2036c0e7089212ac036828c825f196c097402188a200741388aa10ac60ffc5ae828b00422d9c149c34d01f324945ba40218d3a0e3c0df845105d609bc1ab80f9073237cc01086f48517114400e82711542158c1ff8b5d15d62d441458b1f06722d9a138c451003a09c45b3828b15d608b45a8428b869a16840c0878d06ce31043a58b510cca1dbc15f832a84e3114400e82711f2a2baa138c56f0afa2d441308b5d069e0e141d6829b16ee05f435a892b163d0986175869d06ae0ce471e423f8abe311428d885d0a7a09c2117c3950ade445c11741ed876a38ca099c23f012e04ca084c37506f60bbc16e40918212028c0b281ec803b0244017801d161e2dc40508b94803b02440178261176e32045de8b7121c62b2c1c3801d172909865b883df172900761308529003909861a48bab009e2cfa00ecbb719022ef400e8b9481430acc05041af82260092003c775000d02460178091163e2ca4116826115b6438c54883870ac60acc1c983df16621a7459b80f119021c840648b430e7a02ac294820b19522d0426681ae84c308b456d90e3027a2a4201cc7ff0a9214a42c2803906bd091634e8c29047f11c445d83770326066408d807f21fd067e3748cc8827b07f4122409d86ba067c0fa4091805e04f411f90e3012208b45418563013a08b458490e31506006c580834920ca032408c828a812307f404e90e301460d9400d82610ac60e1c1228293190202443908baf0e7a14a414a820a852707f44a18ba302320b34064828a84c315f45608ab919020e141a48acf18fa0a6a11fc23f045a2baa11fc26102320ad41458aa1047e2d9a130ceb1225e450c1308293049104f6017813d16a2028c57a81339176045c0c9819900fe04ca09ec02f16a2438c5568365027a1a741e48155171a08fe06480f0827b028c5c1892703fa0b34064813d0266123c242848b20ee08fa161c3650146067c13c81f50d760d0a12dc32509a1078e1c981e2848b0e1c78d87811a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa4332873f15d214a43728597133a053456881191e5a0c6a039c05506c602b42848577017a2a742858517153e2a640398a9b07ba1f2c15287cc817b02b428485770aba02f42c9412f8f962dba05ec05506c615dc3e687cf1d061cfc10e91030b2d02b62bb8055017a2a742ac884f0f9a3a0c404836301ca2a5c2338ce70ed205f40568a9e817b15dc02a855d0b221f343e7873f06c61a742cb814d017903961b1838f010609ba061c55d028e08d40c540bd8eae0a3c1ba8f2080e7326434e838f025e00dc32a8073044605b2056c5290495005e6738017096d02660c7829a81070bac656816500fb0814056405580aa0bdc053816100aa0bdc0538053056603cc076818700fa0394751821505ea053404181550a160ef425e87cf0f5e13440ae80d1196e0ed407f81731dfa19942578cdc81070204517407d810602640688c8100f9026604181c502162862041c0810aea030c5358a61141e053c3e5405380aa0bdc053816101da02640c382f700aa0edc2b9869d026244bc758886905ea05540a681670192104432885930a1612f418180530f9a1f3c74187a70f5e13442f3815d01a2020c5fa8fb308ba0ee40c4886d017a110c1fd8d150d4e1a941e0415d83be2862098c573038a25cc2c980d10f9a3a0c5fa807c81db006404cccab00a9020e36d815480ab0bdc053818700aa020c04c8575003203b450940998d3a21a40ff838f072e0bac1ab8317057617ec04c40ed8032020406887cb0f9a20240ca8a3e81a30064040815d01d9020e0c382f7014e015400c8a13035e1a741c7808305d60d5c06883391819034617b80a7030e01540d780191426020c175869d071e0d5c18b8df3072e15cc2fd8257203a422c18582630a8e0b8419a8c910d860b4418681d10a1604c204cc17906ae0bac34e838f01323032041c01901020574068807d90da001c503405580aa15ac09782f7014e0e3c34e80370caa020c0c38a1300fa28dc068cc81147d01f617b80a7025e0e3c34e80370caa015464c807308920f9c2c280cf12ee12ac24d405f839e282202ac56b025e0bdc053838f0d3a00dc32a808303463f540a6816700aa017c03e8b630ab222fc5b2407d8aee06041a682c10a26107a02fcc9900e6308c03e8b630aee156428c8877196e1f3407f8ce1004a0fb402f407d8aee06041a682c103aa146403e8b1b06c2067a02ac18700aa15d457080d103c221da068c0d1162101560c380551339068e0eb856b025e0bdc053838f0d3a00dc32a80830aee068c43b81b51539068e3e687cf1d061cfc49681a283c31f344048ae90ed22b820ebc575025e0e3c34e80370caa15ac17b80a70106061c0eb887715cd075e3ec871915c20af453941d180321f347ac8a12839f0464013412f8b7a16fc09741c58aba156c50541b39d361f3a0d7c019034b020451f419f84ee18dc1554199838606ca0cac769146d064e2b787eb10d105260d58148830f0bdc11680a682f717042de86b682e7320452d415582aa287a0aecc8114b905566408a5e826300643e58a68825304ec09c808b01ad03b600c8a6a80cb15b403280e701d9049e573851715c503362ae855914fd030e00c8a2080ab0e3402a40b98b0a15ac14540af8b0a12ac89540a780f604c40578aa3018601ac57680a7122204a40df800704c22df2003c3870aba15dc3e587cd0f9e1f647d98e830e7e1c642ca8bf5024e0e7c02e818906a202e40668006826301ec4e540c380f6029c1db80af15460e1c0948b810a5201ac576857704c22df43e587cd0f9e1f64741873f0e3216542cb839f164205f40a6834700c102be87180a7968a01ee094806b0262030c2db8cab03ae029c2bb807b015e0554137814d22b2165a0aac57702aa1f2c5c883bd172505561c3857703fa1f343e784eb1d061cfc68b8b891716165410f8597207206240ae40af8aee07f40eb888f15522aac55381730a1612f41de826f196e3f2c2338efd20261f3c0a6805d03121a943538667017a1ebc12d407b8b6e32ac0eb807b015e0e1c2bb81fd0b261f343e784eb1d061cfc68b8b890b2a087c0bd8596815f15dc65581d7154e1f2c5fe84a31a2a1f340be86650d463a0c2948c99042202ba053ccab03ae1a741b18a7515e215d43e587cf014e2b4a061c12900d605540618adc82f70a5481c417399022a92061c0c3169e2a4c0b9817b00f714a434e838f06c60bac42a86b50da237cc18b807b0dc905ee1c3857716962d1c27587ca82e71a741c780370cb619540bd40c382962a4c5a683bd018605ca0bdc3630a52326411186e500e618dc58941738a163f2c0c78b4682db07843724155a28604a2098c9bb025205541b1869d02960edc4e9898d077a1f3c39f8131136105564dd816b0251051e2bb8e830e42165410f90650b6a061c0a3414b8aba156455441298252290c0358aed02962e0445f855916fd052e0948a4300d62bb40da8aa300320c74036c56d072a01b2094c12900d628545198cab010229346408a450792289a0a3c031002d04a60358129003232ac56e81b5152504a600c806b02520e3442081670ada308c655869321162b745a685590a3215dc65590930b221f345a382eb06ae0a4c0cf41299cfa26ea088cefd051a32da087c55d0b25037e3e783bc814f1cfc098406b80d6029c08780df014e043c035855d1f3e3e5c5c0810b16f1) (ReplayFast.packedGroup 6 0x19d4339837500ba2afc5e5809f04b9017602e81fd09c20624352876b088a040c397870907b20e9c1b583bb04860bec2f6408d8aee0e140d48aba809f006c0278027026629d2027c02701420acc0798a7d0aea1f2c3ec83df01b500e607484ab1fb1006e05380390aee013c3e587cd0ab63ecc07f802704c2006c741802710522abc5fa8ab7056615dc10e817d072614a415b872102462ac40fb8ab506ca145c0f6401b8ab615dc3e587cd004e3ecc07f88290566202474183630d3a006c2518d151e42242433286a306ea1ffc3ab8097190e15240b2904d0d0e0a0c1a9404f804e098455980a7004e058455d8c811592013c5464039804e023453b807b004e0acc0798161018629e423184a30d52199408c8a8105b6006c01c408386aa020a06ac11b0291034e1cb9138818300640e240af822602ba051c20301f5027e3568220813b06fc076407b85ee01ea04bc0d504b100660df8018812310841e5408d814201aa02dc05b0815022e1c4855902be01fe2bb81b30b210196790855280c310543e5402780c2025c2bb87cb004e01fc04b406180ca270c013c027012e15dc0328073225e3ac40a682490192034c04580610a5206840fa8347013e0234048838507620e7a048c07316b2028c5aa408d834e2db45b485590a2e13d2030c02700ca025c2bb80fd01220e140468061018211d2046c0271d6244bc12480650542039c013809701fa02441c285770ab6164c3ec8719073e0d1c3e68eb1019244bc124814d00e608bc04680a316be3d645a4408d969a2d8c0468b1a8123156c758912f0492022c064814d00e62d640488b5b01463f2c5aa818f0a5e02745a940fd804e3ac4897824900e608bc04b857700ca069c5ab8b6f00c22d841618b18812f025c4ce8027012e019457280fd15d214a404b912f22ce3ac4573814d0192034c12480a3032e022c571809f03e903f604b807315be44bc7588ae7029a032412483bd0146022c3ec8ae30e3214bc23a809d15c1039e04582908147156c1da851701461f3c2c6853b0a7206f2051c7a70f5e232a04fd12f02c6459c2168427085d01960328097133a27142ac85770b2601fe03982670f9a1f642758719137e0e7c1a38f5913750196013827d06e21d8c0b18f5301ce12ac87f807f013e0192013c0a3020215dc01380ff043e1d2439f80fd00e626f474e89c4820303f404b899c81fb028c01380fd0aee03fc10f87490e7e04640538e9d169903f6013809702322b7206dc71907c5028e4c5802702322a4a04cc80d0e921f3c0518590804f036c07e802700e626f404c89bb137e26bc1ac810481fb009c4c540f59d0607f400bc237002d030e2ae855b14f902de7418809014709b46734099870e11d4061877e80c30d2404c402781b6028c013901b016e01841c3857701ea2db448287cb0f9a1f3c7d98e830e7e041c2ca40f58aee3a7439e873f1d061e043e7859508ea1f2c5a58b1902fa097c5b04061870e15dc0398b5700c21f2a05bc57701fa2a6c3e587cd0fb23a0c38c859508ea0402013c0db014603d405b8027024e0e1c2ae84ab02521cf410680c903e62c6a094c5771d0620242ca850d0df6137c332823d16e5049e2ae90311d39041e10582ad0419041619f837b0809009e05b807316b2142c28b8b5b004e2d52030c7cd0f9e1f64741873f0e321654105839f02fa05341a38061162902de1c3855d0aee02dc7e58591068e05f43e7873f03e2082a07ac0db01ea2a742858517153e009c54c410182fa040207ac0fd01ea156454e40db81b6025c0398adf020a2b9c74e873f0f9e08e45724105812e29ca06dc09701b62b7404b8107020a2b9c04b8e9d0a161cfc3c0847515d22b844738ad0820b29fc28585170209041e0398afd0a16145c57f802715f1041653d80271501028e28481050146406c2bb8cb71f96041c07a85910f9e1cfc1c2820b02a2056c1068e9d0f9a3a0c4828016820f142480d85910f9e1cfc03980fd0b2e40e45ac88f50529041628480db812e0414539853301b61f3a07ac577070a3f2c07a817d06920402082c07315bd03f60398a94814712ac28480fd0a661f6438c838501460e7a080ca93150a097c54b40a39bda04a409d86cf002a028c05281e71bd20c046ba40fd8a1214cc3e68e831ab637b436186d90dba1b3c294852f0006379c6df8de90cf6177434587f10f0e3c5c39681050b2a3e742238db30ff6376206dc73f1d3a2b9a060c7850efa04ba019c0db07360804897856f01fa0e543c582b900660e0204bc097024e04c4107915d1d620e542b7878b018237c4897816322ce08b410080730b1204043f58193215607740ed8c271eb644742a481071dda1b92098c3bf012d049e1fc8097845a049c04b89d2824f049c2ac822d00d6170c74e4127845a025c4c640bd86b244f204bcf95045a025c7cf806b16e62d8c056c769102a1c6423a4097845a01ac0568e9d07121cf439f88090f021f3c1de806b0ab2025c05e839f1d1e066c1a385710b22142428b8126812f06748ae839f068e15d437c86170d46142434b81f5012e0f52093c1eb03ea029459c40bd88ea2e2a056c22d0ab23e7c7ca8aab0ae6142c2a988090ed22a92039c2f700f601548a1822d00e62b9c06680ad024e142c57484a30cca0c7c4ce40ad845a01540728ae10d3a0d8c2ba8a730b22119c77e87cf0d46)) (q (ReplayFast.packedGroup 6 0x6c01880cd00b501b6018808b1599019e00c8047009e15ac00881ab0062019c1d680cc808f006400d8031008e283202ec0310036004402780391405011e00c801b0ab2016a00cc0310aea006402e8057008e0e140369085073d01b61a780f680bb02b402e806d13d101760568031132100662ba80310032015c023908700b5011e02b80310aba16443e7873f0436420200cc019008e009c02e854d00da260a02ec031004e004402d8559141a0eb411680cc80b70e14018801108ce13d477e86a3068e0d3c0c88a00808f00c4843801105663bf433287ed1e650066018901b0aea16443e68809070a119c27a8efd0d460d1c332805b0ed200c400c80e100da264200cc019002209344ba80d305020e5c013809507260acc0058eef06a60b2c02382c680b7006402b83b7034900c602e809700ba027401880191cfa26f2018c05b00ba00c402e83af0f0a1df424080ba806300642b6809d037e00c204cc01109463b347d9406b815201aa02ec05b00ba02641db89768133017402980ad12fa026402e89768133017400882ff1302156c25186650fda25d202ec011004e017401580570ade02a40b589a1190201ac4ec405d804e15bc054802700ae004401580ad00ba01ac4d1405d80ae009c00882ff204e02b41c2806b13ce27a428584f51f960e1402b806103fa345c2b987cb08c6128c7d987d30c1e19cc33a866700b901ae08f856f05660e440ff839701463bbc79e80d9019e09fc09281e480af009c00d83b68023015c0a58099003200442c4806b04020294053811703920064224856b0aaa12ec05c8271172e2aac1d9851902ad029e1ff898c814b052c008806700d5015e008809900ae15d403583af0f0a1df443b89d2813302640538011014a006c027811701722932052c0a512f1029e008806b00f6263403689d281330044060805712f1022e2ac808a80db02ac74e401180da15d4008801b142a029c1d787850efa21dc579406d814e15dc04c806d0aba456483c406d8022026405b804f019615640a5806d172d032e05b8577009e032c5548aab0a320442065c04f00da029c0458b96816f0eb405340998022006c02782611465022e1c2843c810b0e141a78c4f051a3eba041c10b14f101862bb8098802300444cf403198be112407c40118022018401883b7004e25e405d89d30b0a112405385770a32056443b808b1dfa119c65b8fcb0f9e26342b586650d4603fc0be87af03fe0c3c2aa808509760b7a018c03100c315644e94031917e25e401380a71cfa274c065898c8023004405d857703fa20bc4e887cb0ab63ecc23184a30f9a1f3c35286a70cce3a0c05b87af19ce06340c484e120261114081872f074e0f6432983bb00c200c426889d280fb0e2c1aa807d01060bac8078cad0411034651a81b51529032e285808a8183047401340ab8e7e037a040c027142500460408011004d02961db802680a7014c4bd40a18e7e0fca04fd0870ae626a409a8224812f44c400c408d809e15ac06a407b84021364027856b0892162411688bb04ca15547c083d680cf144c2b9829680b744c4027405780ce013e027805b0036006402b812d01a1015e027805b00360154040801900ae29646408a5107be28d202bc04f0aee006c0408019070a015c3e587cd09d628fc61e8a6080af0e142ad804f0032006c02b90e300f6013c2bb82d880f7320405b840f09e9015e08c807b009e32041c2855b0aee006400d83df140e21b402b405b80360064524855b0036023402785770032029c43383850f963ecc25184630f9a1f3c3e986730cce19a433a8e83016e165402e84f480af1f2c09e8fb30946118c3e687cf0fa619d433986670cd23a0c02e8594809f006c00c804f00ae438c5094057845a016c027c01b00aa020400c804f143a288450b8573142a284c3e587d90e3211d41e7404f809e006c040801900ae28fc00d8057022a006451d807b8ae6006c00c87cb0f9a20240ca81ad1449015e1cd81150402006c04080570611013e00c801b009e006c00c8a33003601ec046c0810032293203dc01b0032281406083930ae6025c08b801b070a07ec04080190b261f3c3ec873f0e320834105839f01920be4513877b055e01ec162839904a20b3a03dca4d015a291202dc01b00f602048978423022e3f6c45d4057856620a4071404f80f601ac50b401b809e006c1c385770aba164c3e687cf1d061cfc2ca90390b2e04fc01880f4809f009c0278039009e015c2ba801b0aba029408c84af026e032481c873f0f9e043c00d40578aea013c00d855d004e04cc2c987cf0e7e165c0a690390192046415981bf07260f7c05582cb00ae042440b405780ae1f3c39f85970aba40e401887d30f422bf457d8af9117a054c06584a3076a145c33a805a80af1f6438c87cf0e7e3a7423a8b04809f009c09985750036029c2ae85930f9e1cfc74e8af28037009c871801b009e015c013808d0ab60984553408d804e0acc079901a80af009c1c98577070a0bdc0468261154e1f2c7d987cd0f9e1f4c3ec888f1d061c645438d15094608741cf828506b21a8c30786670cea19cc0be8f7b00ae017413c8aab0a5216145e5810d0a01023601383930aee0e1415980f307be02343e58fb30f9a1f3c3e987d91d06202438c821d073e11d444c8a8b1a2a128c790890904ee09d4351860f0cce) (ReplayFast.packedGroup 6 0xe627c840c80670954007402f869e0d3459540278ad23a4c01f87e2803b167c2cc9072801f0074007401b86ae41a200bc43902de00aa008c3b50055003e013800f00220d5c175801b071a15bc758869d193e422a008c06b001e006c2b78e95009e0044354818500fa017a008c04f004e003c34e801b0ade02ec04e8c9900ba12540c0803d17d63ac4620826902ce1044332805307da18dc0fc400f805e009c00d801700a6004423c80870176003c03a402f80b6006c00b804f00be0564013834f070a01741d6839f1cfa02ec3bf878100ca1e9c3d78171059200ae017802b008e0cec4e0402f805e011a015c02b011600cc1308ae28067011c2b28055070e212c3bf839f068e00e408c87670cca31040be8067006500e61308b48806700e458b8b6b1daa3204019402b80aa081c015804680ab011c37e804722360152023c01d008d00be01790f1000d00be01586fd2236018c4d2807f070a0d3c1cf877f10123a0c2be84c512360a6c05d86a302fa148428183e700322702015c0550056076404a80068057015412a8095000e00ac030873d1d06273c4d2802f1369018604d88010d92018204dcba51d3a2eea04ac07f02560d3c4928bba80ff09545d3807f00aa2d54874806080ff0954492834d00662d5400c8b7b0cda2cb45aa87ed16f5018612a89da80af08cc0cc8050805f339c0be86fd0ace14b41b2807f00662fd405d802f138101564c9883d00ad00ce03086fd00c2434c4f2401b8136017400d80650142015409e83470022009c01980e50d3a01ac0788c81019202ec029814303c5006e02e8055012a004402d802700be00cc00d40959956009a019c0950065028602a805d009e009c1c385a1002201ac04acf2f00a500a604a80291769027e2b2844909b9027600e809b845a004204cc36d18b1008e48c8022812f20f400e40958052060458640938962007201bd0fb078e3a3401b408d8a8a3ffa03fc273072e339c03f84b68117007425880858b06020e2b382a6810309540bb407f81fe05f405e833d06de05d40f2407d8af20a8c37c407b8952159420e829c80a308cc67b81cd1ad1008e6108bc7038230da000c05100460dfc1b980010ca20b1c28a4075809e01ac1a5805a80e70e64090902080db120c2aa402f896a0062003c007005d01ae00389ec80cb001c4fc4061800e2ec202fc00713f5017600389ac80b7001c4f14057800e2b1202ac0071335014e00389b8809f001c4c34047800e27ca01ec57d069a06042d0853706ce1a7a00cc567003100ce00389ed0692278a018c06f07dd0076003801c8057001c7cc801c8037158405f40178036001c00b80bb0a5215bc2bf89c88037005c05d80eb002e02ec00d8213023e2f2c0cb844d0049006e00b80bb01d6005c05d8075003614a40638eb08037005c05d82130a520e4401e8197192a454c26a821707d205a40b18092802f450c00b90d70dfa005e00389e3002e006c0158033006100ae00b801b005600c600389ad13da0b8c1a4818f0659006e00d8027800e272200dc0170ade01aa00cc6fd02fd005e883801193ae001e008822d0032001c2ae801700aa006c01380570216268a003c01700e632ac01380190aba005c02a805700c232040fd801b013a0bdc1c38d17000e279a00cc01700aa015c03980110062011c00c8cab0186020a023c031002e015402b8c8100362644013c01700aa01cc0088019814601f200bc0190022023400b8019009e0044023802700722b7a013c1b5004d011e00b80190036013c0188011142e00e40684027802e00c40088019009e00e454a4019802e00644ef80170a32142c02b8052803300640138011036a08b400b89a0804f009c00b8052804f005c00c855d0aea16443e6880900ae1da44ec8027002230644d08011072e0acc2ae857500c90066018898f002f005c0088019008e013c01c856b00be017402d804f0022019e2558119089202bc2c280ef01ae04e202ec0170032011c02e805f8036144c28580ad14bd011e00c801700ce017c1db80470aba0ffc4bb40478032005c033805f01760044116804680cf015c02fc50b015a27a202dc55d07fe006c51f4019803215741ff801100b6013c01c801b002e017c03386b507b62892033c55d07fe28fa02fc55d07fe006c2858a3c80b7006402d855d07fe005c4bb83b70a16260a02dc01900ae004401382b30aba0e5c0188c190132027a00cc0170032016c02ec011009e15d4018805d0a32147403681cf15850176027801b006200445078a0d0a2e017a02dc0170a26017200cc0170032015c05d9161008f00c402385190a3a0ebc53f8ac305921dfa023c03112e1006600b850b0062265a00bc05b0aba15d42c887cf0e7e3a7483c87cd071207ec00b80470032006c0088a5f05c63bf43bb8665055e091c50f405b802e006402d804f0ad600c400880d50199016e02d8575052d005e033857703fa15741c4807f0b22056c0a887cd0f9e005c05040678032011c02e8011009e00e401880670ab20e142d08abc80cf00c48498a96808f004400c8575008e07ec2ae83890b221f343e7873f07e642040ad8151002e41e4027803900360044040807b086a28fa00bce83002d016e00d8031002227fc03d809b141d011e03380470aea0064008805b086a01b202dc0670032011c027857500b60214036405b8032))) (q (q (ReplayFast.packedGroup 6 0x31a00ec01b0db2030405b8013801e027406187ef00263fcc36980a3000e024c02b848300be3a04211801d0d0a0e343c590e50361006e00780a3000e001404e801b0056015c61b801f8156032405680c30906017c00e8145223a01aa00dc00f013a030c051801b0126010200dc0b91b35003e03a80930146001c002809d0036003c031806d0386011c755803f002a0202007c0c3012602ec051800700361b4c363800309c636f40e1800f1ae5006e0568d8f0042001404e801b003e018c369800e80430084051809d000a001c00d801f00c61b4c0618093017601740e68d0d1a0a340c01e86c7000619ec1808fb70fee1c443f887870146001c0e6809d0836022467e874519fd008604e80050036007c03185091b7636f4027808a803f024c04e80c301463c44006801f1fca080401084850156032405680c30071008606180a3013a024c788801f040200347f2802d073202cc05580c90532026c24280588037028c04e80c30036025c7888085003d006e00280170da6028c063800f814600cc06880b4800b00dc04e80c301460014048800f003602f4010402f8162363a010c0070ba2015a00dc0ab0192007c1e583c70b82118402c400f800a02ac06480ad006e0274061800f073208ac401801b0042118401c4021890a03aa00dc09d01d9003e002809d01da028c04e800501260324007803701221d5410a824120ce030c00d8021108608ac02b809900f6001a010c005015a027406183cb1d1a05ec370401b9d0e034c04c89ba801f010c21940058146030c04e803700ca001400780bf00e6011483380210092010c42180710036014c115837506da0e6c18a802f01b202847ae82a88043028c061809d00ca003c02283cb078e036c05280bf08ca17341cd8f5101b1001605f9067009a417c38283cb21f61704002907108e500160528fd3000a0db482582190169003e03280bf00e6011404e80a3001e01340104073813a1b640748ef68043003c0218049017e0e641158c8d0042419c000801b0552072c13d844909363d6c050400fa1f60f1c03980df001d01c6024804d042901960518097018602ec04e804520ce019436c86c3019601c400f81b700023c441e581cb055216fc6518077018901c60018d8909c63762032c0a300ca010c02680dc80cb027406a83c6806f00dc0518bdd013a419c0618201036e0dcc1be8315186e308462682fd18a100de1b98201013a030c0518065003e00da032c37306f20df41a086bd0d86038a022c09d0186028c3fd804506fa0de448c833d00c90116061809d0666011400490fb01c90116061809d066602941f78fe10b9216f4067804509250196061809d0ff60eac83380a306fa0dcc5ee831500e21fbc0324071813a419c0518bdd06e60df418a80c307561fec0048ff100cb0aa40178c50808302cc0378ff30ff6010202ecd711ae6013c674405592320252029cd1d1c6e014c71d40218152038404782148003030c051806500021b7402e80010dae00d2000c02100aa0194000907d015e030406b8071011d01d606080828037001c80f80751ae900060328fcf012e03c400d80210146015406380dd0196035c05080db00e20004405801f04620e6404d84ec81bb0354063408f809211941e5860d0b820162010c0a300ca023c078801b1f9e008436e80d9018f001c046c0c71a0d0086032808f011a008202ec05d1dc603ba010c0c10935006e83380210baa0e3400d40398aaa1fac01c86e0811f1f147ba8333011e033c27680dc81e3030c07880650146210c1e390fb014103c6032804920fa0f2c2e084ed018603cc23980bf01e103ce10080f080cb025c780806481e3028c0db402b99f236640158d9281df007c05f80b681d3029405b40c79aea07346df409181560324382804d08d6118404885550b8203a40a280c7098503b62f980bd078903ae05580c90aaa13b42e083c481d301340a287e32091039e36c803a81cb028404f8049079617042de84170985025605580c91eea120c02c401180220252057c0a520f9011e6bc8d73008e35c2011c023000d009e22a849f001a009a043c0c1014e02ba007c087001d020e041800e80bb01740074027804e003a00ec01d001d038e879800e813f027c007407b80f6003a042c085001d0206040800e811b023400740198032003a070c3a1001d037e11d800e81b70e9400740d983a6003a06bc253001d00d601a800e800b001400740d59152003a069c8c5001d0346848800e819f1d9c00740cda1ea003a065c59b001d03262cc800e818f148c00740c38a42003a060c581001d02fe2c1800e817b12a400740b98dfa003a05bc5ad001d02be2d5800e815b169400740ab8b3e003a054c569001d029e2b3800e814b159400740a38a5a003a050c29d001d0276295800e807706ec007402f805e00ea04dc6af05e5025625e850f02ad022e68086df1a11021e2b28fd280ff38c468e802b1c7501f60088dcc80cb01946834075837e025c10d406d9b7a36ec0238dc280d719fc3704067801e106400340659bce00ac6e6406380c6340c68580471a0901861a2806080c7018c6e8804f1bb9018e029802b1b9501863fd834280bf121c036405d8a5643ea02dc0971351015631290588057100c015405387fa00aa027c3f70055011e1fa802a807b0f44015401b85d6006a010c1dd0041) (ReplayFast.packedGroup 4 0x130c2e785c10dae198c01a4009840a07fc10180231d020092003c483017a024c00680091f7e0fbc2aa85bd0b8e3ff40058662800b02ac049803108aa17240068bc50986017a001c0010d96000c04986dd0186001401780ba800b024c04e80010dbe001403186d7048200d2002c001013a030c05180b306b600b2000c001017a000400286d901a900160008005013a028c0038017002200ac010800e802324647ba84ed013d003e0518066800f001c037800100d2035a003c0a3013a001c04b8c82800f000405280051e15000605380010036003c0518007013a030c00e80110066004c00f4011800e024c05d8185030601bc030802709163fac02d8029002229e200fc01d0002006c00780a3000e015c00f803398a2071c5e3401d803a1b0c01d401d81ce007404e8001000a028c003801b004301fc0e38d06803b0274061800f0ff600041a1801b0146001c00280210052025c00e4021806217240608201045222ec24981b90d21007605d818300fa016a000c0a7013a003c0608f7509da028c48c84930aaa113c000809d0146030c04b8fe91e21000604e80a3001e015477f8001018601e43fd8007055202340a0804b0049006e00780a3000e0274061801b1fe61fbc010801d03fe3a040284021813a030c00787ef1fe6028c05480ab1d02)) (q (ReplayFast.packedGroup 1 0x541f780cd184e00d2002c09d0156000c05180c3000a02f406480070012017c7df83eb0032030c04e80c90156000c00380bd01460004002800900be) (ReplayFast.packedGroup 0 0xb9010e01d405e800300021b5c04e80c3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26660 : (runProg 6 (evenMask 217) (s26660,get4 s26660 0) p26660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h40 h56 h63 h80 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u32 (R u24 Z1210 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1216 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1219 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1221 24) 32) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u96 := (R u32 Z1606 32)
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
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have good : Claims4 f s26660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4905 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1833,Z6090,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z163 u8 8),Z4104,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z980,Z5067,Z980,Z980⟩,⟨Z1976,Z6410,Z1976,Z1976⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4334 u22 22),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨Z2238,(R (R Z6782 u16 16) u80 80),Z2238,Z2238⟩,Z3318⟩,⟨⟨Z518,(R Z4742 u8 8),Z518,Z518⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5515 u23 23),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z749 u16 16) u31 31),Z4931,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1855,(R (R Z6174 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u113 Z2605 113),Z7590,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z183,Z4155,Z183,Z183⟩,⟨Z1035,(R Z5097 u22 22),Z1035,Z1035⟩,⟨(R u103 Z2027 103),Z6541,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u126 Z2990 126)⟩,⟨⟨Z343,(R Z4388 u23 23),Z343,Z343⟩,⟨Z1360,(R (R Z5327 u20 20) u23 23),Z1360,Z1360⟩,⟨(R u124 Z2274 124),(R Z6840 u40 40),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3355⟩,⟨⟨Z547,(R Z4771 u8 8),Z547,Z547⟩,⟨Z1659,Z5592,Z1659,Z1659⟩,⟨Z2473,(R Z7394 u64 64),Z2473,Z2473⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,(R Z4961 u22 22),Z883,Z883⟩,⟨Z1871,(R Z6262 u40 40),Z1871,Z1871⟩,⟨Z2681,(R Z7717 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z4216,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z5133,Z1139,Z1139⟩,⟨(R u109 Z2122 109),(R Z6602 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u65 Z434 65),Z4492,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R (R Z5398 u20 20) u106 106),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z6882 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3454⟩,⟨⟨Z567,(R (R Z4803 u8 8) u22 22),Z567,Z567⟩,⟨Z1737,Z5958,Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4061 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z931,Z4996,Z931,Z931⟩,⟨Z1951,(R (R Z6326 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u126 Z2780 126),(R Z7781 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z285,(R Z4278 u20 20),Z285,Z285⟩,⟨Z1200,(R Z5210 u22 22),Z1200,Z1200⟩,⟨Z2205,Z6694,Z2205,Z2205⟩,(R u124 Z3100 124)⟩,⟨⟨Z483,Z4603,Z483,Z483⟩,⟨(R u124 Z1454 124),(R Z5445 u22 22),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2336 45),Z7088,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3501⟩,⟨⟨Z600,(R Z4832 u8 8),Z600,Z600⟩,⟨(R u103 Z1798 103),Z6022,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2526 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),Z4911,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1840 u40 40),Z6114,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2577 49),Z7515,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4130 u22 22),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z985,(R Z5075 u20 20),Z985,Z985⟩,⟨(R u103 Z2009 103),Z6426,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2946⟩,⟨⟨Z328,(R Z4348 u22 22),Z328,Z328⟩,⟨Z1343,Z5253,Z1343,Z1343⟩,⟨Z2242,(R (R Z6786 u16 16) u80 80),Z2242,Z2242⟩,Z3323⟩,⟨⟨Z525,(R Z4751 u8 8),Z525,Z525⟩,⟨(R u29 Z1506 29),(R (R Z5525 u23 23) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3990 u8 8) u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z772 u80 80),(R Z4939 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1859,Z6198,Z1859,Z1859⟩,⟨(R u113 Z2615 113),Z7616,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z187,(R Z4164 u106 106),Z187,Z187⟩,⟨Z1039,(R (R Z5108 u23 23) u106 106),Z1039,Z1039⟩,⟨(R u103 Z2058 103),Z6554,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u63 Z3018 63)⟩,⟨⟨Z347,(R Z4403 u23 23),Z347,Z347⟩,⟨Z1376,(R (R Z5335 u20 20) u23 23),Z1376,Z1376⟩,⟨(R u124 Z2278 124),Z6849,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3375⟩,⟨⟨Z554,(R (R Z4777 u8 8) u106 106),Z554,Z554⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5619,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2483 u80 80),(R (R (R Z7403 u16 16) u40 40) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4023 u8 8) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4970 u23 23),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6282,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z7734,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,(R Z4228 u106 106),Z247,Z247⟩,⟨(R Z1144 u88 88),Z5159,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2150,(R Z6618 u40 40),Z2150,Z2150⟩,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z447 65),Z4555,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1414 32),(R (R Z5421 u22 22) u23 23),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u109 Z2318 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩,⟨⟨Z574,(R (R Z4808 u8 8) u22 22),Z574,Z574⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4066 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R Z5022 u106 106),Z936,Z936⟩,⟨Z1962,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1962,Z1962⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R Z7807 u40 40) u64 64),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z289,(R Z4294 u20 20),Z289,Z289⟩,⟨(R u29 Z1267 29),(R Z5216 u22 22),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2212,(R (R Z6749 u16 16) u80 80),Z2212,Z2212⟩,(R u126 Z3195 126)⟩,⟨⟨Z496,(R Z4655 u106 106),Z496,Z496⟩,⟨(R u29 Z1471 29),(R Z5464 u22 22),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3517⟩,⟨⟨Z607,(R (R Z4842 u8 8) u106 106),Z607,Z607⟩,⟨(R u103 Z1809 103),Z6038,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z715,Z4916,Z715,Z715⟩,⟨Z1847,Z6134,Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z7547,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z175,(R Z4134 u23 23),Z175,Z175⟩,⟨Z1018,(R Z5083 u20 20),Z1018,Z1018⟩,⟨(R u103 Z2013 103),(R Z6446 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2971 u62 62)⟩,⟨⟨Z332,(R Z4369 u23 23),Z332,Z332⟩,⟨Z1350,(R Z5292 u106 106),Z1350,Z1350⟩,⟨Z2247,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2247,Z2247⟩,Z3328⟩,⟨⟨Z536,(R Z4756 u8 8),Z536,Z536⟩,⟨(R u93 Z1534 93),(R (R Z5552 u23 23) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7319 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3994 u8 8) u23 23),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4947 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,Z6218,Z1863,Z1863⟩,⟨Z2628,(R Z7689 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z191,Z4172,Z191,Z191⟩,⟨(R (R Z1065 u22 22) u23 23),Z5117,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u103 Z2065 103),(R Z6570 u40 40),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u124 Z3033 124)⟩,⟨⟨Z392,(R Z4442 u106 106),Z392,Z392⟩,⟨Z1395,(R Z5347 u20 20),Z1395,Z1395⟩,⟨(R Z2290 u106 106),(R Z6855 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3385⟩,⟨⟨Z558,(R (R (R Z4785 u8 8) u20 20) u23 23),Z558,Z558⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5667,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3710⟩⟩,⟨⟨⟨Z87,(R Z4030 u8 8),Z87,Z87⟩,⟨Z921,Z4979,Z921,Z921⟩,⟨Z1924,(R (R Z6306 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2734,(R (R Z7747 u40 40) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4254 u20 20) u22 22),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1187,(R (R Z5193 u20 20) u22 22),Z1187,Z1187⟩,⟨Z2158,Z6638,Z2158,Z2158⟩,(R u124 Z3091 124)⟩,⟨⟨Z465,Z4568,Z465,Z465⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5426 u22 22) u23 23),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),(R Z6951 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩,⟨⟨Z581,(R (R Z4817 u8 8) u23 23),Z581,Z581⟩,⟨Z1774,Z5994,Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z960 u20 20),(R Z5057 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1967,Z6366,Z1967,Z1967⟩,⟨(R u56 Z2841 56),Z7824,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z293,(R (R Z4315 u22 22) u23 23),Z293,Z293⟩,⟨(R u93 Z1292 93),(R Z5226 u23 23),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2223,Z6755,Z2223,Z2223⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z506,(R Z4733 u8 8),Z506,Z506⟩,⟨(R u93 Z1486 93),(R Z5476 u22 22),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z7192 u16 16) u80 80),Z2382,Z2382⟩,Z3581⟩,⟨⟨(R Z614 u80 80),(R (R Z4861 u8 8) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1818,Z6058,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3975 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z721 u80 80),Z4925,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1851,Z6154,Z1851,Z1851⟩,⟨(R u49 Z2591 49),(R Z7551 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z179,Z4141,Z179,Z179⟩,⟨Z1025,(R Z5092 u22 22),Z1025,Z1025⟩,⟨(R u103 Z2023 103),Z6506,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u103 Z336 103),(R Z4382 u23 23),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1356,(R (R Z5318 u20 20) u22 22),Z1356,Z1356⟩,⟨Z2255,Z6809,Z2255,Z2255⟩,Z3339⟩,⟨⟨Z543,(R Z4762 u8 8),Z543,Z543⟩,⟨(R u93 Z1591 93),(R (R Z5567 u23 23) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2466,(R Z7371 u40 40),Z2466,Z2466⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3999 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4956 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,Z6238,Z1867,Z1867⟩,⟨(R u124 Z2668 124),(R Z7704 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4196 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z5122,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2082 u120 120),Z6586,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4476,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1404,(R Z5376 u20 20),Z1404,Z1404⟩,⟨(R u45 Z2302 45),Z6863,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3427⟩,⟨⟨Z562,(R (R Z4794 u8 8) u20 20),Z562,Z562⟩,⟨Z1730,(R Z5688 u106 106),Z1730,Z1730⟩,⟨(R u49 Z2498 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4051,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z4985,Z926,Z926⟩,⟨(R Z1946 u40 40),(R (R Z6314 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2770,(R Z7762 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z281,(R Z4262 u20 20),Z281,Z281⟩,⟨(R Z1196 u88 88),(R Z5199 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,(R u124 Z3095 124)⟩,⟨⟨Z475,(R Z4596 u106 106),Z475,Z475⟩,⟨Z1447,(R (R Z5436 u22 22) u106 106),Z1447,Z1447⟩,⟨(R u45 Z2330 45),(R Z7067 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3495⟩,⟨⟨Z593,(R Z4826 u8 8),Z593,Z593⟩,⟨Z1789,Z6006,Z1789,Z1789⟩,⟨(R u113 Z2521 113),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4095 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,Z5061,Z970,Z970⟩,⟨Z1972,Z6386,Z1972,Z1972⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7847 u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z297,(R Z4322 u22 22),Z297,Z297⟩,⟨Z1310,Z5237,Z1310,Z1310⟩,⟨Z2231,(R Z6771 u40 40),Z2231,Z2231⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R Z510 u106 106),(R (R Z4737 u8 8) u23 23),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1491 93),(R Z5509 u23 23),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7196 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3591⟩,⟨⟨Z618,(R Z4871 u8 8),Z618,Z618⟩,⟨Z1826,Z6074,Z1826,Z1826⟩,⟨(R u113 Z2554 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4906 u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1834,(R Z6098 u64 64),Z1834,Z1834⟩,⟨Z2574,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4122,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z981,Z5068,Z981,Z981⟩,⟨(R u103 Z2004 103),Z6414,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R (R Z323 u8 8) u23 23) u39 39),(R Z4336 u22 22),(R (R (R Z323 u8 8) u23 23) u39 39),(R (R (R Z323 u8 8) u23 23) u39 39)⟩,⟨Z1327,Z5249,Z1327,Z1327⟩,⟨Z2239,(R (R Z6783 u16 16) u80 80),Z2239,Z2239⟩,Z3319⟩,⟨⟨Z519,(R (R Z4744 u8 8) u106 106),Z519,Z519⟩,⟨Z1500,(R Z5516 u23 23),Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3983 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z750 u31 31),Z4932,(R Z750 u31 31),(R Z750 u31 31)⟩,⟨Z1856,Z6178,Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R Z7596 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z184,Z4156,Z184,Z184⟩,⟨(R Z1036 u88 88),(R Z5102 u23 23),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z2028 103),Z6542,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2999⟩,⟨⟨(R u103 Z344 103),(R (R Z4396 u23 23) u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,(R (R Z5328 u20 20) u23 23),Z1368,Z1368⟩,⟨Z2275,Z6841,Z2275,Z2275⟩,Z3357⟩,⟨⟨Z548,(R Z4772 u8 8),Z548,Z548⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,(R Z7396 u64 64),Z2475,Z2475⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4014 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z903,(R Z4966 u23 23),Z903,Z903⟩,⟨(R u45 Z1879 45),Z6266,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),(R Z7726 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4219,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R Z5150 u106 106),Z1140,Z1140⟩,⟨(R Z2133 u106 106),(R Z6606 u40 40),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u124 Z3084 124)⟩,⟨⟨(R u65 Z440 65),Z4493,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z5403 u20 20),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3455⟩,⟨⟨Z568,(R (R Z4804 u8 8) u22 22),Z568,Z568⟩,⟨Z1751,Z5962,Z1751,Z1751⟩,⟨(R u113 Z2509 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4062 u22 22),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z932,Z4997,Z932,Z932⟩,⟨Z1956,(R (R Z6330 u16 16) u80 80),Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R Z7795 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z286,(R (R Z4286 u20 20) u106 106),Z286,Z286⟩,⟨(R u29 Z1255 29),(R Z5212 u22 22),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R Z6698 u64 64),Z2209,Z2209⟩,(R u124 Z3101 124)⟩,⟨⟨Z486,Z4604,Z486,Z486⟩,⟨(R u124 Z1455 124),(R (R Z5447 u22 22) u106 106),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2338 45),(R Z7136 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3503⟩,⟨⟨Z601,(R Z4833 u8 8),Z601,Z601⟩,⟨Z1799,(R Z6026 u64 64),Z1799,Z1799⟩,⟨(R u49 Z2528 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z694 u16 16),Z4912,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1844 u40 40),Z6118,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2578 49),Z7524,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z172,(R Z4131 u22 22),Z172,Z172⟩,⟨Z986,(R Z5076 u20 20),Z986,Z986⟩,⟨(R u103 Z2010 103),Z6430,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z329,(R Z4350 u22 22),Z329,Z329⟩,⟨Z1347,(R Z5278 u106 106),Z1347,Z1347⟩,⟨Z2243,(R (R Z6787 u16 16) u80 80),Z2243,Z2243⟩,Z3324⟩,⟨⟨Z529,(R (R Z4753 u8 8) u22 22),Z529,Z529⟩,⟨(R u93 Z1531 93),(R Z5526 u23 23),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z7300 u16 16) u80 80),Z2435,Z2435⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3991 u8 8) u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z773 u80 80),(R Z4940 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1860,(R Z6202 u40 40),Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R Z7617 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z188,Z4167,Z188,Z188⟩,⟨(R Z1040 u88 88),(R Z5109 u23 23),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2060 103),Z6558,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R Z3023 u60 60)⟩,⟨⟨Z380,(R Z4404 u23 23),Z380,Z380⟩,⟨(R Z1381 u31 31),(R Z5340 u20 20),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u124 Z2285 124),Z6850,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3378⟩,⟨⟨Z555,(R Z4778 u8 8),Z555,Z555⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5620,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2484 u80 80),(R (R Z7404 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4024 u8 8) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z907 u20 20),(R (R Z4972 u23 23) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1906 109),(R Z6290 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R Z7740 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z256,Z4232,Z256,Z256⟩,⟨(R Z1145 u88 88),Z5160,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2151,(R Z6622 u40 40),Z2151,Z2151⟩,(R u124 Z3088 124)⟩,⟨⟨Z455,Z4556,Z455,Z455⟩,⟨Z1416,(R (R Z5422 u22 22) u23 23),Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩,⟨⟨Z575,(R (R Z4813 u8 8) u23 23),Z575,Z575⟩,⟨(R Z1762 u106 106),Z5978,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2513 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4070,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z5023,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1963,Z6350,Z1963,Z1963⟩,⟨(R u103 Z2829 103),(R (R Z7814 u40 40) u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z290,(R Z4295 u20 20),Z290,Z290⟩,⟨(R u93 Z1281 93),(R Z5217 u22 22),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2217,Z6750,Z2217,Z2217⟩,(R u126 Z3198 126)⟩,⟨⟨Z497,(R Z4656 u106 106),Z497,Z497⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5467 u22 22),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7188 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3519⟩,⟨⟨Z611,(R Z4843 u8 8),Z611,Z611⟩,⟨(R u103 Z1810 103),(R (R Z6042 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2532 49),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z718 u80 80),(R Z4922 u22 22),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1848,(R Z6138 u40 40),Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z7548,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,(R Z4135 u23 23),Z176,Z176⟩,⟨Z1019,(R (R Z5088 u22 22) u23 23),Z1019,Z1019⟩,⟨(R u103 Z2016 103),Z6494,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u103 Z333 103),(R Z4370 u23 23),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1353,(R (R (R Z5313 u20 20) u22 22) u23 23),Z1353,Z1353⟩,⟨Z2249,Z6796,Z2249,Z2249⟩,Z3333⟩,⟨⟨Z539,(R Z4758 u8 8),Z539,Z539⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5553 u23 23),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7354 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3995 u8 8) u23 23),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4952 u22 22) u23 23),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1864,(R Z6230 u64 64),Z1864,Z1864⟩,⟨(R (R Z2652 u20 20) u60 60),Z7690,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z192,(R Z4192 u20 20),Z192,Z192⟩,⟨(R u93 Z1070 93),Z5118,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2069,Z6574,Z2069,Z2069⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4444 u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1400,(R Z5353 u20 20),Z1400,Z1400⟩,⟨(R u45 Z2297 45),(R Z6856 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3388⟩,⟨⟨Z559,(R (R Z4786 u8 8) u20 20),Z559,Z559⟩,⟨Z1712,(R Z5673 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2494 49),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R Z4031 u8 8),Z88,Z88⟩,⟨Z922,Z4981,Z922,Z922⟩,⟨Z1931,(R (R Z6309 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u56 Z2746 56),Z7749,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z275,(R (R Z4255 u20 20) u22 22),Z275,Z275⟩,⟨Z1192,(R (R Z5194 u20 20) u23 23),Z1192,Z1192⟩,⟨Z2159,Z6646,Z2159,Z2159⟩,(R u124 Z3092 124)⟩,⟨⟨Z466,Z4571,Z466,Z466⟩,⟨Z1441,(R Z5431 u22 22),Z1441,Z1441⟩,⟨(R u109 Z2326 109),(R Z7009 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3489⟩,⟨⟨Z585,(R (R (R Z4819 u8 8) u23 23) u106 106),Z585,Z585⟩,⟨(R Z1786 u39 39),(R Z5998 u40 40),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2517 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z967,(R Z5058 u22 22),Z967,Z967⟩,⟨Z1968,Z6374,Z1968,Z1968⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7826 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z294,(R (R Z4316 u22 22) u23 23),Z294,Z294⟩,⟨(R u93 Z1293 93),(R (R Z5228 u23 23) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2224,Z6758,Z2224,Z2224⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R Z507 u106 106),(R Z4734 u8 8),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1487 93),(R (R Z5488 u22 22) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z7193 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3582⟩,⟨⟨Z615,(R Z4863 u8 8),Z615,Z615⟩,⟨Z1820,Z6062,Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3976 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z722,Z4927,Z722,Z722⟩,⟨Z1852,Z6158,Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R Z7560 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z180,Z4142,Z180,Z180⟩,⟨Z1029,(R Z5093 u22 22),Z1029,Z1029⟩,⟨(R u103 Z2024 103),Z6518,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z340,(R Z4383 u23 23),Z340,Z340⟩,⟨Z1357,(R (R (R Z5320 u20 20) u22 22) u106 106),Z1357,Z1357⟩,⟨Z2257,Z6830,Z2257,Z2257⟩,Z3351⟩,⟨⟨Z544,(R Z4763 u8 8),Z544,Z544⟩,⟨(R u93 Z1593 93),Z5588,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2467,(R (R Z7376 u40 40) u64 64),Z2467,Z2467⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4004 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4957 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1868,Z6242,Z1868,Z1868⟩,⟨(R u124 Z2669 124),(R Z7706 u40 40),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4200 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1083 93),Z5129,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2083,Z6590,Z2083,Z2083⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4480,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1406,(R (R Z5383 u20 20) u106 106),Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z6866,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3434⟩,⟨⟨Z563,(R (R (R Z4799 u8 8) u22 22) u23 23),Z563,Z563⟩,⟨Z1731,(R Z5754 u106 106),Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,Z4992,Z927,Z927⟩,⟨(R Z1947 u40 40),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u126 Z2777 126),(R Z7767 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z282,(R Z4265 u20 20),Z282,Z282⟩,⟨(R Z1197 u88 88),(R Z5203 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,Z6662,Z2197,Z2197⟩,(R u124 Z3096 124)⟩,⟨⟨Z476,Z4599,Z476,Z476⟩,⟨(R u124 Z1448 124),(R Z5437 u22 22),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2331 45),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3496⟩,⟨⟨Z594,(R Z4828 u8 8),Z594,Z594⟩,⟨(R Z1791 u39 39),Z6010,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2522,(R (R Z7454 u16 16) u80 80),Z2522,Z2522⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4096 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z971,Z5063,Z971,Z971⟩,⟨Z1973,Z6390,Z1973,Z1973⟩,(R u49 Z2895 49)⟩,⟨⟨Z298,(R Z4324 u22 22),Z298,Z298⟩,⟨Z1311,Z5238,Z1311,Z1311⟩,⟨Z2235,(R Z6778 u64 64),Z2235,Z2235⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R Z511 u106 106),(R Z4738 u8 8),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1493 93),(R Z5511 u23 23),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3596⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4884 u8 8) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1827,Z6078,Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4907 u23 23),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1838,Z6106,Z1838,Z1838⟩,⟨Z2575,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z165 u20 20),Z4123,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z983,(R (R Z5073 u20 20) u22 22),Z983,Z983⟩,⟨(R u103 Z2007 103),(R Z6418 u40 40),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R (R Z324 u8 8) u23 23) u39 39),(R (R Z4341 u22 22) u106 106),(R (R (R Z324 u8 8) u23 23) u39 39),(R (R (R Z324 u8 8) u23 23) u39 39)⟩,⟨Z1341,(R Z5251 u106 106),Z1341,Z1341⟩,⟨Z2240,(R (R Z6784 u16 16) u80 80),Z2240,Z2240⟩,Z3320⟩,⟨⟨Z522,(R Z4745 u8 8),Z522,Z522⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5522 u23 23),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7296 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z767,(R (R Z4937 u20 20) u22 22),Z767,Z767⟩,⟨Z1857,Z6182,Z1857,Z1857⟩,⟨(R u113 Z2613 113),(R (R Z7611 u40 40) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,(R Z4162 u106 106),Z185,Z185⟩,⟨(R Z1037 u88 88),(R Z5103 u23 23),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z2029 103),Z6546,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u63 Z3011 63)⟩,⟨⟨(R u103 Z345 103),(R Z4400 u23 23),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,(R (R Z5330 u20 20) u23 23),Z1369,Z1369⟩,⟨(R u124 Z2276 124),(R Z6847 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3359⟩,⟨⟨Z550,(R Z4774 u8 8),Z550,Z550⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5608,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R (R Z7400 u16 16) u80 80),Z2478,Z2478⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4015 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R Z4967 u23 23),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u45 Z1880 45),Z6270,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2687 49),(R Z7729 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4220,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),Z5152,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2138,(R Z6610 u40 40),Z2138,Z2138⟩,(R u124 Z3085 124)⟩,⟨⟨(R u65 Z441 65),Z4495,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R (R Z5418 u22 22) u23 23),Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3456⟩,⟨⟨Z569,(R (R (R Z4806 u8 8) u22 22) u106 106),Z569,Z569⟩,⟨(R Z1759 u106 106),Z5966,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2510 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4063 u22 22),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z933,(R Z5014 u106 106),Z933,Z933⟩,⟨Z1957,(R (R Z6334 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2787,(R Z7798 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z287,(R (R Z4288 u20 20) u106 106),Z287,Z287⟩,⟨(R u29 Z1260 29),(R Z5213 u22 22),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2210,(R Z6706 u64 64),Z2210,Z2210⟩,(R u124 Z3102 124)⟩,⟨⟨Z488,(R Z4651 u106 106),Z488,Z488⟩,⟨(R u124 Z1459 124),(R Z5448 u22 22),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2357 109),Z7154,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3505⟩,⟨⟨Z605,(R Z4839 u8 8),Z605,Z605⟩,⟨Z1800,Z6030,Z1800,Z1800⟩,⟨(R u49 Z2529 49),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z695 u16 16),(R Z4914 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1845,Z6126,Z1845,Z1845⟩,⟨(R u49 Z2579 49),(R Z7530 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z173,(R Z4132 u22 22),Z173,Z173⟩,⟨Z988,(R Z5079 u20 20),Z988,Z988⟩,⟨(R u103 Z2011 103),Z6434,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u103 Z330 103),(R Z4351 u22 22),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1348,Z5279,Z1348,Z1348⟩,⟨Z2244,(R (R Z6790 u16 16) u80 80),Z2244,Z2244⟩,Z3325⟩,⟨⟨Z530,(R (R Z4754 u8 8) u23 23),Z530,Z530⟩,⟨(R u93 Z1532 93),(R Z5527 u23 23),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3992 u8 8) u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z774 u80 80),(R Z4942 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1861,Z6206,Z1861,Z1861⟩,⟨(R u113 Z2617 113),(R Z7626 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,Z4168,Z189,Z189⟩,⟨(R Z1041 u88 88),(R Z5110 u23 23),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2061 103),Z6562,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u124 Z3028 124)⟩,⟨⟨Z383,Z4422,Z383,Z383⟩,⟨(R Z1383 u31 31),(R Z5342 u20 20),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u124 Z2287 124),Z6853,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3382⟩,⟨⟨Z556,(R Z4779 u8 8),Z556,Z556⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5633 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2485 u80 80),(R (R Z7409 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4027 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z908 u22 22),(R Z4973 u23 23),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),(R Z7741 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z265,Z4235,Z265,Z265⟩,⟨Z1146,(R Z5172 u106 106),Z1146,Z1146⟩,⟨Z2152,(R (R Z6626 u40 40) u64 64),Z2152,Z2152⟩,(R u124 Z3089 124)⟩,⟨⟨Z459,(R Z4563 u106 106),Z459,Z459⟩,⟨(R u32 Z1419 32),(R (R (R Z5424 u22 22) u23 23) u106 106),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u109 Z2321 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨Z579,(R (R Z4814 u8 8) u23 23),Z579,Z579⟩,⟨(R Z1763 u106 106),Z5986,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2514 113),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4073,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z5024,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1964,Z6358,Z1964,Z1964⟩,⟨(R u103 Z2832 103),(R (R Z7816 u40 40) u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z291,(R Z4296 u20 20),Z291,Z291⟩,⟨(R u93 Z1286 93),(R Z5222 u23 23),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,Z6753,Z2219,Z2219⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z499,Z4675,Z499,Z499⟩,⟨(R u93 Z1484 93),(R (R Z5474 u22 22) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3524⟩,⟨⟨(R Z612 u80 80),(R Z4844 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1811,Z6046,Z1811,Z1811⟩,⟨Z2548,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z2548,Z2548⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z719 u80 80),(R Z4923 u23 23),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1849,Z6142,Z1849,Z1849⟩,⟨(R u49 Z2589 49),Z7549,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z177,Z4138,Z177,Z177⟩,⟨Z1023,(R Z5089 u22 22),Z1023,Z1023⟩,⟨(R u103 Z2021 103),Z6498,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z334,(R Z4376 u23 23),Z334,Z334⟩,⟨Z1354,(R (R Z5314 u20 20) u22 22),Z1354,Z1354⟩,⟨Z2251,Z6797,Z2251,Z2251⟩,Z3335⟩,⟨⟨Z541,(R Z4759 u8 8),Z541,Z541⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5554 u23 23),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7361 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3996 u8 8) u23 23),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4953 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1865,(R (R Z6233 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u124 Z2662 124),(R Z7696 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z193,(R Z4194 u22 22),Z193,Z193⟩,⟨(R u93 Z1076 93),(R Z5120 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2071,Z6578,Z2071,Z2071⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z401 u80 80),Z4451,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1401,(R Z5357 u20 20),Z1401,Z1401⟩,⟨(R u45 Z2298 45),(R Z6857 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3417⟩,⟨⟨Z560,(R (R Z4789 u8 8) u20 20),Z560,Z560⟩,⟨Z1723,Z5674,Z1723,Z1723⟩,⟨(R u49 Z2496 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4032 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z923,Z4982,Z923,Z923⟩,⟨Z1943,(R (R Z6310 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u126 Z2768 126),Z7751,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z276,(R (R Z4256 u20 20) u22 22),Z276,Z276⟩,⟨Z1193,(R Z5195 u20 20),Z1193,Z1193⟩,⟨Z2160,(R Z6650 u64 64),Z2160,Z2160⟩,(R u124 Z3093 124)⟩,⟨⟨Z471,Z4572,Z471,Z471⟩,⟨Z1442,(R Z5433 u22 22),Z1442,Z1442⟩,⟨(R (R u109 Z2328 109) u125 125),Z7018,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3491⟩,⟨⟨(R Z586 u16 16),(R (R Z4820 u8 8) u23 23),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1787 u39 39),Z6001,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2518 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z968,(R Z5059 u23 23),Z968,Z968⟩,⟨Z1969,Z6378,Z1969,Z1969⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7829 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z295,(R Z4317 u22 22),Z295,Z295⟩,⟨Z1304,(R Z5230 u23 23),Z1304,Z1304⟩,⟨Z2229,Z6761,Z2229,Z2229⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z508 u106 106),(R (R Z4735 u8 8) u20 20),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1489 93),(R (R Z5489 u22 22) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3585⟩,⟨⟨(R Z616 u80 80),(R (R Z4869 u8 8) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1821,Z6066,Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3979 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z4928,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1853,(R Z6166 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z7563 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z181,Z4143,Z181,Z181⟩,⟨Z1030,(R (R Z5095 u22 22) u106 106),Z1030,Z1030⟩,⟨(R u103 Z2025 103),Z6534,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R u103 Z341 103),(R Z4384 u23 23),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1358,(R (R Z5321 u20 20) u22 22),Z1358,Z1358⟩,⟨Z2260,(R Z6831 u40 40),Z2260,Z2260⟩,Z3352⟩,⟨⟨Z545,(R (R Z4769 u8 8) u22 22),Z545,Z545⟩,⟨(R (R Z1604 u96 96) u127 127),Z5589,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2469,(R Z7382 u64 64),Z2469,Z2469⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4010 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4959 u22 22) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1869,Z6254,Z1869,Z1869⟩,⟨(R u124 Z2674 124),(R (R Z7711 u40 40) u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z207 1),Z4201,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1128,(R Z5131 u106 106),Z1128,Z1128⟩,⟨(R u45 Z2084 45),Z6594,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3081 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4487 u106 106),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1407,(R Z5384 u20 20),Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6867,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3451⟩,⟨⟨Z564,(R (R Z4800 u8 8) u22 22),Z564,Z564⟩,⟨Z1735,Z5802,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4056,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z928,Z4993,Z928,Z928⟩,⟨(R Z1948 u40 40),(R (R Z6321 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2778 126),(R Z7769 u40 40),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z283,(R Z4266 u20 20),Z283,Z283⟩,⟨(R Z1198 u88 88),(R (R Z5208 u22 22) u23 23),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,(R u124 Z3097 124)⟩,⟨⟨Z477,Z4600,Z477,Z477⟩,⟨(R u124 Z1449 124),(R Z5438 u22 22),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2333 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3498⟩,⟨⟨Z595,(R Z4829 u8 8),Z595,Z595⟩,⟨(R u103 Z1796 103),Z6014,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3767⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,⟨Z972,Z5064,Z972,Z972⟩,⟨Z1974,Z6394,Z1974,Z1974⟩,(R u113 Z2921 113)⟩,⟨⟨Z299,(R Z4330 u22 22),Z299,Z299⟩,⟨Z1321,(R Z5240 u106 106),Z1321,Z1321⟩,⟨Z2236,(R (R Z6779 u16 16) u80 80),Z2236,Z2236⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z512,(R Z4739 u8 8),Z512,Z512⟩,⟨(R u93 Z1494 93),(R Z5512 u23 23),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7198 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3613⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4889 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1828,Z6082,Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z671,Z4909,Z671,Z671⟩,⟨(R Z1839 u40 40),(R (R Z6110 u16 16) u80 80),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2576 49),Z7494,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4126 u20 20),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z984,(R (R Z5074 u20 20) u23 23),Z984,Z984⟩,⟨(R u103 Z2008 103),Z6422,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R (R Z325 u8 8) u23 23) u39 39),(R (R Z4343 u22 22) u106 106),(R (R (R Z325 u8 8) u23 23) u39 39),(R (R (R Z325 u8 8) u23 23) u39 39)⟩,⟨Z1342,Z5252,Z1342,Z1342⟩,⟨Z2241,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2241,Z2241⟩,Z3321⟩,⟨⟨Z524,(R Z4746 u8 8),Z524,Z524⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z5523 u23 23),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u109 Z2421 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3619⟩⟩,⟨⟨⟨Z35,(R (R Z3988 u8 8) u20 20),Z35,Z35⟩,⟨(R Z771 u80 80),(R (R Z4938 u20 20) u23 23),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1858,Z6194,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z7615,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,(R Z4163 u106 106),Z186,Z186⟩,⟨(R Z1038 u88 88),(R Z5106 u23 23),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2057 103),Z6550,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u63 Z3016 63)⟩,⟨⟨(R u103 Z346 103),(R Z4401 u23 23),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1370,(R (R Z5334 u20 20) u23 23),Z1370,Z1370⟩,⟨Z2277,(R Z6848 u40 40),Z2277,Z2277⟩,Z3373⟩,⟨⟨Z551,(R Z4775 u8 8),Z551,Z551⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5610 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2482,(R (R Z7402 u16 16) u80 80),Z2482,Z2482⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4022 u8 8) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R Z4969 u23 23),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R Z1894 u39 39),Z6278,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2693 49),(R Z7733 u40 40),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z244,(R Z4227 u106 106),Z244,Z244⟩,⟨(R Z1143 u88 88),(R Z5158 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2144,(R Z6614 u40 40),Z2144,Z2144⟩,(R u124 Z3086 124)⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R Z5419 u22 22) u23 23),Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3460⟩,⟨⟨Z573,(R (R Z4807 u8 8) u22 22),Z573,Z573⟩,⟨(R Z1760 u106 106),(R (R Z5970 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2511 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4065 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,Z5015,Z934,Z934⟩,⟨Z1961,(R (R Z6342 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7802 u40 40) u64 64),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z288,(R Z4292 u20 20),Z288,Z288⟩,⟨(R u29 Z1261 29),(R (R Z5215 u22 22) u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2211,(R Z6710 u64 64),Z2211,Z2211⟩,(R u124 Z3103 124)⟩,⟨⟨Z491,(R Z4652 u106 106),Z491,Z491⟩,⟨(R u29 Z1469 29),(R Z5449 u22 22),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7157 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3506⟩,⟨⟨Z606,(R Z4840 u8 8),Z606,Z606⟩,⟨(R u103 Z1808 103),Z6034,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z714,Z4915,Z714,Z714⟩,⟨Z1846,Z6130,Z1846,Z1846⟩,⟨(R u49 Z2586 49),(R Z7538 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z174,(R Z4133 u23 23),Z174,Z174⟩,⟨Z1017,(R (R Z5081 u20 20) u106 106),Z1017,Z1017⟩,⟨(R u103 Z2012 103),Z6438,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R Z2970 u60 60)⟩,⟨⟨Z331,(R Z4352 u22 22),Z331,Z331⟩,⟨Z1349,Z5280,Z1349,Z1349⟩,⟨Z2246,(R (R Z6791 u16 16) u80 80),Z2246,Z2246⟩,Z3327⟩,⟨⟨Z531,(R Z4755 u8 8),Z531,Z531⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5544 u23 23) u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3993 u8 8) u23 23),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z776,(R Z4946 u20 20),Z776,Z776⟩,⟨Z1862,Z6210,Z1862,Z1862⟩,⟨Z2626,(R Z7629 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z190,Z4171,Z190,Z190⟩,⟨Z1042,Z5115,Z1042,Z1042⟩,⟨(R u103 Z2063 103),(R Z6566 u64 64),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u124 Z3029 124)⟩,⟨⟨Z386,Z4432,Z386,Z386⟩,⟨Z1394,(R Z5343 u20 20),Z1394,Z1394⟩,⟨(R u124 Z2288 124),Z6854,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3384⟩,⟨⟨Z557,(R (R (R Z4784 u8 8) u20 20) u22 22),Z557,Z557⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4028 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,(R Z4974 u23 23),Z920,Z920⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2731 u125 125),(R Z7742 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4236,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1147 u88 88),Z5178,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,Z6630,Z2156,Z2156⟩,(R u124 Z3090 124)⟩,⟨⟨Z460,(R Z4564 u106 106),Z460,Z460⟩,⟨(R u32 Z1425 32),(R (R Z5425 u22 22) u23 23),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2322 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨Z580,(R (R Z4816 u8 8) u23 23),Z580,Z580⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4074,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z5042,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1966,Z6362,Z1966,Z1966⟩,⟨(R (R Z2835 u120 120) u127 127),Z7819,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z292,(R (R Z4314 u22 22) u23 23),Z292,Z292⟩,⟨(R u93 Z1287 93),(R Z5223 u23 23),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2220,Z6754,Z2220,Z2220⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z502,Z4676,Z502,Z502⟩,⟨(R u93 Z1485 93),(R Z5475 u22 22),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7191 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3575⟩,⟨⟨(R Z613 u80 80),(R Z4859 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1815,Z6050,Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z720 u80 80),Z4924,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1850,Z6146,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z7550,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z178,Z4139,Z178,Z178⟩,⟨Z1024,(R Z5090 u22 22),Z1024,Z1024⟩,⟨(R u103 Z2022 103),(R Z6502 u40 40),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u103 Z335 103),(R Z4381 u23 23),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1355,(R (R Z5317 u20 20) u22 22),Z1355,Z1355⟩,⟨Z2253,(R Z6805 u64 64),Z2253,Z2253⟩,Z3337⟩,⟨⟨Z542,(R (R Z4761 u8 8) u106 106),Z542,Z542⟩,⟨(R u93 Z1590 93),(R (R Z5566 u23 23) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7369 u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4954 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,(R (R Z6234 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u124 Z2663 124),(R Z7697 u40 40),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z194,(R Z4195 u22 22),Z194,Z194⟩,⟨(R u93 Z1077 93),Z5121,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2074,Z6582,Z2074,Z2074⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z402 u88 88),Z4452,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1403,(R Z5358 u20 20),Z1403,Z1403⟩,⟨(R u45 Z2299 45),(R (R Z6862 u40 40) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3422⟩,⟨⟨Z561,(R (R Z4793 u8 8) u20 20),Z561,Z561⟩,⟨Z1729,Z5675,Z1729,Z1729⟩,⟨(R u49 Z2497 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4050,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z924,(R Z4984 u106 106),Z924,Z924⟩,⟨(R Z1945 u40 40),(R (R Z6313 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2769 126),(R Z7753 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z277,(R (R Z4258 u20 20) u23 23),Z277,Z277⟩,⟨(R Z1195 u88 88),(R Z5196 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2162,Z6654,Z2162,Z2162⟩,(R u124 Z3094 124)⟩,⟨⟨Z472,(R Z4595 u106 106),Z472,Z472⟩,⟨(R u124 Z1443 124),(R Z5434 u22 22),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,(R Z7021 u64 64),Z2329,Z2329⟩,Z3493⟩,⟨⟨(R Z588 u16 16),(R (R Z4821 u8 8) u23 23),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1788 u39 39),Z6002,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2519 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4094 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,Z5060,Z969,Z969⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7831 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z296,(R Z4318 u22 22),Z296,Z296⟩,⟨Z1307,Z5235,Z1307,Z1307⟩,⟨Z2230,(R (R Z6764 u16 16) u80 80),Z2230,Z2230⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z509 u106 106),(R (R Z4736 u8 8) u22 22),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1490 93),(R Z5494 u22 22),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3589⟩,⟨⟨(R Z617 u80 80),(R Z4870 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1822,(R Z6070 u40 40),Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3980 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4930 u106 106),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1854,Z6170,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z7581,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z182,Z4152,Z182,Z182⟩,⟨Z1031,(R Z5096 u22 22),Z1031,Z1031⟩,⟨(R u103 Z2026 103),(R Z6538 u40 40),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u103 Z342 103),(R Z4386 u23 23),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,(R (R Z5322 u20 20) u22 22),Z1359,Z1359⟩,⟨(R Z2266 u60 60),(R Z6838 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3353⟩,⟨⟨Z546,(R (R Z4770 u8 8) u23 23),Z546,Z546⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z5591 u106 106),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨Z2472,(R Z7391 u64 64),Z2472,Z2472⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4011 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4960 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1870,Z6258,Z1870,Z1870⟩,⟨(R Z2677 u120 120),Z7713,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4208,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,Z5132,Z1131,Z1131⟩,⟨(R u109 Z2121 109),(R Z6598 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u1 Z408 1),(R Z4488 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,(R Z5385 u20 20),Z1408,Z1408⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6868 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3452⟩,⟨⟨Z565,(R (R Z4801 u8 8) u22 22),Z565,Z565⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4060 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z929,(R Z4995 u106 106),Z929,Z929⟩,⟨(R Z1950 u40 40),(R (R Z6322 u16 16) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2779,(R Z7770 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z284,(R Z4276 u20 20),Z284,Z284⟩,⟨(R Z1199 u88 88),(R Z5209 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2199,Z6690,Z2199,Z2199⟩,(R u124 Z3098 124)⟩,⟨⟨Z478,Z4602,Z478,Z478⟩,⟨Z1453,(R Z5444 u22 22),Z1453,Z1453⟩,⟨(R u45 Z2334 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3500⟩,⟨⟨Z599,(R (R Z4831 u8 8) u106 106),Z599,Z599⟩,⟨(R u103 Z1797 103),Z6018,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2525 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4103,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z979,(R Z5066 u106 106),Z979,Z979⟩,⟨Z1975,(R Z6398 u64 64),Z1975,Z1975⟩,(R u113 Z2927 113)⟩,⟨⟨Z300,(R Z4332 u22 22),Z300,Z300⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,⟨Z2237,(R (R Z6780 u16 16) u80 80),Z2237,Z2237⟩,Z3317⟩,⟨⟨Z513,(R Z4741 u8 8),Z513,Z513⟩,⟨(R u93 Z1496 93),(R (R Z5514 u23 23) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4904,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1832,Z6086,Z1832,Z1832⟩,⟨(R u113 Z2557 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3856⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26660 ok26660)
