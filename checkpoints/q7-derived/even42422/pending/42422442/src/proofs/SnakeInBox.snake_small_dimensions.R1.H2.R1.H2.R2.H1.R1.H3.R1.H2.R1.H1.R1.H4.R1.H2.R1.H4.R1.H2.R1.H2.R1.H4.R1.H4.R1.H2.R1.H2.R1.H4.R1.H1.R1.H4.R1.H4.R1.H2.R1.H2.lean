import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s23312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158187999299) (lf 57349) (lf 57349)) (node (lf 8707655931444491223180) (lf 131955087032396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103366625961301253300994070) (lf 8560027917512914272268) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 69826975260759)) (node (node (lf 10537246859) (lf 963869286773473308) (lf 10537246859) (lf 10537246859)) (node (lf 1007677) (lf 882790748243132424) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 8781442895090918227990) (lf 8523620447) (lf 8523620447)) (lf 141304358904033)) (node (node (lf 1237015) (lf 900825489194156062) (lf 1237015) (lf 1237015)) (node (lf 11953940559313576148996) (lf 140754334023716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 1153018272770555942) (lf 15369543845) (lf 15369543845)) (lf 3277139)) (node (node (lf 1368227) (lf 1008906383766847534) (lf 1368227) (lf 1368227)) (node (lf 1925323) (lf 1152998479547695112) (lf 1925323) (lf 1925323)) (lf 9298240007367613317292) (lf 918820090991370268))) (node (node (node (lf 7158066364012550996100) (lf 1135017065582231619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 1135017070146060360) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549291054346977352) (lf 6493929531958414721038) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 140204310323383)) (node (node (lf 1215988393071165446) (lf 131954281512988) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 2056363) (lf 1130538755527983112) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 1153056754604359702) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293443)) (node (node (lf 1543675913) (lf 9371909846634584522782) (lf 1543675913) (lf 1543675913)) (node (lf 12027736550504384708614) (lf 1130511270421233712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1153052357631524902) (lf 16040911047) (lf 16040911047)) (lf 3539297)) (node (node (lf 127005875364007) (lf 9371864819434403758126) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040681671) (lf 1153003977105915912) (lf 16040681671) (lf 16040681671)) (lf 17114718439) (lf 900827138461597726))) (node (node (node (lf 13221798021) (lf 1135030259721961539) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 1080976074177347656) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810635) (lf 7969876223440722624526) (lf 1810635) (lf 1810635)) (lf 140753864818904)) (node (node (lf 11745353871) (lf 1144046257217454108) (lf 11745353871) (lf 11745353871)) (node (lf 16980091037) (lf 1062934733606715404) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 8781442902787499622436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 1269899) (lf 105565331488812) (lf 1269899) (lf 1269899)) (node (lf 44535120453641) (lf 972885282054144068) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 1153052358302613552) (lf 15906726091) (lf 15906726091)) (lf 3178869)) (node (node (lf 401445) (lf 139650863104126) (lf 401445) (lf 401445)) (node (lf 1513262256791060552) (lf 8560081958509419560968) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1085498367919587504) (lf 1135001672419401772))) (node (node (node (lf 13356032135) (lf 7895918118056491204636) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 9372081014206750490710) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 8560172037099036901396) (lf 6510321693) (lf 6510321693)) (lf 9335178535360133824700)) (node (node (lf 3422740499) (lf 9371729702649489375262) (lf 3422740499) (lf 3422740499)) (node (lf 17248559293) (lf 140754333909014) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 1098968476817162276) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 1302685) (lf 1080987067414741036) (lf 1302685) (lf 1302685)) (node (lf 110514274869385) (lf 1130534361642156102) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 8560262136579375169606) (lf 130307900154029) (lf 130307900154029)) (lf 3539325)) (node (node (lf 1417261) (lf 139654084329598) (lf 1417261) (lf 1417261)) (node (lf 14564237461) (lf 1153040260990173192) (lf 14564237461) (lf 14564237461)) (lf 2007283) (lf 12886392899)))) (node (node (node (node (lf 1106053) (lf 16107724992) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 131955758121046) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 7305703363693911605260) (lf 135804116066455) (lf 135804116066455)) (lf 16577880279)) (node (node (lf 10537246853) (lf 1144013271868620828) (lf 10537246853) (lf 10537246853)) (node (lf 1548467) (lf 85221278613512) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 891795194960723990) (lf 8523603999) (lf 8523603999)) (lf 17249050817)) (node (node (lf 100615985488019) (lf 131954281529374) (lf 100615985488019) (lf 100615985488019)) (node (lf 15369576645) (lf 1130511269750145062) (lf 15369576645) (lf 15369576645)) (node (lf 7047274567) (lf 8560172046994641551398) (lf 7047274567) (lf 7047274567)) (lf 3211609)) (node (node (lf 10773348923200854310916) (lf 900825490267897902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162629) (lf 6493920521460625080328) (lf 59928820162629) (lf 59928820162629)) (lf 1648378493627318318) (lf 1008913529384468508))) (node (node (node (lf 1409392645) (lf 1008918473160097859) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651726) (lf 131955087114316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709622509769) (lf 7231862345302922264590) (lf 123709622509769) (lf 123709622509769)) (lf 17249001717)) (node (node (lf 10671480971) (lf 7896107269240841109532) (lf 10671480971) (lf 10671480971)) (node (lf 4094009373) (lf 738675560435449868) (lf 4094009373) (lf 4094009373)) (node (lf 15101321433) (lf 747687703466000420) (lf 15101321433) (lf 15101321433)) (lf 3416479)) (node (node (lf 5972877321) (lf 9372080983420424912926) (lf 5972877321) (lf 5972877321)) (node (lf 118210990497927) (lf 972874286937866288) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 8560172052492199690288) (lf 15503777959) (lf 15503777959)) (lf 3309923)) (node (node (lf 1035927981061849222) (lf 1144046258425413678) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845455) (lf 7969732104954111623176) (lf 16040845455) (lf 16040845455)) (lf 132507192107241) (lf 131951999082526))) (node (node (node (lf 2617368583) (lf 138554572824700) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 9298122893429356281928) (lf 1466419) (lf 1466419)) (node (lf 1827019) (lf 6493929535256949604372) (lf 1827019) (lf 1827019)) (lf 2089211)) (node (node (lf 1171593) (lf 864785697058684958) (lf 1171593) (lf 1171593)) (node (lf 8523341855) (lf 1130494775464869902) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 7969876235535350530084) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 10478164998020038606868) (lf 963875884916981804) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933703852101) (lf 1062957274601717828) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 1153030369411907652) (lf 1941613) (lf 1941613)) (lf 3309941)) (node (node (lf 860197) (lf 963882482523619404) (lf 860197) (lf 860197)) (node (lf 12470512451469747699730) (lf 7969876220142187741192) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 7986913395) (lf 918829992434565166))) (node (node (node (lf 13490004103) (lf 864785696924467228) (lf 13490004103) (lf 13490004103)) (node (lf 1098977826827436180) (lf 698134917183275016) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843421) (lf 8707836061681529323540) (lf 1843421) (lf 1843421)) (lf 9445881521099734106334)) (node (node (lf 14161207443) (lf 963869286907691038) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 1130500274499485732) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8707836070477622345764) (lf 7315693605) (lf 7315693605)) (lf 3227973)) (node (node (lf 1843359) (lf 105565197287470) (lf 1843359) (lf 1843359)) (node (lf 128107668906181) (lf 138003205521488) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091597) (lf 1071975465952673872) (lf 139104396091597) (lf 139104396091597)) (lf 3506559)) (node (node (lf 59926672416781) (lf 117660630564950) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098999269854691524) (lf 6051171644292049518604) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16443662517) (lf 117660831891542)))) (node (node (node (node (lf 1138823) (lf 139651064529022) (lf 1138823) (lf 1138823)) (node (lf 34637904994319) (lf 1135030263614505056) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076770979996205891734) (lf 8707754992490189996044) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783927)) (node (node (lf 13758603405) (lf 1008906382558887964) (lf 13758603405) (lf 13758603405)) (node (lf 1564851) (lf 1044920334828765192) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 1044917583902015510) (lf 1827031) (lf 1827031)) (lf 17248952513)) (node (node (lf 118208171532423) (lf 1080973872335487006) (lf 118208171532423) (lf 118208171532423)) (node (lf 13758931077) (lf 1044926383417786406) (lf 13758931077) (lf 13758931077)) (node (lf 7986798663) (lf 1044926379995037734) (lf 7986798663) (lf 7986798663)) (lf 3490139)) (node (node (lf 1026919682631049378) (lf 1135012670891589678) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713566560397) (lf 8559955857719852957704) (lf 112713566560397) (lf 112713566560397)) (lf 140203907735783) (lf 1135014318951071772))) (node (node (node (lf 10000343173) (lf 1144026463994478659) (lf 10000343173) (lf 10000343173)) (node (lf 3288719405) (lf 1135024766727454806) (lf 3288719405) (lf 3288719405)) (node (lf 1843417) (lf 8560027918612425900046) (lf 1843417) (lf 1843417)) (lf 17248985305)) (node (node (lf 1171591) (lf 1080976071224557596) (lf 1171591) (lf 1171591)) (node (lf 12953559213) (lf 792718755963994124) (lf 12953559213) (lf 12953559213)) (node (lf 17248821465) (lf 8781397866791225835556) (lf 17248821465) (lf 17248821465)) (lf 3244301)) (node (node (lf 729109) (lf 9297942734051098345516) (lf 729109) (lf 729109)) (node (lf 8486466154191170060422) (lf 1130533260654116912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 972874282441506864) (lf 16175145191) (lf 16175145191)) (lf 3309929)) (node (node (lf 2617548809) (lf 123157517598816) (lf 2617548809) (lf 2617548809)) (node (lf 130856783528078) (lf 7231871349203642138632) (lf 130856783528078) (lf 130856783528078)) (lf 132507192074417) (lf 1144021518340046878))) (node (node (node (lf 10134560903) (lf 1144052856904466556) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 1080981572004003916) (lf 16308936883) (lf 16308936883)) (node (lf 2056403) (lf 6493992585651732906004) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444)) (node (node (lf 11879424137) (lf 9371720695450234617886) (lf 11879424137) (lf 11879424137)) (node (lf 17114341567) (lf 1130531059349127182) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 891802891542118436) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 8117414155484147122316) (lf 1144019870012129324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166948361) (lf 140750642700356) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792429613) (lf 140750642348100) (lf 68726792429613) (lf 68726792429613)) (lf 3449251)) (node (node (lf 7046832137) (lf 1144026467618766924) (lf 7046832137) (lf 7046832137)) (node (lf 16309215443) (lf 7969885227341442498568) (lf 16309215443) (lf 16309215443)) (lf 16443662547) (lf 109964250480712))) (node (node (node (lf 9597722763) (lf 819750800162406428) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 698139315229851656) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810637) (lf 7305649325995941199894) (lf 1810637) (lf 1810637)) (lf 9408965512754617893054)) (node (node (lf 99516339626131) (lf 1144013272002838558) (lf 99516339626131) (lf 99516339626131)) (node (lf 1614019) (lf 1130512369127571492) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 9076843009546522525732) (lf 16443580645) (lf 16443580645)) (lf 3211591)) (node (node (lf 15101075613) (lf 1008905284255219758) (lf 15101075613) (lf 15101075613)) (node (lf 1044953874296258756) (lf 138004547862608) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127590573) (lf 140753326932048) (lf 139104127590573) (lf 139104127590573)) (lf 878296495806578716)) (node (node (lf 130303739125901) (lf 139650863120510) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269451923604) (lf 7969669056758351577100) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2007269) (lf 139650191573059)))) (node (node (node (node (lf 1335435) (lf 963880284506996808) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 918844288031883336) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287348809) (lf 8707836057283482812428) (lf 53332287348809) (lf 53332287348809)) (lf 140204310421719)) (node (node (lf 7527046286980775231620) (lf 900825489059938332) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466539) (lf 1071941932593037320) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 1153040261929697302) (lf 1826975) (lf 1826975)) (lf 3187075)) (node (node (lf 963857191810515078) (lf 9298077834343338311710) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12027736550504451858498) (lf 1071947981182058534) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 8560262118987189125158) (lf 16577798375) (lf 16577798375)) (lf 3408225)) (node (node (lf 1368103) (lf 1080973873409228846) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 675614716265152520) (lf 990904631520952460) (lf 990904631520952460)) (lf 140203907735727) (lf 878297595452440606))) (node (node (node (lf 11074117765) (lf 1135024762163740739) (lf 11074117765) (lf 11074117765)) (node (lf 12953460911) (lf 1144037463540351072) (lf 12953460911) (lf 12953460911)) (node (lf 761939) (lf 747675608838094862) (lf 761939) (lf 761939)) (lf 140753999134952)) (node (node (lf 10671480971) (lf 9298122869240100470812) (lf 10671480971) (lf 10671480971)) (node (lf 12685058205) (lf 85221547048972) (lf 12685058205) (lf 12685058205)) (node (lf 876647) (lf 7305703376888051138596) (lf 876647) (lf 876647)) (lf 3424537)) (node (node (lf 253979) (lf 1008905284121002028) (lf 253979) (lf 253979)) (node (lf 57729259987013) (lf 891820488761327684) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145161) (lf 140749300170800) (lf 16175145161) (lf 16175145161)) (lf 3342701)) (node (node (lf 7046832167) (lf 117660630548566) (lf 7046832167) (lf 7046832167)) (node (lf 1513262256791060552) (lf 1153012773199069192) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 141303419347121) (lf 900827139401121836))) (node (node (node (lf 11208351879) (lf 819742004069253148) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 1144046260438679628) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956932425629850) (lf 8560027921910960783380) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513900345131228)) (node (node (lf 1204243) (lf 7379481342685233922078) (lf 1204243) (lf 1204243)) (node (lf 12819226783) (lf 1062934734143586324) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1153030367264423972) (lf 1925283) (lf 1925283)) (lf 3277107)) (node (node (lf 10551960982613777399822) (lf 1080976072298299436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 972886381565771846) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873101) (lf 972886377069412422) (lf 132507057873101) (lf 132507057873101)) (lf 3391869)) (node (node (lf 11611234443) (lf 1144031965176905814) (lf 11611234443) (lf 11611234443)) (node (lf 16443400389) (lf 1044909887320621064) (lf 16443400389) (lf 16443400389)) (lf 2007157) (lf 16107602083))) (node (node (node (lf 42333143932933) (lf 1080959578549895196) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107986125593821334) (lf 747682759421771784) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832738461) (lf 6494001593950499291158) (lf 14832738461) (lf 14832738461)) (lf 141304359002305)) (node (node (lf 10537312389) (lf 1008906382693105694) (lf 10537312389) (lf 10537312389)) (node (lf 1613893) (lf 1044925281758674980) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 7231916401692590342182) (lf 15906676933) (lf 15906676933)) (lf 3342663)) (node (node (lf 319523) (lf 105565331505198) (lf 319523) (lf 319523)) (node (lf 1044953874296242312) (lf 1044953871208480856) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 9298240007368016167084) (lf 107215269888028)) (node (node (lf 130304812884133) (lf 1135017069474971720) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106488855) (lf 7231862344203410636812) (lf 48934106488855) (lf 48934106488855)) (lf 139104664461493) (lf 112163071557699))))) (node (node (node (node (node (lf 90117) (lf 123158390112352) (lf 90117) (lf 90117)) (node (lf 8707709976289488486540) (lf 1135019268498227276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 9076536751577721241612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826975162455)) (node (node (lf 11610988683) (lf 1008905283047260188) (lf 11610988683) (lf 11610988683)) (node (lf 1007679) (lf 1130511267736879112) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 7305793441184017317910) (lf 6510338079) (lf 6510338079)) (lf 141304358904001)) (node (node (lf 2080563219) (lf 918839887703670814) (lf 2080563219) (lf 2080563219)) (node (lf 11953940561512599404548) (lf 792724804284579878) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 7305793449980110340134) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408215)) (node (node (lf 1400995) (lf 131953610571822) (lf 1400995) (lf 1400995)) (node (lf 1663115) (lf 7969633025762309292040) (lf 1663115) (lf 1663115)) (lf 1957999) (lf 918841536836894748))) (node (node (node (lf 1089541) (lf 1135017070347386952) (lf 1089541) (lf 1089541)) (node (lf 7010555477762724118670) (lf 1144024269400817736) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101272279) (lf 8781325797102559870990) (lf 15101272279) (lf 15101272279)) (lf 140204310192311)) (node (node (lf 1215997189164187654) (lf 1135012669683630108) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 2056347) (lf 140747891343368) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 6494001601647080685604) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163)) (node (node (lf 188437) (lf 1080987066475216926) (lf 188437) (lf 188437)) (node (lf 14430052551) (lf 1130512369932877872) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 7305793455477668479024) (lf 16040911015) (lf 16040911015)) (lf 3162467)) (node (node (lf 819750800901554310) (lf 1080981569990737966) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13624729743) (lf 6125057697579801018376) (lf 13624729743) (lf 13624729743)) (lf 16040911023) (lf 918841536971112478))) (node (node (node (lf 1105927) (lf 1135030264486920288) (lf 1105927) (lf 1105927)) (node (lf 16174686381) (lf 9298077857433082495048) (lf 16174686381) (lf 16174686381)) (node (lf 2056413) (lf 972855590743834638) (lf 2056413) (lf 2056413)) (lf 1024123)) (node (node (lf 9597722761) (lf 6420241643651337650206) (lf 9597722761) (lf 9597722761)) (node (lf 1564735) (lf 1130537656284774412) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1153018272636338212) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 1286173) (lf 131953610555436) (lf 1286173) (lf 1286173)) (node (lf 57730333745223) (lf 1130522266879852612) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 891820483728162884) (lf 15906726059) (lf 15906726059)) (lf 3195253)) (node (node (lf 3288637449) (lf 918844287226576968) (lf 3288637449) (lf 3288637449)) (node (lf 1728595) (lf 1153018270757289992) (lf 1728595) (lf 1728595)) (lf 1153054011731837104) (lf 107214598946862))) (node (node (node (lf 1122313) (lf 1080950782456741916) (lf 1122313) (lf 1122313)) (node (lf 846776247694688404) (lf 1135039062526099552) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369933) (lf 972858889278717972) (lf 8389369933) (lf 8389369933)) (lf 14093884496544902398014)) (node (node (lf 10134659219) (lf 100067639017502) (lf 10134659219) (lf 10134659219)) (node (lf 17248559281) (lf 747687708499165220) (lf 17248559281) (lf 17248559281)) (node (lf 7047258181) (lf 1107975676206120996) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 12953313437) (lf 1135039059036438572) (lf 12953313437) (lf 12953313437)) (node (lf 128107668906183) (lf 140750777180230) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091621) (lf 1153040265150922822) (lf 139104396091621) (lf 139104396091621)) (lf 3359103)) (node (node (lf 59926403964941) (lf 1144052855897833596) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443449493) (lf 1153049057083326472) (lf 16443449493) (lf 16443449493)) (lf 16443662517) (lf 109963377180739)))) (node (node (node (node (lf 1204357) (lf 138551351017539) (lf 1204357) (lf 1204357)) (node (lf 26941189349391) (lf 1135024766056366166) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061571270) (lf 792710505600253964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577880247)) (node (node (lf 11610988677) (lf 105565331357724) (lf 11610988677) (lf 11610988677)) (node (lf 1548459) (lf 137997836746760) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 7969885235038023893014) (lf 15101321431) (lf 15101321431)) (lf 141304224686305)) (node (node (lf 118208171532435) (lf 1135012669817847838) (lf 118208171532435) (lf 118208171532435)) (node (lf 13490495621) (lf 1130512369261789222) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 891803991053746214) (lf 7047274535) (lf 7047274535)) (lf 3277145)) (node (node (lf 99517413499013) (lf 918839888777412654) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 7305577260705321746440) (lf 44535388872717) (lf 44535388872717)) (lf 140203907735787) (lf 131951864864796))) (node (node (node (lf 4630618117) (lf 131955087138892) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 1135019269169315916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101272279) (lf 7305649321597894688782) (lf 15101272279) (lf 15101272279)) (lf 17249001705)) (node (node (lf 11745222795) (lf 1080973872201269276) (lf 11745222795) (lf 11745222795)) (node (lf 8389107757) (lf 1130493675819008012) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 7969741127546529169444) (lf 17248821471) (lf 17248821471)) (lf 3449251)) (node (node (lf 729111) (lf 864786797509853228) (lf 729111) (lf 729111)) (node (lf 15503909063) (lf 1044931880975925296) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 891809488611885104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178857)) (node (node (lf 8486322024707295297670) (lf 9372080992216517935150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130856783528134) (lf 8560027915313891016712) (lf 130856783528134) (lf 130856783528134)) (lf 141303419363565) (lf 1134993975838007326))) (node (node (node (lf 4764852231) (lf 139654083887171) (lf 4764852231) (lf 4764852231)) (node (lf 1378164161560985618) (lf 1135039060915486792) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2056415) (lf 675621313334919188) (lf 2056415) (lf 2056415)) (lf 2056435)) (node (node (lf 11879440521) (lf 7379472335485979164702) (lf 11879440521) (lf 11879440521)) (node (lf 12953575607) (lf 1130500273023090702) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 8560172045895129923620) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 10478164998020038606860) (lf 1008911881190768684) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874309) (lf 1130533261996294212) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478797) (lf 972885277557784644) (lf 68726792478797) (lf 68726792478797)) (lf 3211639)) (node (node (lf 7046733833) (lf 1008918478797406284) (lf 7046733833) (lf 7046733833)) (node (lf 1761491) (lf 8560172030501967134728) (lf 1761491) (lf 1761491)) (lf 7852679251) (lf 1144021519413788718))) (node (node (node (lf 13490004101) (lf 7379472334386467536924) (lf 13490004101) (lf 13490004101)) (node (lf 9002857884217955877012) (lf 1130480481410842632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305037) (lf 6125057705276382412822) (lf 15101305037) (lf 15101305037)) (lf 9445881521099734106302)) (node (node (lf 7748434236364146507923) (lf 1008905283181477918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 882795697320525860) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 9076770951952484466724) (lf 7852564549) (lf 7852564549)) (lf 3260741)) (node (node (lf 15101075615) (lf 900818893198131246) (lf 15101075615) (lf 15101075615)) (node (lf 119310502109321) (lf 127553751547984) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 140751984590928) (lf 139104396091565) (lf 139104396091565)) (lf 109964249595939)) (node (node (lf 59926403915789) (lf 123158188703840) (lf 59926403915789) (lf 59926403915789)) (node (lf 990910679371776148) (lf 7969633027961332547596) (lf 990910679371776148) (lf 990910679371776148)) (lf 16980549861) (lf 123157516910659)))) (node (node (node (node (lf 1204359) (lf 918844288233209928) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 1144037462869262432) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061472918) (lf 972854491232206860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 13758734477) (lf 131953610424348) (lf 13758734477) (lf 13758734477)) (node (lf 1564843) (lf 1130531058946473992) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 140747555340310) (lf 17114587351) (lf 17114587351)) (lf 17248821441)) (node (node (lf 118209782210711) (lf 9298059819944828796958) (lf 118209782210711) (lf 118209782210711)) (node (lf 15369543813) (lf 1130531060959739942) (lf 15369543813) (lf 15369543813)) (node (lf 7986798631) (lf 1062940778772955174) (lf 7986798631) (lf 7986798631)) (lf 3539291)) (node (node (lf 1026915284114751620) (lf 1144019870146347054) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 6493929528659879837704) (lf 121509793800333) (lf 121509793800333)) (lf 16175194343) (lf 1144000075715338268))) (node (node (node (lf 11074084997) (lf 1144026468625399884) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783085) (lf 1144031965982212182) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777865) (lf 9002749776382260445198) (lf 1777865) (lf 1777865)) (lf 16443580633)) (node (node (lf 11745353871) (lf 9298077833243826683932) (lf 11745353871) (lf 11745353871)) (node (lf 12953559197) (lf 1130500272888872972) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 9002758795676143108132) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162383)) (node (node (lf 729097) (lf 9371729710346070769708) (lf 729097) (lf 729097)) (node (lf 1646665) (lf 1130534360165761072) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1044931877553176624) (lf 132506789404873) (lf 132506789404873)) (lf 3195245)) (node (node (lf 7046750245) (lf 139650192015486) (lf 7046750245) (lf 7046750245)) (node (lf 130856783495310) (lf 747672310303211528) (lf 130856783495310) (lf 130856783495310)) (lf 141303419363505) (lf 783720904101576748))) (node (node (node (lf 11208302727) (lf 6346391615862070296604) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 9371909871923351961676) (lf 12282388627) (lf 12282388627)) (node (lf 1728667) (lf 7305649324896429572116) (lf 1728667) (lf 1728667)) (lf 14020088513050138345532)) (node (node (lf 1450125) (lf 810743601041883166) (lf 1450125) (lf 1450125)) (node (lf 12819292335) (lf 1062934733740933134) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 7969885242734605287460) (lf 1892515) (lf 1892515)) (lf 3227943)) (node (node (lf 1302559) (lf 7527172396562072010796) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 140754334285892) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 8560262135479863541828) (lf 68726792233005) (lf 68726792233005)) (lf 3187075)) (node (node (lf 860169) (lf 1008923976355545174) (lf 860169) (lf 860169)) (node (lf 14430134419) (lf 8560181037701221892104) (lf 14430134419) (lf 14430134419)) (lf 16577880275) (lf 112162266251331))) (node (node (node (lf 7453250302387237781643) (lf 864786796436111388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855784546461073558) (lf 698140414741495816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2072797) (lf 738672807629848598) (lf 2072797) (lf 2072797)) (lf 17249067261)) (node (node (lf 10537312403) (lf 105565331374110) (lf 10537312403) (lf 10537312403)) (node (lf 1630403) (lf 1130522264732368932) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1153049058962374692) (lf 15638241477) (lf 15638241477)) (lf 3227975)) (node (node (lf 1843393) (lf 131953476354094) (lf 1843393) (lf 1843393)) (node (lf 972888033719779464) (lf 138004682096720) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307497500845) (lf 140753461166160) (lf 130307497500845) (lf 130307497500845)) (lf 783715955829489692)) (node (node (lf 103915728511141) (lf 963880283634581576) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269854576788) (lf 1153003977374351372) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 16443547829) (lf 109964048269379)))) (node (node (node (node (lf 1597579) (lf 1008916280780783688) (lf 1597579) (lf 1597579)) (node (lf 131403519221927) (lf 963880284305670216) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510288983) (lf 6051198666989325418510) (lf 6510288983) (lf 6510288983)) (lf 140204310421687)) (node (node (lf 1171471) (lf 918839887569453084) (lf 1171471) (lf 1171471)) (node (lf 1466523) (lf 1130534357481406472) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 1153049058022850582) (lf 17114587295) (lf 17114587295)) (lf 3195139)) (node (node (lf 963870386419851410) (lf 9371864810638310735902) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12027664485213765386246) (lf 1130534359494672422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257863) (lf 8781623047872106397734) (lf 15638257863) (lf 15638257863)) (lf 3440993)) (node (node (lf 6912532487) (lf 9298059828740921819182) (lf 6912532487) (lf 6912532487)) (node (lf 1062970472097464460) (lf 7969669054559328321544) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175194287) (lf 105563720015902))) (node (node (node (lf 13221601413) (lf 1144031961552699459) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607919) (lf 138554572800124) (lf 132504104607919) (lf 132504104607919)) (node (lf 104576584825608356753915930) (lf 1153012773601722382) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140753999134936)) (node (node (lf 11745222795) (lf 9371909845535072895004) (lf 11745222795) (lf 11745222795)) (node (lf 16980091061) (lf 137998105182220) (lf 16980091061) (lf 16980091061)) (node (lf 843811) (lf 792723699739787300) (lf 843811) (lf 843811)) (lf 3375389)) (node (node (lf 1286299) (lf 131953476337708) (lf 1286299) (lf 1286299)) (node (lf 40136939708425) (lf 1130512371275055172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 8560262124484747264048) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162479)) (node (node (lf 319497) (lf 123158188687456) (lf 319497) (lf 319497)) (node (lf 1513262256791060552) (lf 7231916385199915925512) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 141303419314353) (lf 918828892922937388))) (node (node (node (lf 13355835527) (lf 864778000342958108) (lf 13355835527) (lf 13355835527)) (node (lf 99517816152213) (lf 9372081008709192351820) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 1153011674492731412) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196)) (node (node (lf 1543675923) (lf 7895990176750040891422) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 792718756635082774) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 972867685371740196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 10671546511) (lf 1080981569856520236) (lf 10671546511) (lf 10671546511)) (node (lf 57730333745161) (lf 1130522267014070342) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873069) (lf 1044943972181082182) (lf 132507057873069) (lf 132507057873069)) (lf 3416479)) (node (node (lf 15772000427) (lf 131956429193312) (lf 15772000427) (lf 15772000427)) (node (lf 14161584277) (lf 140746615816200) (lf 14161584277) (lf 14161584277)) (lf 1675407238955417700) (lf 138550545711171))) (node (node (node (lf 42334217674757) (lf 9297942725255005323292) (lf 42334217674757) (lf 42334217674757)) (node (lf 1107989974220062870) (lf 1130494775062216712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353181) (lf 8781397859094644441110) (lf 16980353181) (lf 16980353181)) (lf 17249067249)) (node (node (lf 12147990677) (lf 131953610440734) (lf 12147990677) (lf 12147990677)) (node (lf 11953940561512800755778) (lf 1130531060825522212) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 792724799251415078) (lf 15906676901) (lf 15906676901)) (lf 3178833)) (node (node (lf 352291) (lf 900819992709759022) (lf 352291) (lf 352291)) (node (lf 1679563) (lf 1071975468972752984) (lf 1679563) (lf 1679563)) (lf 8855504637150434525356) (lf 900805692213190684)) (node (node (lf 130303739076749) (lf 1144024268729729096) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254295) (lf 7305649320498383061004) (lf 65426915254295) (lf 65426915254295)) (lf 16980549813) (lf 112163273834572))))) (node (node (node (node (node (lf 90119) (lf 16107700387) (lf 90119) (lf 90119)) (node (lf 8707709974640019669132) (lf 1144026467752984652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441649815) (lf 1153011673955860492) (lf 119311441649815) (lf 119311441649815)) (lf 1684411689229664342)) (node (node (lf 13758472331) (lf 131953476206620) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558540946620442) (lf 891797947497889800) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 882787995705966614) (lf 8523604055) (lf 8523604055)) (lf 17249050865)) (node (node (lf 2080563207) (lf 963875883977457694) (lf 2080563207) (lf 2080563207)) (node (lf 13758963909) (lf 1130500274633703462) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 882796791798988838) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 1466531) (lf 1135007173333450798) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 1152999579059339272) (lf 1679437) (lf 1679437)) (lf 69826438324271) (lf 963856087936163868))) (node (node (node (lf 1409359877) (lf 1144024269602144328) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651750) (lf 963882483328925772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384969) (lf 6125057700878335901710) (lf 14564384969) (lf 14564384969)) (lf 135805189939383)) (node (node (lf 1215997190170861578) (lf 1144019868938387484) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 9224227824150015983770) (lf 140754333794312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457315920) (lf 7231871364596804927524) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326211)) (node (node (lf 5972877333) (lf 1135039058096914462) (lf 5972877333) (lf 5972877333)) (node (lf 15503794375) (lf 96767425773616) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 882802289357127728) (lf 16577781959) (lf 16577781959)) (lf 3195235)) (node (node (lf 1035927981531652258) (lf 9298122879135705120814) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14966907023) (lf 6493992579054663139336) (lf 14966907023) (lf 14966907023)) (lf 17114718383) (lf 963857187447791646))) (node (node (node (lf 4764803079) (lf 1144037459110920259) (lf 4764803079) (lf 4764803079)) (node (lf 16174817457) (lf 9371864833728054919240) (lf 16174817457) (lf 16174817457)) (node (lf 1810587) (lf 1071934784022380558) (lf 1810587) (lf 1810587)) (lf 1040507)) (node (node (lf 1171597) (lf 810742501530239006) (lf 1171597) (lf 1171597)) (node (lf 4228243487) (lf 738675560569667598) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 7305793448880598712356) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 33537050976269) (lf 900825490133680172) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964745) (lf 1044942876092203076) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 7969885260326791331908) (lf 16040943819) (lf 16040943819)) (lf 3228021)) (node (node (lf 7046832165) (lf 963880283500363848) (lf 7046832165) (lf 7046832165)) (node (lf 7718232147) (lf 7305793433487435923464) (lf 7718232147) (lf 7718232147)) (lf 1153054011731804336) (lf 105564793757742))) (node (node (node (lf 73735) (lf 9297870667660967264284) (lf 73735) (lf 73735)) (node (lf 1098981675319574692) (lf 1144046261780856928) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241755165) (lf 1044916484390387732) (lf 6241755165) (lf 6241755165)) (lf 14093884496544365527102)) (node (node (lf 14161191059) (lf 105565197156382) (lf 14161191059) (lf 14161191059)) (node (lf 1153027620231151792) (lf 1130494776941264932) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852630117) (lf 140748494864420) (lf 7852630117) (lf 7852630117)) (lf 3178821)) (node (node (lf 15100797085) (lf 1144046258291195948) (lf 15100797085) (lf 15100797085)) (node (lf 119310502125705) (lf 140754334302278) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057823949) (lf 1044953867785797712) (lf 132507057823949) (lf 132507057823949)) (lf 3383707)) (node (node (lf 26941055082509) (lf 109964049170504) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832672917) (lf 1153051256106614792) (lf 14832672917) (lf 14832672917)) (lf 16980549875) (lf 109964250497096)))) (node (node (node (node (lf 1335429) (lf 138551552901244) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 1144031965311123542) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191327264458147414166) (lf 7969786150348663422988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783975)) (node (node (lf 13758472325) (lf 900819991501799452) (lf 13758472325) (lf 13758472325)) (node (lf 1548443) (lf 972862740790706184) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1153030366324899862) (lf 1843423) (lf 1843423)) (lf 141304224686273)) (node (node (lf 118209782145171) (lf 1144019869072605214) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907571875973) (lf 91269867634726) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986864231) (lf 7969885243834116915238) (lf 7986864231) (lf 7986864231)) (lf 3359067)) (node (node (lf 125906229502117) (lf 963875885051199534) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162573) (lf 666607517010395144) (lf 59928820162573) (lf 59928820162573)) (lf 16175194347) (lf 131954482839580))) (node (node (node (lf 4630814725) (lf 1135019264605519939) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 1144026468424073292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384969) (lf 738668409583337486) (lf 14564384969) (lf 14564384969)) (lf 16577798361)) (node (node (lf 1171595) (lf 9298059818845317169180) (lf 1171595) (lf 1171595)) (node (lf 8389107741) (lf 747682759690207244) (lf 8389107741) (lf 8389107741)) (node (lf 15101305049) (lf 8560036937906308562980) (lf 15101305049) (lf 15101305049)) (lf 3514795)) (node (node (lf 172041) (lf 7527055302971760164908) (lf 172041) (lf 172041)) (node (lf 14430036103) (lf 1130531061630828592) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 7969885249331675054128) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 3288653861) (lf 12886393012) (lf 3288653861) (lf 3288653861)) (node (lf 122059348295822) (lf 1153011673687425032) (lf 122059348295822) (lf 122059348295822)) (lf 132507192107185) (lf 1135014319085289502))) (node (node (node (lf 4765048839) (lf 139654084452478) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 1144046260170244168) (lf 12282405043) (lf 12282405043)) (node (lf 1826971) (lf 7969669061156398088212) (lf 1826971) (lf 1826971)) (lf 2056427)) (node (node (lf 1450127) (lf 7895981169550786134046) (lf 1450127) (lf 1450127)) (node (lf 12953575599) (lf 882790748645785614) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 9076680879959936892964) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 10537312397) (lf 131954281644076) (lf 10537312397) (lf 10537312397)) (node (lf 44535120437257) (lf 1071964473856475204) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 1044942872669454404) (lf 68726792478765) (lf 68726792478765)) (lf 3252619)) (node (node (lf 401417) (lf 131955087016012) (lf 401417) (lf 401417)) (node (lf 1990867) (lf 1153029265873731592) (lf 1990867) (lf 1990867)) (lf 7986896947) (lf 12215287971))) (node (node (node (lf 109960357789828) (lf 8264916049926136627228) (lf 109960357789828) (lf 109960357789828)) (node (lf 1098981675319459988) (lf 698136016694919176) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980386013) (lf 6493992586751244533782) (lf 16980386013) (lf 16980386013)) (lf 9445881521099733975230)) (node (node (lf 1220629) (lf 131953476223006) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 1130511269615927332) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 8707908128071660404772) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 1581213) (lf 918833291707645998) (lf 1581213) (lf 1581213)) (node (lf 128106595131529) (lf 138004279394384) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 1062977062656868432) (lf 132507057627309) (lf 132507057627309)) (lf 711654507528044572)) (node (node (lf 90673421238059478307651596) (lf 16107700406) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1098999269854691476) (lf 6051198665889813790732) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2072821) (lf 16107724982)))) (node (node (node (node (lf 1335431) (lf 963880277192015907) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 138554572718204) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798001593970114710) (lf 1062926485121794060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 95118293049477) (lf 1135007172125491228) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564827) (lf 1062934733338279944) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 8560262110191096102934) (lf 14967038111) (lf 14967038111)) (lf 9482770506746634698944)) (node (node (lf 118209782145159) (lf 9371846796239801221150) (lf 118209782145159) (lf 118209782145159)) (node (lf 8412634141899923931268) (lf 1062940781927301158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1071947978161913894) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 1026919682161262724) (lf 7527172397661583638574) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 7231799291609604079624) (lf 130305886822541) (lf 130305886822541)) (lf 132507192058031) (lf 1144021518205829148))) (node (node (node (lf 13221568645) (lf 1008923970718318659) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 131956429291616) (lf 11879702701) (lf 11879702701)) (node (lf 15101272265) (lf 9076536752677232869390) (lf 15101272265) (lf 15101272265)) (lf 17248887001)) (node (node (lf 1302671) (lf 9371864809538799108124) (lf 1302671) (lf 1302671)) (node (lf 16980123837) (lf 882790748511567884) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1153012775078117412) (lf 843877) (lf 843877)) (lf 3211535)) (node (node (lf 1261056275651919880) (lf 105565197271084) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 44535120453701) (lf 140749300785200) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 1062946276331094064) (lf 15638257865) (lf 15638257865)) (lf 3244397)) (node (node (lf 401447) (lf 109964049154120) (lf 401447) (lf 401447)) (node (lf 1071978770662473870) (lf 7969741112153366380552) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 141303419347177) (lf 105564659351587))) (node (node (node (lf 13355786375) (lf 6420178592157042720796) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 1080987069562224716) (lf 16308953267) (lf 16308953267)) (node (lf 2056395) (lf 738671708118220820) (lf 2056395) (lf 2056395)) (lf 141304224719085)) (node (node (lf 1450121) (lf 819750800296624158) (lf 1450121) (lf 1450121)) (node (lf 12819292319) (lf 140754333843470) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 8560181053094384680996) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 10551960965571011592206) (lf 9298059827641410191404) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333810761) (lf 108862053679174) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429720636300764741676) (lf 8707836088069808390212) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3219847)) (node (node (lf 3154485291) (lf 131955758104662) (lf 3154485291) (lf 3154485291)) (node (lf 16309182611) (lf 1153030365385375752) (lf 16309182611) (lf 16309182611)) (lf 16309182643) (lf 117659824472131))) (node (node (node (lf 1155085) (lf 7379481341585722294300) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 738675560167014408) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810589) (lf 8560027923010472411158) (lf 1810589) (lf 1810589)) (lf 141304359002353)) (node (node (lf 12147925139) (lf 918834390145531934) (lf 12147925139) (lf 12147925139)) (node (lf 1663171) (lf 1044925280483049499) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1153051257985663012) (lf 15638241445) (lf 15638241445)) (lf 3260743)) (node (node (lf 123158188507292) (lf 1135006073821823022) (lf 123158188507292) (lf 123158188507292)) (node (lf 1044945627757707400) (lf 17181139024) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 1153049062452035672) (lf 139104127393965) (lf 139104127393965)) (lf 100066027659292)) (node (node (lf 97318390243469) (lf 1008916279908368456) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 6125057699778824273932) (lf 1761367) (lf 1761367)) (lf 2007221) (lf 109964250579016)))) (node (node (node (node (lf 1335443) (lf 131954817695811) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 1008916280579457096) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973401673) (lf 6051207674188580175886) (lf 5973401673) (lf 5973401673)) (lf 135805995245751)) (node (node (lf 25840603750411) (lf 963875883843239964) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056371) (lf 1098963530357309448) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1153052356557783062) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 963870385950048390) (lf 1080981568916996126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027736542807803314182) (lf 140754334040102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 1153049059096592422) (lf 15638257831) (lf 15638257831)) (lf 3490145)) (node (node (lf 10847144907794593103878) (lf 9371846805035894243374) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854107422429315212) (lf 8559964864919107715080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718443) (lf 107215269904414))) (node (node (node (lf 11074183301) (lf 1144031966183538774) (lf 11074183301) (lf 11074183301)) (node (lf 16174686383) (lf 139654084427902) (lf 16174686383) (lf 16174686383)) (node (lf 1827037) (lf 792711605111881742) (lf 1827037) (lf 1827037)) (lf 135256306680024)) (node (node (lf 10671480967) (lf 1080987066340999196) (lf 10671480967) (lf 10671480967)) (node (lf 12684992669) (lf 1044920335097200652) (lf 12684992669) (lf 12684992669)) (node (lf 876611) (lf 7969786163542802956324) (lf 876611) (lf 876611)) (lf 3391773)) (node (node (lf 1302683) (lf 1135006073687605292) (lf 1302683) (lf 1302683)) (node (lf 48933703852103) (lf 107762542051396) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 8707836077074692112432) (lf 7449976939) (lf 7449976939)) (lf 3285391)) (node (node (lf 860199) (lf 16107700404) (lf 860199) (lf 860199)) (node (lf 184723389907016) (lf 792708306576998408) (lf 184723389907016) (lf 184723389907016)) (lf 1153054011731837160) (lf 918841537910636588))) (node (node (node (lf 11208417415) (lf 7379409283991684235292) (lf 11208417415) (lf 11208417415)) (node (lf 103915996881045) (lf 1135039061855010902) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321741) (lf 7969786154746709934100) (lf 6510321741) (lf 6510321741)) (lf 9445872513900345000124)) (node (node (lf 3422724115) (lf 1080959578684112926) (lf 3422724115) (lf 3422724115)) (node (lf 17114325151) (lf 1062934734277804054) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1044925280483409956) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 14966579351) (lf 9298122878036193493036) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 1130531063107223622) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127639757) (lf 1062958370958999622) (lf 139104127639757) (lf 139104127639757)) (lf 3473789)) (node (node (lf 11745452171) (lf 1144037462735044704) (lf 11745452171) (lf 11745452171)) (node (lf 16443400341) (lf 8560262102494514708488) (lf 16443400341) (lf 16443400341)) (lf 204517015437412) (lf 139650057355331))) (node (node (node (lf 42334217805837) (lf 9371729701549977747484) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 792718755695558664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1153012774138593302) (lf 1826911) (lf 1826911)) (lf 17249067233)) (node (node (lf 12147925125) (lf 1135007172259708958) (lf 12147925125) (lf 12147925125)) (node (lf 11953832472922519257092) (lf 1062939682415673380) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547845) (lf 7969786164642314584102) (lf 16443547845) (lf 16443547845)) (lf 3211601)) (node (node (lf 417827) (lf 918834391219273774) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 1130533264412213352) (lf 15772262603) (lf 15772262603)) (lf 9298240007368015970476) (lf 900805692213452828)) (node (node (lf 6936768500368374268044) (lf 963882482657837132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65427317907527) (lf 738667310071709708) (lf 65427317907527) (lf 65427317907527)) (lf 16443547829) (lf 117660629778467))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16107700291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 1008923976489762902) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118211661586583) (lf 1153012773467504652) (lf 118211661586583) (lf 118211661586583)) (lf 17114783987)) (node (node (lf 112710479093899) (lf 1135006072613863452) (lf 112710479093899) (lf 112710479093899)) (node (lf 1564861) (lf 1130512367248523272) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1153029266813255702) (lf 6376054815) (lf 6376054815)) (lf 17249050849)) (node (node (lf 5838725143) (lf 1008911880251244574) (lf 5838725143) (lf 5838725143)) (node (lf 112713432342661) (lf 882796796832153638) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 7969876236634862157862) (lf 7449944167) (lf 7449944167)) (lf 3539287)) (node (node (lf 1351717) (lf 1144014372588208174) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 5534689829625983565832) (lf 59928551710733) (lf 59928551710733)) (lf 69826438291503) (lf 1008892084880957468))) (node (node (node (lf 4630585349) (lf 963882483530252364) (lf 4630585349) (lf 4630585349)) (node (lf 8781442908838841073806) (lf 1008918479602712652) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777879) (lf 6493992582353198022670) (lf 1777879) (lf 1777879)) (lf 9372058511608756486326)) (node (node (lf 1215997190170861574) (lf 7527172387765978988572) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1548349) (lf 1130481581190922252) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 7305658340891777351716) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 188425) (lf 1144046257351671838) (lf 188425) (lf 188425)) (node (lf 127008023060679) (lf 138000521101360) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 7969876242132420296752) (lf 16577781927) (lf 16577781927)) (lf 3260771)) (node (node (lf 1035923583015338118) (lf 1135039059170656302) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040648847) (lf 738665111048454152) (lf 16040648847) (lf 16040648847)) (lf 9372026984762366017710) (lf 1008893184392585246))) (node (node (node (lf 1543626759) (lf 138554572243011) (lf 1543626759) (lf 1543626759)) (node (lf 1080969475564880044) (lf 1080981571735568456) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1827027) (lf 140747018469390) (lf 1827027) (lf 1827027)) (lf 2072827)) (node (node (lf 11879440525) (lf 819749700784979998) (lf 11879440525) (lf 11879440525)) (node (lf 8523341871) (lf 1130493675953225742) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 882795692287361060) (lf 1990885) (lf 1990885)) (lf 3408159)) (node (node (lf 10478020865789331144716) (lf 918839888643194924) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259986953) (lf 1130531062973005892) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 8560181070686570725444) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277173)) (node (node (lf 303113) (lf 1008916279774150728) (lf 303113) (lf 303113)) (node (lf 5839151123) (lf 882780299124572168) (lf 5839151123) (lf 5839151123)) (lf 1153054011597586608) (lf 107215270035502))) (node (node (node (lf 598025) (lf 9371657643955939688476) (lf 598025) (lf 598025)) (node (lf 1098981675319574676) (lf 1144052859924365436) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389369885) (lf 8560262109091584475156) (lf 8389369885) (lf 8389369885)) (lf 141304358953199)) (node (node (lf 12013723795) (lf 918833290633904158) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 792723704772952100) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 8560262117887677497380) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 1581215) (lf 100067639148590) (lf 1581215) (lf 1581215)) (node (lf 128106595147913) (lf 118757658394704) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 1062968266563715152) (lf 132507057823917) (lf 132507057823917)) (lf 3408255)) (node (node (lf 59926672416805) (lf 112163072426060) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482261) (lf 1153052355618258952) (lf 16443482261) (lf 16443482261)) (lf 139104664576181) (lf 112162400469059)))) (node (node (node (node (lf 1597573) (lf 139650862661699) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 131956429209696) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798002144061571222) (lf 7969876222341210996748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783959)) (node (node (lf 11611119757) (lf 963870386285101084) (lf 11611119757) (lf 11611119757)) (node (lf 2056381) (lf 1130522262853320712) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 972859988790345750) (lf 17114603743) (lf 17114603743)) (lf 17248952545)) (node (node (lf 100615985488007) (lf 7527172388865490616350) (lf 100615985488007) (lf 100615985488007)) (node (lf 15369609413) (lf 137999850012710) (lf 15369609413) (lf 15369609413)) (node (lf 7449927751) (lf 972868784883367974) (lf 7449927751) (lf 7449927751)) (lf 3391835)) (node (node (lf 810742502000967812) (lf 131954281660462) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928551661581) (lf 7969660047360073564168) (lf 59928551661581) (lf 59928551661581)) (lf 132507192090799) (lf 1134992876326379548))) (node (node (node (lf 9463472261) (lf 1135019269370642508) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 131955758202966) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 7969732108252646506510) (lf 15101272265) (lf 15101272265)) (lf 17248985321)) (node (node (lf 11745222791) (lf 9371846795140289593372) (lf 11745222791) (lf 11745222791)) (node (lf 12953559221) (lf 1130494775330652172) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 8707610890496253411364) (lf 17248821469) (lf 17248821469)) (lf 3383707)) (node (node (lf 5972860937) (lf 1080959579623637036) (lf 5972860937) (lf 5972860937)) (node (lf 15503777927) (lf 1062946279485440048) (lf 15503777927) (lf 15503777927)) (node (lf 1621353597059760200) (lf 8707755012281399296048) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228009)) (node (node (lf 319525) (lf 112162401321036) (lf 319525) (lf 319525)) (node (lf 130855441318030) (lf 6494001586253917896712) (lf 130855441318030) (lf 130855441318030)) (lf 141303419363561) (lf 1144001175226966046))) (node (node (node (lf 9597689991) (lf 1144052852273938499) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 9372081006510169096264) (lf 12148170899) (lf 12148170899)) (node (lf 1728715) (lf 6125057704176870785044) (lf 1728715) (lf 1728715)) (lf 2072701)) (node (node (lf 1155209) (lf 1080958479172468766) (lf 1155209) (lf 1155209)) (node (lf 12953575583) (lf 1130511268139532302) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1153029267752779812) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 12684861589) (lf 1135012670757371948) (lf 12684861589) (lf 12684861589)) (node (lf 57730333745221) (lf 140750642962500) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792429645) (lf 1062957271447371844) (lf 68726792429645) (lf 68726792429645)) (lf 3277175)) (node (node (lf 860209) (lf 1135019268364009548) (lf 860209) (lf 860209)) (node (lf 1728659) (lf 891787498379329544) (lf 1728659) (lf 1728659)) (lf 16577896691) (lf 12886376611))) (node (node (node (lf 1006739467) (lf 1080958479038251036) (lf 1006739467) (lf 1006739467)) (node (lf 100617327796375) (lf 1130481580922486792) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 7231862349700968775702) (lf 15101304989) (lf 15101304989)) (lf 9445881521099197104318)) (node (node (lf 1946329107) (lf 1135006072748081182) (lf 1946329107) (lf 1946329107)) (node (lf 680003) (lf 891802896575283236) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 8781695104366632828964) (lf 15906709733) (lf 15906709733)) (lf 3162439)) (node (node (lf 1843357) (lf 963869287981432878) (lf 1843357) (lf 1843357)) (node (lf 128107668906121) (lf 129752774836304) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590605) (lf 140753058463824) (lf 139104127590605) (lf 139104127590605)) (lf 878288799225069596)) (node (node (lf 130303739125925) (lf 138551351492732) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098997070428668052) (lf 6051207673089068548108) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16980549813) (lf 138550679928899)))) (node (node (node (node (lf 1597575) (lf 963880277192015939) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 139654084345982) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777753) (lf 140746884251660) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 112710479093893) (lf 1144014371380248604) (lf 112710479093893) (lf 112710479093893)) (node (lf 2056383) (lf 1130533257969762312) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 8707836062781040951318) (lf 2089183) (lf 2089183)) (lf 3162371)) (node (node (lf 819742003734659206) (lf 1080976071358775326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1630279) (lf 1130533259983028262) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 140748629082150) (lf 16040927463) (lf 16040927463)) (lf 3375457)) (node (node (lf 8412526040113556504708) (lf 7896107279136445759534) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062970472097464516) (lf 7305586267904576503816) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17114734831) (lf 878296495940796446))) (node (node (node (lf 10000375941) (lf 131955757334595) (lf 10000375941) (lf 10000375941)) (node (lf 132503030849709) (lf 1135030264285593696) (lf 132503030849709) (lf 132503030849709)) (node (lf 778333) (lf 1153011674090078222) (lf 778333) (lf 778333)) (lf 1153056760913527000)) (node (node (lf 1433743) (lf 1080981568782778396) (lf 1433743) (lf 1433743)) (node (lf 12685058221) (lf 1130511268005314572) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 7231916400593078714404) (lf 876645) (lf 876645)) (lf 3244303)) (node (node (lf 237595) (lf 918833291573428268) (lf 237595) (lf 237595)) (node (lf 48933166964805) (lf 140754334122032) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145189) (lf 1071953475720052784) (lf 16175145189) (lf 16175145189)) (lf 3309933)) (node (node (lf 3288653833) (lf 112163072409676) (lf 3288653833) (lf 3288653833)) (node (lf 53331750395977) (lf 8560036922513145774088) (lf 53331750395977) (lf 53331750395977)) (lf 132507057856689) (lf 107215270019116))) (node (node (node (lf 10134610055) (lf 810734804814512156) (lf 10134610055) (lf 10134610055)) (node (lf 16308920467) (lf 1135039061183922252) (lf 16308920467) (lf 16308920467)) (node (lf 1663131) (lf 7969732111551181389844) (lf 1663131) (lf 1663131)) (lf 141304224653501)) (node (node (lf 96766553849992) (lf 864786796570329118) (lf 96766553849992) (lf 96766553849992)) (node (lf 17114325175) (lf 792718756500865044) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 8707755005684329529380) (lf 1925315) (lf 1925315)) (lf 3457325)) (node (node (lf 10551960982613777399830) (lf 9371846803936382615596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933703852041) (lf 138001997496390) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091627) (lf 1153040265016705092) (lf 139104396091627) (lf 139104396091627)) (lf 3375485)) (node (node (lf 11745468587) (lf 1135024765922148438) (lf 11745468587) (lf 11745468587)) (node (lf 14564352197) (lf 972852292208951304) (lf 14564352197) (lf 14564352197)) (lf 9224480056519836713138) (lf 123157382692931))) (node (node (node (lf 42333143932939) (lf 7895990175650529263644) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107989974220161174) (lf 1130493675550572552) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353229) (lf 1153011674626949142) (lf 16980353229) (lf 16980353229)) (lf 141304359002337)) (node (node (lf 99516339626117) (lf 963870386419318814) (lf 99516339626117) (lf 99516339626117)) (node (lf 1728707) (lf 1044925283906158628) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1153052357497307172) (lf 16443613413) (lf 16443613413)) (lf 3293511)) (node (node (lf 303139) (lf 1144013273076580398) (lf 303139) (lf 303139)) (node (lf 1044953874296258696) (lf 17181925456) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007368016167116) (lf 1153051261475323992) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 105563585798172)) (node (node (lf 130304007577765) (lf 131954818596936) (lf 130304007577765) (lf 130304007577765)) (node (lf 65426915254343) (lf 6493992581253686394892) (lf 65426915254343) (lf 65426915254343)) (lf 16980549861) (lf 112163071557667)))) (node (node (node (node (lf 1597587) (lf 131954818703432) (lf 1597587) (lf 1597587)) (node (lf 131404458746023) (lf 131954818678856) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510288969) (lf 6124994650483552600078) (lf 6510288969) (lf 6510288969)) (lf 140204310323415)) (node (node (lf 9961448981879698046982) (lf 1008911880117026844) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1400987) (lf 1130537656016338952) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 1153055655092715542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260675)) (node (node (lf 963870386419851398) (lf 9298122870339612098590) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 98531217821732469624815622) (lf 882802294390292528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 1153051258119880742) (lf 16577847527) (lf 16577847527)) (lf 3514795)) (node (node (lf 100617059360903) (lf 1080976072432517166) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097415308) (lf 8707538817509052563464) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16040943791) (lf 900806791725080606))) (node (node (node (lf 13221666949) (lf 131956428505155) (lf 13221666949) (lf 13221666949)) (node (lf 12953460909) (lf 1144052856703139964) (lf 12953460909) (lf 12953460909)) (node (lf 1810643) (lf 1153018271159943182) (lf 1810643) (lf 1810643)) (lf 140753999036632)) (node (node (lf 11745222791) (lf 1135039057962696732) (lf 11745222791) (lf 11745222791)) (node (lf 16980091053) (lf 1130531059214909452) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 8560081973902582349860) (lf 942147) (lf 942147)) (lf 3440925)) (node (node (lf 1269907) (lf 1144013272942362668) (lf 1269907) (lf 1269907)) (node (lf 57729796874311) (lf 138001863278660) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 8781623053369664536624) (lf 16040960235) (lf 16040960235)) (lf 3482023)) (node (node (lf 7046750217) (lf 138551351476348) (lf 7046750217) (lf 7046750217)) (node (lf 184724396580940) (lf 7969786148149640167432) (lf 184724396580940) (lf 184724396580940)) (lf 9445818464107210014896) (lf 131954482970668))) (node (node (node (lf 13355901063) (lf 7526983236581629083676) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460757) (lf 1144046261109768278) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389402717) (lf 882786896194338836) (lf 8389402717) (lf 8389402717)) (lf 9445872513899808129212)) (node (node (lf 5570207763) (lf 9297942726354516951070) (lf 5570207763) (lf 5570207763)) (node (lf 17248559295) (lf 140747891458070) (lf 17248559295) (lf 17248559295)) (node (lf 7315726437) (lf 1062939679261327396) (lf 7315726437) (lf 7315726437)) (lf 3522875)) (node (node (lf 8191210140077751713934) (lf 9371909854331165917228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147973) (lf 1130533262130511942) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 140750776565830) (lf 139104127639725) (lf 139104127639725)) (lf 3506557)) (node (node (lf 15772016811) (lf 138554572701820) (lf 15772016811) (lf 15772016811)) (node (lf 16443449541) (lf 8707836055084459556872) (lf 16443449541) (lf 16443449541)) (lf 16980549875) (lf 12886392995))) (node (node (node (lf 9887797121270128132100) (lf 105565197139996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516157) (lf 1130500272620437512) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 7969786155846221561878) (lf 6510338135) (lf 6510338135)) (lf 17249067201)) (node (node (lf 810733704834072708) (lf 1144014371514466334) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926681079912863791333380) (lf 1071946881670430756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 8560081975002093977638) (lf 16443547813) (lf 16443547813)) (lf 3244369)) (node (node (lf 1351843) (lf 963870387493060654) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 1071984265065775208) (lf 13758980235) (lf 13758980235)) (lf 9298226494919463764140) (lf 900827138327379996)) (node (node (lf 8707709976289488486564) (lf 1008918478931624012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426780905495) (lf 7969732107153134878732) (lf 65426780905495) (lf 65426780905495)) (lf 2023543) (lf 117660629778499))))))
set_option maxRecDepth 524288 in
private def p23312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc861d2845880870bcc02f84090661009666e80430a360bcc0128333064232a40bc86a300aa0cc41fa8c7309ba13cc27884ef198e338466f82e9036a32ec7178ce30b922ff428986050e961d5439286e70e861304181854b0bb52ff601580d117f931ce1908ca90086337428d8025066606d471f853a8ddf11c41f646a3864232a40dd8ba6880b00fc18a83e507650c8602180250666339466d83210d46018472f43ff89023752190cba719ba010c030840480871bbc5d380431c6e336a021ce330dde2e9c0298ca900a231cc668851500860bac66e862d0c66338c67083ff0b921814190874e9c6f38cc028812b18e51cce3aa87328ddf009466883450dde336a719ccd119ca009466d8337198e0ccc1a28e1f174d38be71b8cdc87670dec22c43af875e11241d94ce599ca3372716c1530231387e01a806c86431cf437a83208d671d4c3594c5583d2139c1c78e4e82b7056c08c4c2d892e362a377c6ef00491b6e3b286db05091bbe19d8cc7025a38ca1cfc471073d06a6199806c804b06a401280551c5e2e9a012c0250351104e24684b2804b00940298e52804b33445d38413008638b402e8ca9004a0bac0968c550dde1d4c3728c2c9b4313bc29f85a90af530b67248e3887e712d418e41a99c862e9c66e81a906ce0fcc70f8e668a6b06046d043f386ce3982180c61704f106a67218ba719ba334473283010a6a0dbc66d81a91ca50fbe1f7843f07e506a60c081a9034e09c41048ce3019e2ff40648c2d009639760378e5c860333441808e6799b601b401886a382623152180c2eb0c5a18cc6718ce10b9201b40118035198e13ac18086a30bb939966398e6106de04ac66d4e6381aa32ea730cc730246315472fc03100d9397672c831e9cb70c7472cc0a31caf1adc3794e55889e11242054e53995203540da8cba9c831b9c3aa804d1c810e56178803b072939261f083e31c92331a728c37b0761393e29e85549c3f146c17983631c3d0e561ca831487270e4c1c884589c9b124422c4e4b8a1e0c72724c4eb19c1391e30384da9c87390c66e4e4586be14ea376c18103511a8e35186ec9c7f38fc65d4e438826339631a8ce49c831bc47014e3f8b763392202c405082538f635e86c69c77077c15244058a360bcc1b18331080a38b271cc3e10602331a012c027004a31541f08cc6863f0bac28883f7063d38de3158ce49c6b086c6e64e3387c23152718cda30de138be02f8e2d824e31ca706ce0d0dc938ae26a85a69c530ba42758300882704cc66d414f829e15f218dc2eb0635104620884470825389e1e5840e9c4b173c27e84da82bb0574709427b80a201b213cc279052209ea711c0331c43015403646b78e9a1ada70fc405066138760058009022d09b6004811884d309b414482689c3704e432284810592198c3b181569c331244191840a9b4301846d04e17892e165c3344dab85b636aa6e7c9bf055624d208fc443087a0b5c336411b823e004c08d473f8c22373a2c0c37b075915f607180fe898b1604262857c8daf1cfc36b46ef8dde380a0cbc501032d0f6e1ed84589c2b0b4c1394e1381c60462708c4c3098a169a707c4f91b3138363a986ef0639382e07d82668357149c0d54de1859a378236fc2850dc61b7a704c3cd0bad381e0c181d90041199e33385a69c0b005426d4e038a2a0c76175831c8e8f1cf43a34e01849a0a926ffc1810a46136a6fec48d075937ee6fa86fa9bf30d6419f8a869bef075c111475989b6192c2e984588d531d64354871909410bfe17482fe86330bac18c4df58ea61bba6f9c44508ae0e626f7c64b1bdd37c617484e306960bfa6f7c5d108b137b62fd865c9bd7126c16e866e9bd311c418283989bcf192424986230cd937962fb85e509b5378e15585530ca537860eb82330451377e32384730bda19826eec2d10cdd376e2018dd98d561b2232fc4770cbd1a76323865d0cbe173c27b84da8d37001c34e869a9baf1924303866d088e175a6eac4a30cca1d4636087168d731d4435c4dd385b619c26e8c4f50a75373e16b866a9b9b060428e81a69b9709541524dc988e20e6a6e3c5f50c79371612682748ce319243384dc385e205fc02080208e9311c422c473b8ea61cea351c6a30e913706280804106291b4638a86ec8d4f1a9c3684073828201ca385c73d0e1536fe2358db186f60e62362cdb10d8936f62c182288d5f1b143578dbb8e2e128a6dcc527035136de0c081aa81cf039c08b4db581c6045a6d9c0c1045136c63b287169b5f03e407980209b5b11c41f54dab8c92125c2d2866e9b53060429481aa9b4f1ba4358c74d0d611cd63a687349b4b191c32f4da38eaa1b9a6d0c5290351367e39a874d0dd1367635e87188e0b35f438c46ab8d561c12384c6e70eaa1c22335c6490cd5366e37387550e59262616389889b3314fc2bc4d9783ae08921eec3dd08b13656252875e9b2701d42a48d8c9b231b043ab422d853208b26c7c183030a0a926c6c1d7040515d632382bf0aea1982391c6430e451af63ad86bc9b170bd417b84589b1303b42ec83ec9b0f09346c2c1d7056e0a926c1c13708ce0522391c4670ca11a6634c87230981360607180209aff0f2c1f64d7d8eb61d626bdc7650d891d8e3b486cb8e3e1b2a360c7650ec51ab603a8202894f0adc0ff44a58d5a1b0221bc4a7086e12926bcc3810755) (q (ReplayFast.packedGroup 6 0x333e71b81451baa31ac0958ccf195537566ea804b004a0bac0a2820b1c6e03540bc8515009a1bc437986f90dfe1b5470180cf1982040c0ce820d013a2fdc34d802b196e378c57c4e03809a1bcc35b804b18da0834051806f019e2fba6eace371c7203547014ccf8c6a32d262bc0cf17f5313e6cd82fa8e4f1264369c2d502bd1a96091812b18ad082e0a2820b183a009439386d31c721a941f08af58246306a369cdd51cc62bd2105c727028a009436980530e2a082c0368e5f006a398431a8ccf0246314a105c6d300a61c543938145004a082c70446d3804a1c9c73386d3028a18d463b8e69066a39ac65283e10246313a735c7270da618d406a81b5198539a631a8cd895f300d438ec4f306291b4e7338145004a3824023871d1cd6033c06a8e6915f201bc10680a30d6e1b4a735c50b0a2a335238ecca7067e32b2105c20b07c2048c38e4e6998020cfc5fd4e6780aa1c4c71bc0d50e991c9e0128e370e4e00d4732c05300d938de0128e6501aa38da732c7271cc700d47104e6198e20cd46374e5387d6113c1cc4e4b80560ff42848e0c9c93014c39e4e4397de31d46388c6f0a12012c0158e0d07f9379e37f86e88e4f1c9c02a87131bce33241a58ce69c7f13e46394e3980aa1c4a71bce03067a32f40da8caa9c67126c0af4e2f86fe01ca70bcaef15e21162704cc75067e31c20a2c02500a209ec0058023006a00bc01881451c1204640a98e1701aa1ad460d8131185e18d461b477b984a01343bd86f28d6b012c6608e2f174e14740d38209014e1ad435b8da30de60c7425a8511199a300c1c582fe9c5f012c5fa8ca51bda01bc0508e258d6a1adc6d186f307e70fcc17f4e1784f6002c028811902a638240a28713005e00d4011802518562fec662806f07160354701851d034e082417e86e50d660292704c051028a1c4c13d8035004a1c9c31a802519b2333e19a8cce9c07329c0da8cb89be318cc1f846a598560cd46144145804a09ec0058035005e1a94011814518622fa4614838b07fa37ae374877b8dfe0ef20a2c05104f6002c08c81530ef6009401a802f0d4a00c401183af0e2203546f58ba70a46069c104874f0096051405385090d6e1bcc18e4deb932a012c6608bf5194a32b403783fd040e0282660c04b009a1bcc35b80a1014e01bc1068bf6932b335465381b919711dee012827b001600d401786a500a21c546ee8119023a0b5424c80d5076208ac1bd877b186230940dc8c268ef71dec6f68cb11946084c4ca477b998206e41068ccb0ef63002660ccc1196e2fdc10b877b87162652352c05115ea37ac105806f06621c54282877b009204640a980d501421a9435b820d0da71b4c0ce4ded97ea0e2c652420b841633541a58cc49bd730041a58bf89bcf0d541a48cca9bc70e141de4ddd8a420cc26eacc31067e30aa57cccb9067e32fa57acc31069630a23bdccad06963292352ccbf069632da1fec38b1be1084632085cf0c7d082e19f8335199505161758101197e30c457a8af919e2300462c804b0a2201bc014831d0de61be435b80a30142082c108815302320364352817d102a0ff40ab86c7050a0a9c0a281510ef51d9627c83148eb700a434d4753888e113c1d6474f9972073c66a4081810200823a6c74d197e06d4656474d837a073c651473d84361ca629181a68e4f1c9c669833519911c9e1a4833d19891c4621e87108e3f12342c0471d98b20cfc62947158a520cc2389c51b06611c4622083ac880b0bc4202470f85e23892371c6431bc506263238dec829304dc0a44159827205620bbc1770311052e09b814a828f04dc0a342fb85d20bea17ec2e905f90c0e174830282af04e40ab4155827205520cec1790339198e32286628ca3190c32846538c86194a332c6450cc91b3637186cc8d871b8c36146d98e3e1b62370c71f0e391a9637086a48d431c5435046f78e2a1bda34fc75b0d3d0a163ad82848dbb1d9436e43c98e7a0f22125c73d04951c3639e874e8dff1d3437f46978ea61a5a260c72909811c0639384c088771c4c21d46dd8e1a10ea36cc71108751a7e387843a87931c041e442858dba0a12125c6d90495001e34f80068d2f1a5c00346a18d42001a352c6a5000d374e0258e4a832f05fc0cb4dc18c9638226dcc6491c2d01360268e028cbf191c32f4da98c9237726c3c51d1ba103ae09f80ea8baf192c2eb46698c9219a2336c6490cd919be324866e834f06040d341a5830206920a8c13b02a106560bf8194832305fc0c8419382fe064a0d1c1810345151e32685468cbb191c32e465b8c8e196a32cc6470cb10cc6179833084b3061412c418f82fe063a0afc13d02bd198632386608e470ab4391431585e20c525d3c05d174d0e9624b83a4808714940214ce585ae379a671c6491bd533860308da899bf0bc46e0457588ee15d266ec02109a2069a12fc3cb0815053e12f814e840f1acc37240a981520082100c2010516081a66dc441076133462cd85c0998f00d41b0806c997701bc0514ca98a7e15da1cac4f907291d2e1698d86804b1d2c73181cf00491b5637086d498e70dec1cd4bfd8a7e35e25d3c18104e236e23aac44f08291d2e01281d3174d1d0e248840e87cb0dec1d543db87ca0f6a0d5c05d030209c40d547258a120c72373c0bb00411a8e23484b28bb7150422c45138caa15da1d2c5a51ba5) (ReplayFast.packedGroup 6 0x13d401981928d6f0d9c71c46b589e63912202c4f308091ac602b8d8081cb039407f407f80b201fa32bc0390325137601e84ff04c20652190c3a3064112de19d831c86fb0df42a343f9849a09da1fbc529034d0f9e27f8194877710f4207431f856e36320d4c03303510c6e27a819284430f2c726421f88e231ca103c5010329063e149820282bb14040c9414f83ea064a071c033031d036e2488e50814b14a405b81a6813f36c41bd843d075501fe110872880930b5413b4005800a012460e807f025630ba03fc005013e0dac614836f18620094199807e809300140718c2b158e2b140248053013e0ccc0128ba7019e30d45f4851101b630bc1fb815d0a3a0db40d386ed18520b4c137802b00d6081c6198131183602940a783e6840f172471486050e1a1baa0aec0050092038c012809f01b6014c1b88035075e30bc5d38ac7158a148c0d386ed043e087413782a5026218f40a78c1a81b70ccc1b7836b01b5038e002809f066600941b3836101b730c4614807f819e03645f440058092036c02980cf0a3a069c104809f06da0d9c1b78333004a01fc025800501c605745ff806f071600ac40a415d80a614740d38209019e038c395804b00de00ac0518c530d6e0fe4379831a81c7012c1dd86f91cae0c6a002c07f0096009402480db00a6033c28e81a70412027c1b6836f06662e9c25b8e35000a2ffc675806f0a22396a002c04b01c605747098153000a1ad435b802b0de60c7c601415d82ba04c45f6415d8096380a071c04b17f2397466640a580a6060401880e302ba384c06a813d02c208a42be828b05420774132802105ea029203fc04901b6027c1b68367198a014c0678bfb005600941c5806f0a3a069c1048333075e38d410e8cb9132a335c2d4853f00fe31c4023820680ff13bc02980cf06ce2fec1b68cc515e22bbc28e81a70dda0b4c199802504de0a94015838b05fa1ba466c86b10cae01fc0f08578896f027c06d8367075d0eee66483f918dd036e1dd804b004a027c19984b709ba0dac06d8ccb0de2033c600473b85960b92378c02b07160fca2c4c4a10d3e1c621f9c3bd0dfa1bec6d18df507e5081e037838b040d036e02581cf01b5137625b83bb00960124029809f066613746738cbf019e3004037858919de148c0d386ed0412028c35b86f306360c7c1fc8cf104e231d22c4c04b1ba6084c72c44dd8776027c25b804b0092014c1998509063a1bcc35b84dd0a46033c0d38209014601bc0e78bf689bb0c5c1d744b787760c5c02480530e7a0eba25ac24d04c50eee06a874f009214d40298529034e0b4c104809f06c20bcc06a81810666009403580cf0de22bec57b8ccb197e3004015838b132a33b425a83a1043a167c2d2859b00e6008412982a519e60b8432b8695093a36fc1dd85770dfa13746d182fe896b33bc1de86fd0df6368c39d82ff096e12d42c446f1813e0ccc01281cf0de11cae0958bee8df331bc5fc804719751bc665b80d917ed0f9e10e82a487bb077c26d40a7888e113c1d840a587ce0f72002c0a7000a029236ac44d08ae0eb225dc4cd0aed067624c815e81b30ff41c58dea8143366c297404980923094012809f01aa03646158c27066606e4618836d1852013437986ff077a0e2c05040d9984e0d9c0dc8c308143033c5f44049813e0ccc0128049009603640508cab06de0dac6568509063a1bcc37f84ba8143009406a80d919460124025809f0666028463583f906361bcc37f819d06da12ee06784ba8a2b03fc289c5f507d112ee6f683bc833b027c1998049004a036406a8ca3195a067403780cf17e902861998051019e2fd403780a106da067465640a197ea012c6528ded0056028417e84bb1c1906760258509063a1bcc6fa86b70dfe1cac05183bd15ea14bc1098385195e13742708cb1196a14fc65985ab0a250366024804b013e0ccc02686f90daa14540ce80d88d37033c5fb40d98092035404f833301b231b43ad836d196e033c02686f102f2012c1758cc117ee01bc01581030d351d6e04f83330092013437c86d50a2a012c3ad819d841a067206dc0cf01b51d6e06a81bd197d036602686f102f2012c1758051019e33045fb815300de384c08c8c5101b21d6a024c09f066600940248ca706ce0d8465680cf194a37b45fa8c57877a379c1fe499589ce01bc01581e900fe369c17f4049804a027c06a8e09132a0db46628cb90666315c10680491c0538261b3874c9c0701bc1c580a30d661bec1de4dd5893a05d266ac47118b70dec1cb4c598e22104a57ac4df0a5d0286174806f01411dee36e86ba81430e2c05086e505f9028635986970142036471646a588d20faa105c4711b6105161bd8de8813f05143bd8053013e3074036803115e9027e012814504161dec0298715013e01b40118035005e14740d3820918a600c4352863518b1081e051820705f931660918c5a98a731c46378bef009601bc1c588159c4a028a04fc77b00a61c541058145004a3754023806d004600d40178031013e035406d81cf0246316206dccbf196e392c5fb409f808e33546628bfb18a60ba41fe838b00de036c37286e90d661a5c358881500fe041c04f80d5046232e26f1c0f501d50ff601583fc9bab014c38a806d006a00bc7214ccf85ca0a24139477b999e38dc71c8c2b041600940678be90ef60e141c58af91851))) (q (ReplayFast.packedGroup 6 0x5de0bb8b2b04d6074c53e803303922b9a135c177165604fc0a0826b004205fc0c08ae703662c0a135cb2502ee2cac55882f1163e0ff437486ff07160d2c1de41778046115c09f8445028205dc135802105e20e643678b350c6a2ca2367c2f109ae13bc2228453082e2cd42da85770caa0fa2135c26b00451a9e2f6865c84d706040bf828d053e07f426c84ef052a111414d826b0af217b432e862b04ea09943e64369899a15fa0bbc6cf02ee29f40998b2882ef1b3c0bb844508a61a9a0bbc6cf02ed09ae2da8b3480471eec1b48023163e05dc020803f15622cbc57381eb051a0a7c1018457088a0a6c1cd8b25071a0f7c13589368d9f18d459a4177807e2b5c01a86cf14f9008e1b48ab1165e1eec01181eb02ee2b9a367c12f1651008e1b487bb004605de019803d14fa04b456b402386d22ac4597838f09ce1eec573802302ee399c367495381361b52274c44d07590da61b487bb09d22a54019828d053e080c4a98b4915822ae45b7844508ae0e741c58aac89d30da43dd81c315fa00f42744953806a00fc54a84e9825a2b621b4c7bb06d213a422984450e7300d4353c03107d513a61b487bb09d2073439c8a8d03d20a3414f820308ae11141cd8a89071a256406b86a712a60be4586837892a70c2c54046a792a60e9c19e8a8486d30a3414f82030f7613a40e6873903d2008c22b8445156a0e6c544838d12b2035c4ca86a715020da44a983a7150a0cfc5488b0d8b5e2a8a1b4c369038a2a424cac1e9071a139c586833313292c364a983a7066a2a1255ac73908ae111401a839d006a07a455a8aad806200cc146829b04c624da39cca69006a00cc0188aa9038a2af439c86331533111422983ea932b37ac17f4739888a114c1f84737871e2652368c7370da20bfa274c29f052a13a405b82288d4f1a9c020803514e91a9e540803315d513a654c84e90d4e1ce2496c4831c511ce653a8e6f03a2069c28e8af68d4f13a454c8e6f038607140d3851d152113a654c84e9155207140d68abd1b9a2ab2274c44508ae1eec01a839d051a0a7c1018a99161a2ae401a84e915d60e3c4968959041e39cc57144e9806a07140d684e9071e2d146e68b0689d313a429e80230aaa1ce43538176961b2bfc0e281ad16312a663dd8033161a2a640db81d116332c646e68b7e961b111422b8141027e370c1ce87bb0066008c146829f04062c3453481b7155a069c28e81d115792c360f48e71071e139c62a892d12b21cdc10786d105fe39cc53c834d161939ce0d3851d0b8139c654081b7160e069c28e81d11689399e368830299bb060466e4ab99572399c5604ab983ca07a457e47bb851a0a7c1018457088a2ae45978ab11ce20e6c57381eb0f760e345924e71851a0a7c10187bc9cd71134734c2f307591ef609f81410f792ae6735828d053e080c7348457088a0e6c55c8aad035a06e4554831b15792ae609f814103d21eec55a838d1b862c340d680248f7b064c0bf84c900411eee09f81410f761ef40104ab595720e341c48ab495732ae41c78b3c9cdf39bc0d681c314f139be57181b714e939b673681c503722b8a736caf7035a2c42735c28d053e080c734813f02822c54735802102fe06b457e4e6b851a0a7c1018ac108ae1114178839d169239b47358afc9cdb13240c94e6988ae04fc22281410302008417884c9073a39a45608e6d03262bf2736c2f1169239ae0f287bd07162dba734c44508ae0bc41ce8e69088a115c178839d03ce1ef47358ab507122ae2735c2f11cd539a626482f11cd207a43de8e6b871e0e3459e4e6983262aa2733c1e71551398608381549cbb11cc0c4c2bb0311159603e814a8ab315642b284da9cb313e427b83e8994f1a146534e57892a185c089840e9c9b1a14160847b1ba636942ef85f89c9719342a2c54508b1391608581110041390e2408645026e118434f4e3983ba08a271bc2f105ea0e5a2fcc5630aae136a2f3c5e70bf2136a716c47f090228ca6cecd9d094514ce299832706e1025e04b81509c57113c224840e9c530564712c6c5094138563608d7b059233140ac858301360ed23aac4910eaa0ed2706c3cb09220c8c2128e19081a38262ff81011c35380e2408483121937b66a68bd90676356a6f3c0b1065a0eba6e9c2c10cb936f623d8ca68457183c249866c844f08ac14982269b4f02dc2cd823d0451360633d860f1b7133c62b4839699df149c0d24ced87a603aa675c32d0b01336615a8da4999b14d41d74ccb80861c5413a4cc5859212243324cc1870601ca65dc4fb0325300e0768c029967133c7154cb1813636f2657c6110cd9329e1608da48dc7118c3714ca58cf6166439f4ca3865e0eba63ac687031131c61c180ad00e531be0cf8e1498db159c2ad84da984f0afc6134c538116314a635c1d7046a02dc2d282db0451314e0418020986b09341334c3388920e6a618c5ff020209e2617c3ed089e0e6a613c46d184d30ae29181a498531b043324c278d162fe2612c2ad08ce15243294c1d8796103260dc32b09b5300e2ec826698030164010472b898e1caa5fcc56b1b492fd62b6809304052fbe16382c911b12fb616486630ec605625f4c29903fd2bc614981fe95df1b643b44ac78a3a0692562c5ff0cc520560fe81db0aed1d6e1f4874f807e1d92395c4d50aed1be608085ff04ed1bce27a81908dd7) (q (ReplayFast.packedGroup 6 0x12042504aeb81f62b8e2fa83ec95bb38fc1cc4aa9849e2aa256dc47f08c21282393c1130e4d2b4e23584b2959b376c0ab4ac1876211042594abd890e041c0ab4ab989421d463a88662956b126c16e866c956317bc32d4aad8b2e338a554c225045201c46004aa3856e2fa41324a9d88ce052a306c5a10c1a19a23b0c14b0d861d843294a99884612ca542c59d09b51abe357815894fb0b6c2cc866a94f318347234a7585ba38ca539c6b709220d9c57c847107960eca538c47106f60882104c13f028208220bbcda302ed26564ca8b5916aa0d2459c4995932a2d0419e8b3c932b0cdc19a8b66926f013c1d647bb802e3812379c0c50759114e062804c841305fc01c80208333113414a829b08a6175c32a866c82ef138c17f4023804605dc1048445126e066437981cd024e2b6a379c937041211140cc804d00ba06ec0e68b02888b00e45424209926e082453e81c114e908260e381cd15cd05de0118a7102ee082449b8aac841305dc104803d0de613bc0fb819104122a5401c85b70bde37cc26241778f7605dc222899514e6071c57f41778a3a1cf410d801700ba05dc0d24a738412002471a813316f51eee22685830f76115c1d8499594f224dc3dd899514e6017471a8457089a0ec24caca790a3a1eec22b844d132a14d40d2821b0769265649b8101052a0a6c4ca827694f324dc53c8aad007a082253cc93714f22ab454ac041041129e62228a988de724dc146829b155a099c0fb86f294e3008c49b8a71153a2a8c5484a71926e1114104803d14f229c40988a8c94f3074c0998b78888b24dc146829b152a13ec10481f7007a0644133863314f21eec2224a7995522a440de8a78888b115c54a8209001211342224a95926e115c2268aad0f762ac45518a9515212ac649b8aad0f76115c2268a9d152b2a541b183ac955b2ab453a81af14f12ab60e381bb15c52a760e98a9c9553074c0dd8b10954707240e98a74953b2a440e38af6952b16dc28e80d8950b13ec0fd819280df04fc0a0806e926f035449b80cf009924de22b844d0783013c1e0420983ee32ea011c2090046033c5604209952a082449b4953827e05040c08061004124de49b86d4841324dc1048afd08ae11340e181b1165e2c5403084458e7a0ec2104c0231582115c09f813b088a050401c82091b860e5c04c81f5165e254c06181cd1529254e0118ac1028200e422b813f041205fc73580208413008c560820912a603145694a6d81360eb2104c05f00aa082454a4937804603145604023926e2a545368ad300ea008c02b82088f77086402c873d0f75008e0668022926f29b45698075126d29b622b807514da2a54226809b075a015406a802294db026c22b8075089a29b4542804d00c20eb2542c09b08ae11341d88a6d0e7a01741044a6d83762c52534c48902b124de02780cb00451ef601e87bc8f77115c22684d9075514be2978d9b07f91ad60d9802489d3119c156865289b301841fb43c180aa0eb2104c12715b906660268199016229b20ccca7d009a06645428061036a29e20ccc09b09d105de29f8295053613bc6ff860b04ed0366277853a814b183c205406f8992132c010404d80461364052804d126e1ad45b5404d809a13640c08ab5153a29a4037833f06962ce2037ca69153a13640528523034e08243dd8583009a060455a819901b22ce4566850900dd03660a0813f09b2060406c8021153a02943dd8457088a013455a839900460a3409d8295027a0e2c1fe882b0dd216ac37f83c1093a2ac206cc177153a008c26c804d03022ad405286b501b21eea534c177153a008c26c804d03022ad405286b50f7604fc0a082f3004200cc55180d981b200cc5344aa3869629a254ec02309b2115c222804d03022ad41cc80a50d6a01fc0bb87bb053e04fc1468141168a0e2c36a82f3004200cc0fe8af703ca2ab235ac07f08ae113435a47bb89b202940118457089a01fc3dd8abd0d6b1ad41d647bb82ee1364052807f009a060422b813f089a05043dd80331cd200823ddc1c51551029626c829f052a02943dd4a69968a071457546e585e60eaa26cc6e502ee0a5414f8223051a29a40fe802308ae11342228aa30996134c26c83b1153a39b2551c04d15462ad609f814105e200d40104aa382ee0a7c1468a6903fa008c22b844d088a0e647368da107612a762d485790b4e17b4540c6730cb913a622b831709d129a60268457027e11340a0817f0066008417983ad0dcb0324026418781920eb2026c04d156a2a22026c177039a01341c28177126e2ae4586802308ae0a7c09f828d089a0504534838b1502370c0fe8b18809b008c0bb893715722c342778457027e11342228141156a29a4542818714ea370c1cc8a8100560cd43dd853f0b5215dc1d68aa30caa2a7427582ff0dca37d4026807f14f12c1e05b80d6830f2ae422b844d07560a3414f818703fa05dc0118937161a13bc22b85a90a2e36846f4853a959b2d34566807f160d2c666d083aa961b07345484ad98bbe175a35ac4ef05e614fc6ff85a90a52115c222829b08a614d435a860b0732175c2ef8576814b0fdc052822895732ae405280d695af12245f64ab9956a29e40da8176956b07340bb4ab185ca05d24cac62b1545135626a857e926f073c0bb47bb88ae11341d5406f80de012c72d46cf807e15f2135c53f1bfd) (ReplayFast.packedGroup 6 0x1d477c4f478cfe36aa6d9c28b1b653d160cf822284df09bc1114f4384aa3d062f08dc0832b00cc0ca4f3f9af61b0437c829919613cf60eb8d930ece1b1c6584f3b89e20fba79cc4f504013cde2a4839e9e6b36b42278de89997043c6654d93855a119c35e8d7d1b2532c61648cb09b272a746c98652840f01041034f3384760b341724f31842a1b6a797c23305c93cb62f884da87cf080c0ff803907cd3cae01c803704c53ca671e8b44807b099c01e8264829b053422282689e4f122416481569e4b0aec2fd84730cc129a61648a68873b11c41ce844f07e13c8e01a839e9e43166c7284f1f82662f9278ec21b0e7d3c6e1bd85a50761021e0ee80871c5d3c661918ea589223a9278bc5830136089a666cccd044d3c5621283cb1b5b0c146d64cc183ba3302637c19f18de015c1134f138702088232bc0fb0cad3c461318f010325129625286649c77193471d459f8b3e168c26d4f0f87961094238830507d13c36087810900413c2e2388ef69c0b192c7024f09806e00e413446ed8452088c29186ec95030aec2f78a80881329d420483ae9e0f17bc3398b2a9e0b0f4c22c4f0382fe06141324c1b87620ebc1c08c1a9c1717d470546579e02195c13146f989120b246bd86c10df132be16b8cae9e03098c27f82669dff17fc20a4ee980be04722c6c37b076216347744ca7849a329a77ec4770ad2198277dc64714e13be62a4821e822f015c08b4ef7884e35fa77ac49502bd3bce30882769de314e43204eef8be6178c5bf4eed89323942252c4a50ed11a0e168868305c93bae0e48cfe9dcb0b447724ba3974607245db4ee98762164c26d855909fa0e5a773c45108860faa772c6830dcd2b362438acc8e5f1cd43974af195e20b9275ac2b703163ad2771c5230b4d3b860da8bb09dbf160c6624edd855a360a76dc325075d3b66298863e9daf0f4430485e31cd13b566368ed39cb6136a3b1c2c909121d8c6624ed186722f3a741c2ad1d053b3e12682729d7301d475c4761855a119c3b04ecd81520672765cec7039e2a4a764c5af075d3b1e53f81d316593b162fa82649d870dec1da4ec1960a06ec53f4ebf864612441d54be397c62ee2719c4911c653af62938059034d2a1624b860d150a19ba75dc25b05493ae62528a9c81ef0adc0c580f704c53ade126861104e93ad601781fc954706345514cef985633bc3354eb380a61bb2758c61115693abe11b81d71b653ab616c8d8496df159c5b74db385b236ca6e9c4751ba53aae2cb80bc9d53124416b86231d3d118e231838d0ca53a9e21383cb15d53a963a9840c97c72eb40d98be29d470b7433d86e69d33093473f874b0c963a62617c471185d3a8631186709d3f165c3384db38b3636ca74ec5ff16213a6e2b5868515613a262c18e889d3309343a582d30c9a2fb274bc4910e293a562fa8266823f19cc308811f0cb93a4e2b682009d230c941b94ca38b46008405f8ca29c6738cc2064e8f9b161a72746c65504d11b9e2cb86e69d17125c728465f8ad2197a744c09b1ca13a1e19183ae95530a4414c8aa88ec71d8c0ab46f996221be40ab4e85830a391a658ccc5196229a2741cd7d0d7a119c54e865300ea152418f4c33887a30ca740c64d03b60a9273fc2b7031a17cc1324e7d8b06026c06d4e7b8b06170273cc6111cdd1b9e24b866e817b19ec39f40a9817a02a205fc0bf0dcd39de09f824f1b0939d623382ad029236543914e6188ea362a102c2050b7207f26cfc05d034d33966cf855481e303c407b802098070b5c12685390cf6398439f8611180633942c58591156a09d413b87bb1bfe007c08c4deb88e237aa739c305073d382e15c8e0a9ce30adc14c825b03f92d662168b589cdf125c3364e6d85320a2c14f83dc9cd7281c08388f89cd309442eb4e6784ca099c01e81929cc309442f18dd69cb70e042a34e47849e0082601c5f30c711886238830518060fa230dc6210c3538fe23883969c67113c1d54225844a38cc11443dd9b1e0f741524e3580720c6a719c0590dd938a629c867b0b89381612882a49a270bc417983708dcb0bd437246b58d6a344a2e9c5d309b537ae18283969bb7126c16e86709ba703ec0a8461b8c36136a6d0c3cd07d1366e33d8daa99c718441d24cbb8e4603b42ec83ee994f0b54152414f8072053a601c44f072d2fd62fa853917e930060ae819300660de25fac4330c812c5615c8b1497db136c5f481a104e92fa6305861509b52dfe2c6859309b50126126804896f712441d84b6f856e08dc0c681d703fd2d6619184108b1f163c2ca84da8de30cd437843ff8c8a0ffa58fc475163d2c562fa8b1495d711d45754add86f62b725aac50715e912de02284b6969b121c7304b4984862fd20adc05702b50f2617783c8849705f41254b4585521592588c48916212d062468e50967b12345694ab185762ac254ec2ad1539183624b860c967311ac6394b3588f6329a597c0511c252bf624c8afc92a70bcc4a9415d80820572595c47b1ba52be61b68af88e2b018438a41978082065a594c2c91af61b042448b1102ae17fc080840e8acb11942b24b2599be0e540fe4b1f888a13ec0ca8b1981f2054258ac24d1c152c461648662961b0ab423386bd1afa05246018722828f0e5c1cf844f00ea0fc407681469607182c30a855895ff123c16b866c95fb0b64060815e95ef)))) (q (q (ReplayFast.packedGroup 6 0x35fa777c7190d7a35f454e84e900ea3cda2edce590aee19342ed4ed59dba38f40ab4aa984a2167c5544ed38d123362723c5ef1f8138562b48cc0956b19cc7a78ab50aba3d6269fc2b50d1a197a665c6891ee533063428f4e86fb15741be4c298ade17dc3304aa380b2373232bcfc5075d179e1638ab88acf034c6e9456587e20fb41ae839489e30afc7bc43d58176330212bc25707a90fce14f80230a920a3410141c389123852078c33507e5022e0e18fa48087010c0f880430486022c2d785930b36127434884f1016203c2278c0430486022c2d785930b36069c5db408b8086022c0f8c08f1ba5022e021849d04861a44278808b018a3b52045c043093a090c34884f10106022c15b85c10a92156c2b381fb03e2008c24e84f1018a0ebc7e58e470bea3ef2278cf9b01ad09862788aa281e305d47d78bb680871a4424e8fe5008616cc2cd85af01e213645db414d890230a425040f18086127434885b301ae3bbc2cd85af01e20ae432b824d18562eda078c175093216047ef83ac808703c411e85bb0b72091433d80cd01a63c946e98cdb18e6010c21983af06f213640ae8ba2808712740ba83af09b2029c66d85f5029a18f41308042829b105c2138ccb116638b425087190d7a1592078cd3f0d2212740a685e71e4a11ec15d82f30caa3c0c76980b1015a031407881509da73f1c06b45e785e605d424c80b501ae0ec47f08381001a3c242f386550a3617020a6c691093a053457581751cb702446e94aeb893202d4728414d893a1a4469f82f31cb6053476981611fc6029c5754ed382ea126405a83b101ae0e047f08fab0afd396e2e085370c5e14c47698e67057205d424c80b51ca2396a69fc3af016a1a4424e8fe29a372f241a58bdc99fb346c69f8cfc829b12740a686911fcb02d47f1c0c51ba605d20a6c63501ae12742e086910c623c240a68fe182ea126472883b11fbf0e0c04c4fdd8552052a777c00f001a3bbc78444a5894a052a7edc28704ed3f6637188688acb15944f34fb785523eda723c2f31c8e381419787ba9f5717cc7844e5b8b8218bc31585370a620ebc05380d705e63eac7348f090516026472d801909b53b865a2894099f307347704bbb977606ec67c4fd78902120c23f89209fab112c1d64fd387be099a6cacd950dc53f4602e8e129f9f1af454e8075056e080c14c8b0c8d5b2c3454e82990d593f3638a83ae9dab0adc2da8ec9014e3b2c179851b0a6e18ac3178ed49f97112c22a83b0881b12442064fc980be0cc27e3c655029914a629484da9da706147694fab8c5618bc7348faa9f8b2dec1984ed3853209447694ba7974e102a281c5f30a053b5673481da8a07063428141db89b6076c76a4ccb849a0b546658ece9f87113c22083ec80873ef4021819c9f830aec33047518ea2128a614cc290e2d3efe1c183ac9f7b0a4414382649f5f30ac0d382d5021e0672765c17f1f5d3b1e7658ec69f77112c22a83aa9f7312443724fb7855a253a6e9c2b91ba5093e1e7824e9f6b0d4c6a54ca7827a329a765c1cd1d9533fe5868718976f2edc67f4fb38902128a7d8cbd7191e04846314faf830607fa7d6c4fb0afd3eae29885370c5e16d4733818505323b4a60ac1e703ca30525decbbd037633ea7d4c127191d3e9e27884f504c93e3e21e8f8e9573120455c4fa5997a33f40d88bbe976f073c0e681b5176d135626384d499570ae4742826704ca05fc07841c383862ed40d68ba88387070c0db8caa9f4711e41cb41ab8356102a7d0c2c5195938964648b4510b5378e0468020849f093c6f1436989860da20aac4831c4a0552130ccdf04c122ce22f846108ba22ca130c3eb04c20fa27cfc4f307d13e7615b82668acb250444589ef055615927cdc0b502e93e6635e8b449f2f35646b2834717ad32b62418e2502ad2e8e65681d3037a2e8a656ccad035e071c5d14cad995a06ec5d54cff9f2e33fc0e98bae9f2f06ec0de8bc080af015c02c8ece9f2b0dc427c857e9f27117c22e89189f23117c22e8a2a9c8f363c72382a49a37084c1068d1a9a7f085c69f4f8f88820eaa7c6c2c512f13e2e20f899a981b30340f58cbc9f130b144964c5d977e04b462e4c7f98fe2efc0908c5c99631b046bd81d7046a0b4c6584f2d8bc23cb27c3c37b012637227a7c4731e9d3e161628abc9f070ad41724f8188e6379432e45a38342168c1134d919b22194a7bfc13b08f63a3a6ccc4ef1b313df6249866e8ba7362c2e984589ef70e9c1b84f798ae217ac32d4b1988e60fa204ac475057a025458c4f3f85a63cfa7bbc61702313dd615a8f5f85963d7a7b9c2b50d4d3dc610b8d00965312445944f6f827629c27b4c6091ed13db630483d108153dae304861318d93da630985588eb314943ac4f6785821a9a7aecd990a7e3d727b2c2bf054919c627d85768bab0b5c24b85d50b3a19c27adc60f1eb5175624b84db0c36168433842598baa0f4c12c4f3d84660b341588f3c99b710f466d43d587aa175a7b1cd7b0d8232c27b0c57d081d3d2e2f685749b07360c39180ed1e951a9e23986a69ebf1a241724f5d8986169a7adc4271c4d3d6653c8f5788ee15bc2f586589d430b5c7504f558a36136a7a9c4770ad231ca7a8c28904ed3d3e2f68658955b19d45564f4d8cfe19b27a5c5d91ded39e616b8e789cdf0b5c308867f1cdd3d2633d8eb09df3) (q (ReplayFast.packedGroup 6 0x3ac01080d118e1086e2c18179009e110c228822f0b8229041b28fe1009e05e4520822f0b060a5c0bf852918022c4c6cb820f133d03c66d1872d16a9012e001817f02f22d5c7fa8b6d00962dc427d8feb0a522c9c0dc8b0e8097012c59f800316ae3fd45b684e3009e086c5b98b550e5a368c6fc8abb03ea03c210dc00316ae3fd41de8b6c8097000c5ab8ff516da05e4027804b1576086c5b88b3f09c637e46d1872d16aa2dcc1dec1cf03a606f45938a8b1c922c3a10dc64d0c8e3eb2025c00316ae3fd41de8b6c8007000c0258b6d04362aec1dec1d3039e2a2c0688b26843705e437b800300962db418b821b16e2138c0278455089637e46d1872d037a2c3c5aa8fd316e5086e7f580f083a333946fc40f1839e2c9a025c3171f76000c18b804b0b5e2dda025c64d0a2e1154225864903a1000e37b8179062e013c32684550c96112c324817f18aa012c27a851709b6003c18d80f1000607462d381a9816e0eb2001c2a1051e16c42d7820303a20e2459b800315aa01fc0d480c3154907462d88b31159e01fc58b81b701862a5a078c64d0c8e16a42bb404b8dee012c1c4838b01e22df42228abe81e303c462a86f700960e2c55740f198aa1bdc025838902f20c5c22a844b1fd63f4c051cfed16f9012e62a86f702f20c5c027804b014603c43988b2d14820dd4061852f157d03c63388b7d09ce013c10d8b13159e031c5a18abe8147012c0bc8317009e028c520837501962b3a051cc550dee0c5c027873118ae0742025cc5502f21bc402584451fd62afc53681d1154d012e3788c550dee013c53785b315662df45968abf00062b4403f8b13036e030c549400389ce012c1de80f10dfa1bec00187331b4637d43598fc5014612e411885549567315453785b30de22abe18b845508960eb40e8c07f155e2acc58281d1018629ea559c1bf0372030c53f4aaf956606e45574a6f8de2315418b84550896171c7e98acb14da29bc0638aaf037e032c5354a6f95922a9c0df80d114dd29b618b8455089629b2565c31708aa112c55f80c707591bc662a86f7062e013c22a844b163a3f9c56585c71fa61bc45be8b1309ce2d0e7208df88de3112c22a831718aa3f4c37b86f115aa032c5a14acb8de216cc5968acb00fe06f45824fe78dee3154027852f8de214bc568807f1be306d45894b1d98aa16ac58e452f8a12138c2974b1d82f23fac62a8df1163a06d459b46f180961bc27eacad1159606e45644df1862e2d2e22a844b1fa519c632686470ce11bde0bc83170c9a191c37b8b4709ea3f546f88b4a9fab315456785490dee2d1c27a8b3f02f21934150864b051e05fc28b84db001e064c7ea8ab704060e342d8882a9fab1bdc5a384f500fe2c240a78b21036e030c5414acf862e1cc622a8fd48def05e402785091fd22b3c7f386f70e62073c5908feb15ea2d2a7f7c38d07793fae326864709f607dc2bf4fe99fd2073c5904fe9862e032c54181bf161201fc7dd4fe780961c927e9c07f07593b9e28b8fba9dc737fc7dd4e9581960eb26fcc02b1fd537c62bb85a91f75315618b8fba96d314e46894b5b83762c4a10dc64d0c92086c7714b43954a06fc58e4aa183a62a5a3a2c745153f114422183e88e8b137477341a9963a06dc59b417988aa110c1cc8445072d013e02781790e8a3f9c0d486351fd11d163a2804f02f20f8454f8a8716ae0d5c5ad4a9f953e2a2c19e8a8e953f0d041a28b688e8b06a40278179088611443a282071be23f9a3a2c28f0a0b0a7474a41a98352013c0bc8a931fde2d720d4c179009e37e4545834716ad013e0d4804f089605e422a83ac897b12f466f44e189c214145ad833516d114161a4833716ad138659d8b3f067a2d0a0bcc33309c2388c0bc40eb84f6397c07544e19fe63fd419981d3168e337c25e84bf9fea05fc2808529162606dc59644bd88aa110c54a8c5507350f7e1478207053a3f4a0bccff31fea2a4c541820702f213842fa8a9e82f33fcc541817f0a0214a453d833319be0e140ae81e11fea2a4c0bc84bd097e2a2c1aa8a8f07be2a7c2ee87450e6a15547fc417982fe3fcc54185010a5229ec7f185211536112c17984430c9a1154151875915423fd45498a8b02f23f8c2828355151e0f7c54f85c90bba1d0434c853d1ff32a5c0dc8a9514fd3fde53d81b914fd3fce7f9834b06a60ccc7118a8a9fe73fd47f98a930666388a7fac17f09ea3d527f9c34d16d914a6326864b05e614a27f8cdff07553f4e1f08fd29fdf0d045b64fe99fd22d927aac64d0c960bcc7aa4fed837a2c5a7f5c38f05fd3fa65a9833b15493f9e7f38a8f16b60cec5a14fe79fce2a0c1a28b3a9fcf0cdc1a88a869fcb110c2288fe09fc71934325817f05e2140426d42fb89ca0e2417d4fe189fe0fa25ffc1e717fd3f7e27e8d7e9f8f1a447994fc5866a0e24273831d00020bfa7d5c5170b5e14ea137c29904dd3e962b685c298eb0aec2368c749e9b0b447a6474986f61d226b1c0511cbd35266a48fa5062e0cf47d54d499a92358c1a48faa9f8306bc6804c5583ea0572368c38f00561b4462a4faf86920cf46a44fab9aa20cdc6af4fa59aae0cd46b54f9b88d20fa25d6c1af17593de6227844107d13dce2458c1c9eb3111c259475189021d4279bc47107d1069e02981a69e131c5430b853495e30ac45784f03889e38fa6bfc4690846) (ReplayFast.packedGroup 6 0xf7c5e2833d178d0f7e1a48337179d0f1e17982f107be2f5c5e38bdb179e0ce41e343df85e60f7c19a834b17a22f5431a8bd287bf0bcc1788bcd17922f1419f86351795031e1a880c68793019c01443c78c6a37b21e2cd9516890bee23e84a2850b35f417d84e882f705ec0be828487830abc7e343bd896212a42568b7516ee362a0c3c471073100a60148433030d08661268b0c830f086421e818684330bc417b8218830f00a417982f505e2061a192c0c906e50bee2a48fce830f061c1b941d185e60bd424c81d085cf04c476e4179895612bc6c540a5855a1af46be8463153900a60bc881b0052119c17982f705ce0bec251847d08fe120440c80a510490bee01482f10e321af46be8cbb1db90b9e17382ad05e21af46be8a9d09d201d42318549073e204a173c6c700520bc417b881f05ce086610c83e885cf0bcc7c787110b2e026c05a822f904a29a43d0421b8b2e0eaa0bcc02905e20bdc234817904330fac0cdc5d901da39d20bcc2f105ee3e6a014c81f0052037e0b987f480cb19242478d8a8053037c20b81791026086423381370c86206c25087190d7a35f476e8a9d168a1c8c274802900ea0e1c03b87b90a920e3c2a7854b0d3e090c1e383c50ed60b9c00f8017001e0bc400d87d10bba0c7c3a08cdd00da1a64032869681bf105c0bc881304321dac23381370c860b9c00f8017001e0bc400d88190846206c2508719103e1af46be8edd153a2d1439184e9005201d41c380770f7215241c7854f0a961a7c12185cb01be0f2438080070fa20c7c66e806d00cb01940cd8bb084330bcc17a847d04362064211881b0906086210dc47d05e60bd424382198f42074605a83ac82f305e40e842038c9229c20bcc47d05e605e4235881b09061e8405a858083a3119c178817908d6206c77784a082f30bd41788e3707321524078c0750ec103ae20d8818819733e45dd40c785e60bc41ab83451a8502861fe834b0141028e29f85430451018e0968c68809f337c049815c809736946de846d02e90106309840a8007000c02084550896013c025836b078201b2025c0031fc6012c292851f1f75012e025852d0006371c103404b809e000c051836d00962df454a8b2d00c61404178864d0c9606d47718b128147000c027806300821154225893700d9018e00183611c45013e02780030a0205fc03180a3150e3fd407540a380c6013c00180a3097e073459140a380c614b47634063809e012c001850102fe2a545af8ff50a52028a027c04b00063f8c0278a95152e2a840dd8b7d0a3a2c5a027c3170c9a000c178864b0a023b8c76080031fc6013c0e683171dce2a4a027c52d009e06f453d404b80063f8c2808455089605fc0258063018e032c5498a7f01d60eac29180f081d729fc549852901e1032e001815d0a920a8414780630406032c22a844b01860eb2065c00302ba0d840498cde818f000c0bc8fe280c7000c7f18179000612f422a844b00c610cc74a837680c7000c25e82070a020bc432684550546112c221817f0eb20d746e3404b8096018c0018fe3019603ac25f8ee706ee031a075c04b000612f40658fe30a0205fc07581799fea3b9a075c06306ee14a45ad40cb8096018c0018fe30a5a031c1928376818f000c25e8ec680970f7c001c00300961364030821900063fd4063804f80c63b1a025c0031fea031c0278b5a8007000c0258b5d009f074c063404b818e000c59d802700c6012c0bc804f0c9a192c0bf84f501962d7c273838905fe1ba439a80eb03c2393c5b0851709b6204c5b2863506e503ae00180c709ea1934325817f0636003c26d851d03762c2a063c04b02f2000c0bf80c709ea3fd459d80cb16be0e247dd864d0c96145c26d882b0b5e2d92065c0031fea05e433885b516c9031e00180c7150e03540018b5d039e2c8a063c17902fe031c06580eb152e13ec7f585291fed03c60dc8a7a81d71d1402a803301d5032e063817902fe2df427d8feb0a5237c459640c7809e031c06580f1168e032456880d5019e2cb439b8abe81e300cc07881d084331cf40fac2191f9507460bf81d11fca14a20e8c2f30c9a192c221845102fe03540e8852109b613fc1f48055088611441b28e5f07e1074658d81b9166503c602a80eb86ca01b2065c0c70096013c5498a9b1506137c1c480cb189e2bd2065ca930a1629ec030873d1d8d031e025804f01962a4c54180eb14fe031c53583fd0dd21bfc7f740c78b06031c7e540eb819608bc76340cb8096160c2a48179009e03ac26f80cb045e17040fa83890da2086c06181d109fe03c4561421b845e160c1508297045213644cf82131fa907d6117858305420a5c0fa80c3045213640dc8b0883eb08bc2a482a1051e080c55b838d03d22562065c04b0b0605e402781f5098613fc10d82fb00aa115419880cb16f50bee0fa84ff06ca2a7a078c0f105f5086e2c185490886114459085c1071229041b283e883eb03ac019804b0b0615241798179009e1934325817f09b6064c0e881f5164217041c4832514810746019819303c2137c025804f03a22adc1c68b550e5e393a0e8c0330326078428384df0096013c1c48e4f0e661cb457a40eb8066012c29e8549009e2d1c273838904362cb40758193029e07840e88abe81d715240258b470712086c596805500660bcc150829d08a205fc27f8a9f06ca))) (q (ReplayFast.packedGroup 6 0xb246bd806488df0bcc01483af01360bd41d58499092e11f475f8325082e030434c816d0dee128438b87191af61af40328a690f461dbc5a28796880700a426b84c90b8a1704346857e864b00a417983af05e20c921dec6a90ca505e612285c281bf0cfc1ac8bc4818300a41de40658f622d3441e402980521a640b78065018200a434c846f02f2037a060c40300520302201c0650b2e12b43ce881100521a64032877909fe100c61384e089ff00a434c86bb1af629a404d82f305ea37f2256c02902d21a6224fc62d0b8d116e16083c98d0a1a9a014c3c9093e0f2403280290dee116c27f858307fe0b2416381670af1127e01486f708b613fc24084ad09450f26014806502da142c24f84170791127e22d84ff090212b424f450b8dee05b4399445b83a213fc01485830a16145440987a3018e331416484170ed20534365845b09221d6228ac0650a16166c27f84810b060bcc22e83b70f422fbc662814d0ed2105c365815902ae026c0808ea501d5142e27f802900ca160c2cd85150f461e6422e82c70a16053228ac4ff090200a4032858305e60bd466282c90ed21b2c0ac809b075a1244285814d08ba1d62285c41716d113fe27f8065043600a4419845d0b3607443e587b1058a14e40e887b105e60bd41788371082e24b4656809b020e0eb4248883c89ff019410d8825005220cc1db881109fe1a340b6850a89ff13fc03282f10cc2033c2d4851489ff019417982f10e8216bc6a88d5f06762f6a256c0650b061c5c36084ac830f0abc39d40298052019417a82f1030e1cf423c8fa3073216ac2d68d391ade07142228024830f0194237802900ca086c2c182f505e2142c24084ff08c20ffc251827f0e321af40a58075030d13fe032821b0a161204014858305ea0bc43c8845f07fe128c13f87191afa194c2a48e3e80530bd41788e3f03a200a4032856d0a9211bc10d85830da213fa2bcc59b0f3113fe3ca87910ee21dbc22f82ab1b223312256c665058e166c3e3402983a2118403285a90b5611bc10d858305e60bc401488510f5a0b240a684171f5e344c4114453819a114a201c7790f6e2d143fd43978f1a00a442442f789fe2122060c1730d310196060806508061a62032c0c105ee123c17a82f3075a005c06284ad00ca033402641a9812636fa060c1a909a2135c2d380c109920bcc17a82f1016e1c441d68399072e123404880930af20ea666581748353134426b85a705e60bd41d4848d03510ea61d486990e5a134426b85a701820bdc20b858305e60bd405b83ad08fa1e240b686fb0a161efe164814c8f131a6439687be8cc30bcc1788d511abe0ce46b74631876e20aa1d4c4d709a21e242468699075211f421e85a701820bdc2c187c30d121a643e184d7099218c43e886610af605d411a808f01ae10cc25e47d1858205d23e1c4170f861a9c16086f70f7d1f0e26b84c9059a0ad466c8f2f0af51efe25087170d822134662879c8f13134426b85a705ea0bcc0d4445b88b6191c39647839b3a2d123b5c2a903d2052a285c50b10a1155624084830f6114562aa8d7085ef037c34c84d709a2100c2d3880905e60bc417b80b702da1c4428a83ea81830bcc17a849901820eb226fc23309bd1d6655e88268a2b007c00782f105ee14523a2c12d1899100e0e8821b0806202237fc2af05c9100e20186ff19961eb237fc02902da1dba201c67f1b5639bc37f8483092e3d342ff867f05a208ac3a286c91af61aac38b87e90836041c201843909411d1655e87e888b7116c37b813b1b151d0617982f10e8237b419c8347868e2f1a3a0c2f305e2350c1a98d5a8e7b0bd417885a91f451cde20d810719591ace09d8649092e398216dc2db0d651cd616e822a8df71bec3b7473388be1174406846f0ff50f2617982f1018e0f243fa472f85161a0a396c45f08ba20ba37fc2c50f851bee01487ac84370bcc17a849704351bde230845d0f051bc62b48b348cb70afc2b5865a8dd30afc5fc446f88ee11ba372c64918591a6634c88028da30bd4178847501220e6234cc69902da1e22359c59904511a660148ccb10851a5e16081508ce30abc2fa8c348b970abc61a45b3849a0b5c77945559aa20e3c60b4543849a14f616582728a5f14e42e345018efe204c03e87b882f305e421785008a4b0b5c75b40df88d2037a237c2f505e233c206fc46f01be12341de85af0965142e014879488df123406384d709a20bcc17a82f1075a0ef405b85a70cfa12cc064837308dd141e236848f0cee12ca06fc2f305e20dc406380de88df11b42378501904600a43bf44ff9056154c3df44e79a5e32e40f58c0889c300a440644df859a37da25fc48b0965031e0638333097b005c007806c8973079460c44a9892611621f8c5ed07e10f7e1578682818f031c1ef43fd892e3d321f8c2f105ee2c621efc2f305e20f7c5e48bd1066a2f5a1efc2f305e20f7c1a0834d1a890f7e17982f11a960cec6ac43c98a720dc21dec48d0dc905e61e482f305ea0bdc0bc83bd096212a4256833516c62d9422c417985e60bc41ef899502f10f7e17982f109c105e617982f102f235221e4c2f305ea0bc417b83c91a9212bc25584e1132a11621e4c2f1096212a42568b53169e362a063c0c705e60bc41ef435386a63b421e3c0c5075d00a60148333002e003c036802905e60bc41e483c707bf) (q (ReplayFast.packedGroup 6 0x1841114037859a075c01b84a7055e0a7412d82a51d96015c06282230a6a1b5201bc1d7059a0abc01b80c5044613bc261829d0a92008c3a582e503f63acc0e4c1cf078e07240e98ba4839f07040e781cd175500de166829d0a92008c6c282af1b1e00dc2ea429d855e0a740018ec48def1244191858086fb077c1be46e582da27b2368c58307fd1b3e75283af0202160c3b146c58836128235ac22f0cd9186630f861903e91ace20d8ada812f0b0423d80f9012d1ac6191840c8d53183c2ef81f90b39031e0eb82231b1a031c0fe469d8d7a35f46c1469987da1b3c1f44669879638622cec4930cd1133e2368412899b1af46be8edd1b1219420fcc5a10b3a07d20f7c1ef03f20a9222ac7531c3101c619f83b91bf61c92007c071006e003a1cec4cd049a133c261845482bb09a40ae839c845f147c6d2853f045d19863088afe8caf14fc29081f48c37122430d46318d761d5c54e84e900ea152459c461b859235ec3608a690cca026c2c18b4084bf122c12f45f9892e0e042ce83b0801f003c35845d5801e2aa22cfc00f1569163e0078caa83b7003c0ed458d801e3a122bdc00f1f0115e60078f2c8ab3003c7864555801e3da2296c00f1ed514a600785d48a2b003c2cf450b801e1632280c00f183513fe0078b7e89fb003c54244e3801e3b3205fc00f017d02a600780a889c3003c65143dd801e0f7226dc00f1cd9135e0078e9889a3003c30d44c9801e29e225ec00f160508260078208895b003c6364455801e2fb2225c00f0b1d110e0078be887e3003c72243eb801e39321f1c00f0bf10ef60078558876b003c6d74397801e314a1c7c00f1c0d0c960078dfe85eb003c6f2422f801e1a720fac00f09b500860078020837b08f4113411d806a01541b0833114e20c52050c11d014206f2068c45f09020ef2050c0a101a22d2c0508fbb01a3109c38a40a1814208bc08e852d01a218f4784845508963f4c22a844b076a02dc75e40d1801e060432684550c96112c27e85291fe1028608e80030142072457940a1823a07d40e4800308aa112c221845115da385c284802503a629dc19284e3000603440508aaa83eb08bc08e82f503ea000c192c1cf15d107d600181f5026629da17ac1c9023908be08e81bd800607240de8ae4823b047406a822e85e7277c49d8553139908be179822f023a16ec221845105ea18d431783250a3a3e7c29d4325800629dc0d78a7a85eb0bcc1178635038e000c0998af2823b0bcc117811d0c6a08bc317844308a23e7c00182f5064a07040e68a76864b060476042f59f563d547dd42978c5e099208ec00f05e608bc326864b0886114417a8635023a060428e84db1ac613cc1f5411d845e0bd431a8297053a04743158274823b014408e806d02d2387208ec62b00a2112c323864908a209ec005800d1c3a04742058f550a6e059c34a42f5845e18d4117862b0192112c228840f0d6e1cc2179c2f300062bec0e08b2c85e7000c57d80d5038e2a4a0face4903e90bc600181c503722b920fac1f509b109b60e281ad162509ae2d58f5c845f000c580822f038e2a92117c003160203540e08b3683a30f2c21183e880af003c16981d7049a1d2c73b814107e63cac01080571e8903ae14c828b04c5022600780851bc5020600780890101031e00784fb04d50306007820900990196005826c805300a40328c130712303a032c38d071e352a014cd6718320e2c6aa401f849a1be200dc1d7046a08a2007c0c10d32006c1f880c10d32006c0e8800f02ea04ec23a86e50da20b0401482f3075e026c06480c502a20f8c5958685082e1a6417a8635003e10dc362822e80370744007849d00361acc0ba401b8036105c063832505e203aa00dc555093a003c0ba80650da2026c05b872d09421c5c6bd801b0f390bc60148fb8845f0bcc17883750e8208ba17ac43307e1006e5348159058a1f2a007c01b047e003c158816d072e3d7c3f6422585960fe210dcc3f1ee235020dbc2cd0466365a032c02905e60eba00bc08f03f9003e00d82b10d22090439d80c10d32086c01482f3002e003c17a82f11f4a059c2858555032601b40db83ab075e124404d87e5076e3ebc03287a2836f005c268801b05621a44120873b044a36dc5ed8d39036e345a112c01b05621cec01484d1059a075c112446f8cf236a2201c2c91579072e5f181b1039634721e3c2e3197e071c5e042f78e9a07040d78eea82f31a4429c863e813f02dc113401b803600a417982f102f2027a0c9c5390b8905e601482f3078d006e06086990052135c26884c905e6005c17a846f00360eac7c7865703a2125c04d801f095a05e42bf85b5056a05b432e8633018e1ee440988250f421dfc7948a6882f3030434c846f0036007c0148178803f18c440f401b88de00a426884c9003e006c29d81798d2205e200dc46f003e135c264857b0b6a15fc0b6801b018e0ad401482f30c663e3c32e401b801e006c04c8501182d007e26b84c9003e12b42bd401f85ee11bc17982f11aba353c6b68339003e100c40f401f8992007c00b800f003608e466e81930d690bde270846f0052152417b84ff103e12f43a044ff8d1a16f217bc4e1095a0bda270c5490052138427f86910b8513fe2a4802905e60bdc7c78ed289c311bc26884c9048a14ea256c245080511f60f581e51a690196250892d0e2e) (ReplayFast.packedGroup 6 0xbbc34f45a588e239d439180ed0ebe3ae4729459f8aba04722c6c2bd011e1c9223ec05b0e2511be60a847c856b0b4415a847708dd15ee5e181bb1a0115e61268f9c8ab304c45c4422d852208b21f2c48d07c909be2a0811c801b00341374555801a1cc21f9c00d07e511be006846e8a6b00342c6452d801a16921d2c00d074914a600686ec828300340a0400f801a003a28ac00d0cad07e600681f88a17003430c422f801a08ba280c00d0d510e76006839c810300340404089801a022227fc00d0b3d076e00681da89fb00342e944f5801a15ea271c00d0ba9135e006857889a700342ac44d1801a1552265c00d0a5913260068528897b003428a44ad801a142a226c00d0a01112e00684fe8887003427e43f1801a138a05fc00d017d02a600680a887d7003426b43e3801a13421dec00d0c3d0ed600684c8872f003425e431f801a12b217ac00d08950b7e0068442852b00341f841f5801a0faa0e5c00d07c5071e00683bc836700341da4185801a0e5a0c0c00d0e1d05fe00682f4823b00340fa4021801a008200ac5491cf500360d9800d0302061408e8275002a1f7a08ec00d030205fc17b811d0c5e3ef43e782df023906ce006818102fe0bdc315811d830205fc08e81b5038232d20d8c125025e2e4a08ec00d0365006614a844d0cdd0036006801905c6201200cc0d5030205fc00c811d037632d208ec1c7003305fc0c08bad17710036069800d063e090c11e801901aa13d43d985b70f91006606a81ca801b003409d80cd09a6132c1bd809108f231cc1cc85ad03963f2c08e83ae801b034c006831f019a06040bf80d5039606fc63985b119b5003600c8243001a02640d8823d0a6a13d43b941b1863e06040bf8c07180a06c406a8b808a6b090c11e85350f6601f43e445358032090c006809909eb0c7c066823d030205fc06a81cb037e13d42d8863d038e14d218fc0d50b760c7a29ac18102fe30dc65a8535042e1f2231ec18102fe348467b81b117cd16de0c0817f0a6a16dc0d88d1f03d6301a2dbcb8103d62f9229ac025180a0e3467a41cb830205fc2dc85b7037f072c5f18cb5037e33ca27ac18102fe2f8c5dc8b850b62085c5f343138b2e3a2a14fc6c11af6122414f81568543040477f429f98622c42137c5790e81089e11e8226845314e4050406f87b60c4c03742278b361d642488743016e0f2c2138227045214d427a8c1c8453109c30b82d31c4e08a4137828b053e0a8431e47598796109c248832b008118f60ef8f4107ba15e431e474d88d200723a1c59b0302027a3a0c475076a3bda31ec5370c7913d629a8ba6897f171429f85c686cf1a3c25f425384a633b20cac1950dd613d40bf86b70a360d9c29d8ed703b51cf626183148e6729c438a473188e617b43428cc10ac6155c32e8637051214c46e081f4879b0f343a4472d8796395a392c2371b191bee0198e6487e704fc1cb83f28de7048c0a44207840e0e7a376c55915f911f623e8c0a887b112421e41ef800607ba35ac13d1d590d4e1a5835284df0a4413744578486115a136c46904d91a9e234805880af19d402b46a38b5236620dbc473036d097e211825e8d2f0b2c6e241d188d20742340c4771851136e14984da8cf31b9444946618cfa19820cac4f5032919a60018ae88cbf0ab46c1461f8c8e3a3a0a3c471028d17563238f7e8a03124428041db89fe076a270c4d309c10986277826089b70a8426d414194e21b540a0813f065a022401083111be5169624986190cd9163615a82d108dd151e12a85d68a7b0f2c21286b088df19e435a846e89ef124479044cf8ce61a9a253c6750cbd0e961d285a506fa134223dc2d10cfe08aa22bc0931d2511563238f64802f0af400b444194d2084c662443d889e0e8420543c78646115218fc18102fe2e8a111c5d904450bc633e848f0d45082633e8208833709940cd826285c305a408c428f891e0a3a152c3cb053b185c70c42978c1e19a2147c68115a509ce5348f17198909b62458a9884b7117c250422381da35fa10dc217042633ea051c3cb084e1d0a030c47b0d2d00560308015050e028a0d9c18102fe3f0466141838b06086c109820f1875018600a82cb0f9901662178412802b016400a828f05ca1a443ec4059802a0a3c0c2817f00b20a5c1724059802a06040bf8059165a2ba40d98b0480b306040bf82f104da2bea00ac01505ca060c0c282e100c20a9200ac2af02ce00543e6401d891a088a00ac181002a00740c282cb00b206040c2853c84471a3c2594209891e11a421884b283f71a1c26741cf8d0e2cf20dbc5ed1ded02ee2498f5a80c3018405187cc80c30a5409e8181002a00740c28060814706140bf8ec480c309cc02ccf7704e9015e2ab80570cde10f42248da50516151a02bc2870526369422085468073187c2ce4037859a0abc0eb803700720a6c226845707e6098c10480570de500e602c8037059a0abc172803900c207ec74640619e4a00e602c82cd053a36141578d8f03ae0184253818d00721752030c059012600dc02c81fb04d213dc03082cd0aee0314051406180b20b340eb82af1c0a0a746c78b6f089603146f04059853a1d2c1668d8503ae0abc0fe818b00b2163405d86ec80b30abc0eb81fd059a0a7418f84fb1c0a363c28a8de100b206da01bc1d7053a0abc16680371ce20fcc152405780b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4e17782ed088205ac72187670902198c2ff84610c8a04dc2c4841f04b61b643af86f70da61764391870719962082383c25b0d220bbc176844102d6390c3b384810cca160c29c82450b891bde220848102d6118417782ed1c861c6432281370b12107c35984170ece20dc2d7881c8da711040b5846105de0bb432281370902162412d84170d2218ea12dc441090205ac23082ef05da390c38c8645026e162420b825b0d661ffc1e58e570fc1096e220848102d6118417782ed1c86191409b8589082e1b1c3b3879b198a096c5348f271622160c3ff809b020217fc30f417f88e605fc32c46cf82d61104230813705de0bb4322848108751b3626b86390a6e3d0c08e46cb84aa2b622eac65d087e175233bc84b1e9e109c32bc5550ac6155c31ec6130c120472220c05908822002233c3cb1651110602c8441108a19140b581670f4e1224164863d106a041c32b84671996210231ec16b00b218f42338465108220a432386dc8c7b05ac02c81670f4e110442282c90912191409b82ef05da1b6432b876902021fac3eb8e9d04490ef60b5813705de0bb438740198c9219bc00c8287077a11642a08da480af162c02b40a9861e0c440fc80a91ca1110602c880100b219fc73c87ea82d705ac2204631857a023c0a841cf892a0a540af400f87961bdc1bd8dad001e37a20b5c1cf02d6106c3c283cb083e1df420b8e190c2e1dd230fce2b16f516be19186650cc6160c2ff863c8a670cb4206426f8582377c323847502760f2c2db875904423964304826e87f70c141f8cf79073100361e585b7001a382420642eb85ba0fc20e7c1cf02d6105c0b6880f083e106c3f982970ffd096e17782ed02722bbc12d41cf82d6106c0e7425b85920fea0e7c61f02d6107c0b0816d0f3638343f9416b85d6096c299816b02da191422f81ce82d70bac0b585af0c3f05b43ff45af8b5e05b417545af9016096c299864505d6187c2d787f88c3f191c7b782ea8b5f11740e7c5bb039d14ce175816b00b220d402c8ea70fad13fe538837b0c9602846f581c7084a0c14299443d884a10f212dc2eb02d613fc12d85ae8c3320e423d880a84b7096c318883884b7016412d8619106902ee08080ba84b7096c30f86318c1e16da30fc1610f4918666c0883e8b5f016442282eb09fe213c12d85ae8b770bbc1768139090616222d7c1610f5d14d63448673101d13fe22d8f670ce6212a175c0590f0e0bac22f878f0c8e11743c0816b0dba1e1227ac0b702810bae02c878709ea120432282ef05da13fc175876c89eb01643c3879309fe1db40b587850f16096c3c786750dce165c1438057007213d212dc48304b513fe0b3877684b704e417682ef0c86117c34f871904b50bae09c858882d70bac08384ff020205aa27fc16109fd02a6054874889ff0bac0b681070f3502a61e780a8874b0b0426742eb888211fc17582ef08021aac38d84a108be13fc1d2853502c21eaa29ac44109fe0e9422d81610f5113fe1d282eb05de11fc20086ab0e36096c3c784ff0f262bdc22e87811c2a1e2a27fc47f05d60bbc20086ab0e36096c3c7876d0942117427f8780890b11cc29a43a585d60bbc23f84010e0e1b3409c81571e4e0a0c318845d08be0e943c987770f021e3c15ac49705690e960ab82c5074a05b430f43a582da202c3f087c50ff20b0434083a4888301643c3805902da20021b3c0551bb9073e0b0879a82d71db43ba8499016a1b4a0b2c1011ea101660b9805902de1dda02cc1730c320d9c0b987ff090e04dc0b2880f00b21fcc20e810708821c1c3668abd05060b1431887c508ce202c33b8daa82cb073c1b3805905de0bac0b587f30ffe1ddc24281650f360b24083841d0d962af20b5c1cf02d60b242dd81cf0b5e0d9c02c810702ae1b24355844102e21b3a2ddc1cf06ce16ea2d7c367090a12243c281630f49073e0b98619026e0d9c3ff848505da0bbc32281cf0ff2119434f86c70805073e21885af039e202a2d7c3670ffe121409b864505de0bb42d7436782e6201c23483668e1f3b74233877a8d53049476e463185de0bac35442239afa1af476e82230e45186e30d86308e071a1c13646ed81421b7653881410162114a367c785083a1df2365cdd908010bd62e185df05e90fee32b83fb1621188630b85b68b5f18c423386dc8b4b0c540e8443588d210c4345841287a720ec54087d480b301640b487a9086a1d32078c3050b4a17643108f790a9203c46f4430d864610347198ea507a20f4c2d78f7b08960c3405446a98b621c0c200461982d21e6a0b5c16b02e21db202cc6190d0e186423680588caf04e417782ed08761b340ab46198d4e186434788468ba7174c04d815915ae1b2c2ff87691dbe0c8c31ece551d7d18660b9867d0c32122440746198cfa18640b7868f0f151866321813905de0bb423382ad0dba1a7c35d87570d8e3b7432885d90c32048c30fcf27101d186607681231e4e1f742e587f08bab183c70c45d386461b3a2ddc1710f09110617782eb020e1002215c2af1c010f9e24b8e9e86fb146c1d7436788560d9a197cd7b0d821102043c37b05821a0404b813b08e6191c22c83cd097a0df41e7811d017e021c761832f004108de0eb823707cd00363ac847502760c8c00645b78eb2124423a813b084e0f2c2058e19001b0cb4050822107020e0c00645b185da) (q (ReplayFast.packedGroup 6 0x27b2089c113061a02d40b087271116195c193c461129a28a45a286bd147a1c647d94113864e26f43428112864f125419346a1968a24d234acee1111519de7ec88a28caf109c32b8cc08cdf0c8c290466d8bfe105c2aa45f39f7a3b5c2f9811c8b973e342eb451599c236dc2c983ae881b384428a41ab892233840d5840c8af7083c68b45459afa15120bcc24102f1102e158824d08563a041c781150b960fe2075c033006203ac75a41cd8af607342054545984a15120d5cce10355199e3268f128b7f0c8c36a85be83ff337c59281fe8c2733f462145bf8646124474386370ea6184a0d2c1a5185614742df45a78a7e145c2d485a689531924254465b89de3ce2028c05100aa307231bc3230e21094e08682528a4312441d783ad1caa0e0428f866680830f2c2e286370a42010231bc5c7097e132c26b8636836b2ef40e681b48ab3317409985588977130c25d4623902a080230ec54116f51866248842d0a720c8c2e285c71eda164c18f41b5836a2eca073cdb501ce3bdc74084d68c27392c2d345df82021b3a205c1b51771096612c840b081e0cb4073457586b60d3c5e3456b8796109c289455f8b8a170c295c531063d13c62f985370c810f362fe855e83b71d640ed4327884e3b5c1e58f25036e0f341938040882b124c3398cae836f109c1e58473057e17b40db8ddf0aea1d6a186c6730e69068e2b58cc082273abc24886e909e2196c21f85df03b6112c3098531065614ac20a805d0226068a14ac4671b7502e621383230a7202e4185837081730c8c248830d052a02e47df45f794d23a2466245f1806a1d922eec13f1e09175e24186ae84fb0454086802080ff01fc13e43bb887e0eea13ec24d04f915ce2b985610239172e312861d0f7516ee0018eba868f37b41a983471a8515c61638978840b1a54075820488230cac30984108abf0c3c79b426f884e09ba281c3d10bad130618f81db0a6e140a006c42700190dce21685ae86530ca41b944ad8d0a10ec2de42378d0a0afc2b582370cb5126e1bd8def09590bbe1e782ee879b15c42af811c8153192424d83cd0151118e23184c08b63117c25187050dc5151635e86ac8a6b17743a384c88a5b192c6e540198c960f32003c019000d130600c84c089930064380446380321a82223c1d909a50a0615882808467178c2f9844a806f08cc01b44198d22090437f425588c222e20f7c67b0831031e6c681fd018e09540f74443844a3f4434b419b849a066a00ac45f01a200540a64441849a33fa21dc5390e2510666dc85970c0e183418f81db0a6e16f21e9ca9d077b3be42744211855e0934586828c82f31a440bc85390b8e08442e2851f063d0d7e2b48f2485df03cc6d642ed85161cea174c5ff04490a36363876716223c9c141c5ff02020892140c24104b71a4439d401f8596007a0b5c4310e99016623880890622394a00cc25b00b20064407405980b23a8c00c880682970f3c77441438d761c5c3ab8a9d08c6128a02cc16b00b2006600c825b0296050a117c42501e1052e00c81671dca1ea20a1c1670f5d00660b5844108c200640a1814b0b76190c1418cad0202202c08388390fb61fbc31182248297052c321822f00320a02117c41b0881052e0a180190882120c0b58461026e0bbc17686d90ebe08bc0a585d90e461fbc30885f10bc21322140c619028508be0b581370882120c23085b10e32050c00c80ed077a1acc30c414b82d600640a582ad10161f6c2e587ee8297105c1f7816b026e0bb4177844108c2120c36c875f0032052c2a484e9045e20b418286ef10420f2c20c8838845f05ac09b82ed05de110423084830db21d7c2a484e90b621c64251843b0d86050c00c8b45076e1f0441088470486165c714414b82d61104230848305da0bbc09b843b0d86052c03a841707de3f0c2d8871909461b643af81430032372411784e9105a2d141db87c11042211c12184970b2e17041af83aa845f05ac220846109060bb4177813708761b0c0a585b10e32128c1c687f90fce172c3e9414380321104241825b02d6118409b82ef05da213c32182ad077a10ec36c85b10b7603b4361875f0e32105c0a587230ca6128c03a84630bb21524617883080331104241816b08c200642dd84a105060a0438c8cad0d7a1bca00cc2e9079611cc20b83d30286124c2218e59051a19742f2822f0b3a00e400c422f845e1454205428d89260a1c146866f1c9614b2221c493079611cc32386591b4a17dc143828d0a5a1514337414387a6096c33b82e880b3050c02c817487a7096c29a42e987a6105c220848304b605ac230813705de0bb466582e908761b0c40785ed08e605ac22084610ce6133c7a78287054e052407683ef07da13e4223866d0cde14fc1da42e982d6110423082830e6e17b412d82e9107619cc2678f4f16a20a2414384f91bae110a1e9c25b08e60f4c0b5844108c216ec14187368b13105c30f425b888205ac23082ef05da191409b84810b12107c72187190d66105c36982c904b61c1a367c6170449096e0b5844108c21b3c361827f029601d40a480ed04b6120417782ed1c861c642518645026e162420b86d90ebe332c79a870f0ce21f6c23187d28e1f05ac22084610d9e1b0c13f814b09020bbc1768e430e32128c09b86450db21d7c3f784630fcd1c1e40b879f0e5a1f8a37bc5f51e1d) (ReplayFast.packedGroup 6 0x11e14180390a02011c086829582ce2372141c039008e11ec1418295083e267214ac41708ba120c14a428380721404023810d08f626a401c8501008e04340a98282821b04341718719054210da171c10d03550a860b38215883e23620d5c24502da059c35e885511be2d1446988c3055e1512086c47b08ba120c25187191afa04344d586e312660a044c3410d88ba120c25187190e2e35ec122869105921d4479385ff0202028c0d5841707763e2c14b810c83571a442138d6a821b05b443840a385961cec14486f8808f00e423d845d008e028c086816708c5043620b845d09060b1425187171af6055c080810d0922389c30b817d883e27ea086c4830946119c38b40a388f61a4412280a3021a059c20f8914821b1a4412283fe81c3160c1fd40a3882e120c16284a30bae1c5c04d8d7b02ae04041e584910a66104420786d90c2e36da023c039021a011c051847b02ce249a051c0390146011c086843708f614040b687190d7a038411f8167054103861578167124a10342a288628147011c086803900ef059c4764047821a028c01c847b0a02011c1578077047e113a03bc4370e32113c50a85450cf1011e0b689b308ba0b142eb8fa1008e04e421b87191afa1af42f3814d042a161c0be80e1142a01dc33c410d886e1c6401c847b0a0211743488245021a06ac15786ff02ce0a44161816d05c624a41f9cb0d10cd0b8e22e8494835711ec0d5816711e106ae12286910981043622e82c50bae026c01c82450356028e21b87190d7a00e423d85010596185c0b38589021a028c47686ff047e05b4150410d8072140430b81670b1210dc38c86bd0142028c47682e30c2e0b2c1fc810d022a0934157816708f605b41508e7f07e60614311818b0815028e30b845d1f4204040514215886e1c5c322814d042a1b6c4ef82ad1109162616584370e3235f422e8691048a0a040c382e5051209dc0808fa111de1b8c462457b848a0ac43414467882e119a291c16711c10eb6156885685431034150421b875a086c61e820f187114562918d9e8a03332c01c44c1858e12560a685830b8a379c69c8dcd0af5113e21b87190d7a113a231c41f1221113e33c8b45128510f607e802088570edc5264283886e1c5c3608d7b11ba260c7938b11050625ca1ffc2c70da20ffa150c8d1168a219a0e1c6c11af612440e18f271622113c150441582da218a206c45d0902128c38c86bd080b233c5a2886287ff35cc1fdcd39041e084c2e28d171546311a1e3cd691a62084c62143ad9a6e34541068c44801f1094007439d88e20fea1b8ccb30819097612e85ba815304f4054430d859610aa11bce9b046d0c2630586ca86030b4c1ce4297855a1a720e4c2e30391044e2468ac081733a1c2df851f078d01e6080853c807300e47c88079022602e44c5890314320b1420f8a291b0228b4137c5e7029a24b465685ff0b06026c08084148173044c05c807900723e441db8a21143e24046c08a230456029400688988457120c3b386c70e322c446628f2714d212842ff85830202026c2c44113822602d439389e6822702e403c8039076e287c0898a2313120edc510822b02c22262115c3b7143e044c51180a1090202d424a813d078a02944a28767048619942c1840480f306dc03c822b06022422115c42d052d01e621680b9036e08ac03c8734836f10b40db40398cae00e405c822b093a09bc0ba43019c1a28f2115ca29092a0edc50f80b5064616fc74383ad0a3e10f203cc0b50cdd00e61868039017219cc115828714520edc50f8079085a17520dbc3cb09220c8c29c8e191eda0dc4184863d089635e205dcb4512a101e62f5850080ef1c8c2e48a9d09d201e403b854b0a9e118a05cc1b70172235c05d89930592380c4c5845d09461c5c6bd815712f204044c982c908ba1d442ff83ff0b06175c04d8300836f02ec05c81b708c211744818a2d001a226a20ac4270c3d0c063aa84d9060106de0db82c70ea217fc05c849d064f16dc0ba41b7817202ec70184a30e321c5c6bd890d145a0b140ab89f1036e28fc2d889511382185c15b824d161a16dc45241b78cae185c0808b59036e0c9c13788a484a707c40ba408184a60202204c09b075e338410d8408807312742cb80570cea124c2ce80391ef902ee24980bb12f23a842cb898e817710547c880b909821454162848309461c5c6bd80bb02ad14567548908898310547c884c10b96026c30989ed0b2e090c6f384090a2a086a309c4831f22128c4f387191afa138e4f786e3128113066c080b91211105620a8493017212744f685970cea015c3738db9007300e414384e302e906ae1e58427035634c4621820d1a1d044e16e80b502251016213875907962dec66d838109ae0fa47e184050e9e1702204cc451a6e0ebc1068ce11a2902e605c80b50e4e25e2089c59708120f9a05cc113016a1ab405c81611f22184c3618481058e0ffc25185830e32336c35e8d7d0cbe1302361c951114a0f1451646139f2228ac51f88a3129e12043c144c190d216c444d40b982c21b0c12186ad016a1c9c0898f910796109c0d586d30db202e42608481058e0ffc25185830e32336c30986bd1afa107c32f88988db3311c68b820d1a7113062138759092a02e44e08ed700861304028c0511c3d1b4e39389ee8d8702d4357c72713d91ab605a87271b02))) (q (ReplayFast.packedGroup 6 0x5d416582450d22096c14086ff05120a843b382770bfe2c4433182c711b509de31f827704ea14c46cf42a18d7a02940b240a38e2e1c6435e8b45014628c44a489b9053b090c14240a3848a1a4414080a311990a6616582450d1a3e0a14ac16714650a0e53083c512bd09be0b3894884b326441428968845721f405c8866836f151438c40b9858a1cda023c1dd051611d40a881bd015e06ca006c00d0172011c5144183830606da113c689031100360b380470172003423d8a58801b05b405c8047122e00e4240800d0472011c05c88b1044e1aec38b84a119960b9c52b4227859a3d8c14c86f9140107d6348823b059a07866d382ed038502e602380b9001a059c05986ae83b7059c4a641d785a638020e1c59b0385073622d890a838708f405b8ccc81f308f40fa86850b2a14c42e24017847a04ec00b40c788b608f409d890b0dc6232400bc2bd03ae16341f58b1f002d02fe07c80f3017d02e60e180470dca02e200dc2d302760af40eb808f046a031c00d41c38c4202e20dec2d3047a06f471c819f0365020616984751af61b047b18273051607740cf81b30102054205cc0b91ba906de11b87191216216c74188e483071c5c38c81d713e227bc4458f63050e364a0bec8a5147e364c15b89c0817702ec45240b982da02e20b2cb45127902e605c800d008e08e40b28ccb1249059623d81651996299a0b2c165199622fa0b2cccb059a05647b182990df228520acc6bb168a277c01b896281cf2d1446240b9808e003411c80b910c611ec07381590cf23cfc46041598eae1b8c43740e788f60b340eb88c1090611747b187170942107c14140b984720f1405c88cf047202e423d82a1056208e46c9871901720b3422e84a1082e107c1e58911016e0c8c3ac86b11c32137c31b86d500ba185c07340b9878a11ec1668483017225940a18f6305321be44a14143855a11740a140b9890611ec22e82b11b263cf438c84a30796109c50b829d0855011e113800c8083112c2e14039999622ca006c047007200344cf4039807211ec020800d008e2962020c041001a011c01c84610171010601c8167001a011c0208916817305b44584041801a011c020841f1c1a2902020c2c704dd00360238039017200e40b38ee5048a011c006891b058a1a440ac804108be332c52d4159883e06dc52240419236281465682cb0e76185c0b2400d8072059c0208ccb1f26003445940418072059c023804102fa06dc20f890e808300e43488041048a011c086841f1996383452140418072011c122869108be193c0b3815902fa107c487804105c505f634882c7048a05342c18de70b8a37340c180c903990566348845f048a08ac6be810d082e107c0ac816d02f90566348824509d205642a48ed70b8613c4225417d9c1a229a0acc4e90a9214bc4e1410d858e12047c4814d0942026c2c1871703060ebc0518ce0817325f43488245030e25b2023c0b9008e0edc280803902b204344cc89a706461b8c0b3875711ba070c12c410d8a0202e40ac8047007205f4086847b14cd04360b383b708ba1b8c3ab875f1af61b8423d8a4d021a249a0bec29502b302e40f08047076e140401c824502b205f4772899d0d220b8a0bec1590072091405c81e1008e0edc28081670d220b8c4cd8bef03b5056601c82450172078402383b70a0211741528ee502ce1a441718915149e120c1e286e3115e1d7c15986e104b605f4250410d89060b140ac81570942026c080810c854b00e412280b903c2011c1db850108ba0b1c0b3869103b60b8c48982a51f3208aa171c323085a14e429784bf1f290a960b688ac83b7120422e83c50dc61d5c6be86c10456198c1b985ff0b6e217205cc047076e00e405c81db1332059c46e8e0d04b311ec4d441db8172011c1db8039048a076c7728933133a1a4430c41db8072091405c8047076e14040b3869104b2076c498861913350966461861911b1076e01c81670592076a05cc047076e140401c825908f60a945268a67085a059c05c89270136120c16281590d8e02940b688c0854b096414ac047076e140401c8167052a292c7068924852b059c1638481076e0a54488842d0b5e1d9c0528414852b0edc22e822b014a05b4141ce0d11550966023803904b2091423d83b7050606dc4ab42838d2211ec1db82810c3227ea12cc0390a02011c1db8167048a096414181b712a90a0e34882810c3227e212cc2c70072076e0b684810072091402383b700fa0a0c0208853119602943b383728083105c24886910502010429b81db1dae18242f082590a050a0e1db845d0456029414181b710d50a0e34882810c32223203ec4810d2209141db845d0942053438c8583014a064c4358281111901e649486e311a1011e023807900fa0a5401c4047807211ec03c807d008e059c216845d0506128c150c481124d0a0e38b86c1124e120416385ae835726ac371893280f3011c03c807d130610b4152407980f2011a03ec0470a0200e4141807d035611ec29141ab8506117424084a303561c6203ec0390a02011c141824508ba11ec21685390d2214bc1ff854902da059c49488670ec201f427488d10ebe010437082fa8507091422e848309461c5c38c86c11afa01e423d86910a5e064c2a4816d0b0633144d584e910f9043620b8f1880f3117424184a30e2e35ec162807902ad) (q (ReplayFast.packedGroup 6 0x134c175407f8c920adc65381d905ae093409e8e81031a062c1f184d31bb601fc53a4047808e02566358006809316442c586cc808f001c22e80470086023c0248eb08087010c0034047800e0034023408f91ca02e44b4407b88ba242405c898e80f3184416b83e7145d012633d89bc808f010c0f78a2e80870ac411f867f0e7500ce12584c8802b111c0244007800e0054019816d147900ce0198015000e00340b0845d12120384517403382da00560038015147a0034460816708ba3f5c52f841b09421c6435e8b450066278401b89648067117452f8927017226a200ac007001a127400a8175145e27b4450841b08ba120425087190d7a2d1416a813d137a253415b824d016a0674084810f161a28ec22a85ef007a0e3a00ac45d02ce005407088fb08ba0384431845d0902106c250871901c21af420288ed056208fc2a28f751249005645b8a0902ce00cc11c816709022474665801480670b2c09b84810c8a24744d182c9199629740a182ad1af61b0437c8a69198a0924798401794ba22dc1e2895a802b3cfc0a18158800f11740068015000e05b471680330836128438c8d7d02c205b422e80170086254437180f9147d010e0b6845d01c2031c479401782da005c11b858d13de1524329827f0e6e23ca019c16d1c5a28cc0198161120900ce0b68033129227a40b6823d05a603e451886e30b621d5c1db8f631436077c29c80b70b36168c23a81bd19a2029c1d7804709ae1592019c01713d1001e00a800d02da0584716845d02f2001c20d80e10942235c38c82c70bce35f40a685ff0b0623cc01988c90dc60732019c243057a023c472824d01ee00cc05880ad0192163c02185e30abd00ce1d78cdb01ae13640a88b2f04f1001e322845d120a26343fe8139059200cc4a481d508b628c4371855305561d5c3ae86db1af61b0419786d71e4e29a4331866503da040c082809d0a1a173403d86050e1a001a019c24300f200cc4f44079811e0af420f8a1b08ea02540a880f300f206cc1c78c7080f302c403480d68067023c12182c9131a12840a68f890e2e160c04d83af01ae01541fb829e802b11740068015047a00cc0fa8e2d113a043420d80b309421c646be888b1d5e21a437188a30d0a166c57e83af0b46064c7e4403383ea38b401980b300f2028c35987190d7a1a8434a824d060202943428189156210fc18481ca814b1af45a2823d129e36cc58640a388ba25245a283c50d7a28c438c86850942105c2cd8afd19b6029c2f68e5d0d3101e67578033806601e435987170e3235ec35e8e25080602ea03cce2d08ba28cc4828949168a0f1435d86bd14621b0438c8b110cda1282019c23d046e00cc35987170e32060c0518cb102f900ce7168a33120a28c40a18cb113d1005622e800d00f202940b38e2d114a2274439841b058e179c250814d0bfe1c642c1888b1afa0b5424c80b50762057c66d83af0706042408784d30876005434285550dd212b472e85c50866158c06a8715032206fa00ac8a508ba05342c1849d11461b8c4348243030a00542e280d7054e00c4019820510fd029622e810d014a039c14c889701c22162086c8a5113a038442d40e79fae1174052841b09421c646be822b08ba038443288590dc60a0442940e185921cda052c691048a117443088bb10ee043420b841f115214e40c984bf0b26135c3204079801a01e4052816701c228cc35987190d7a068c05d40e180f2059c34280e10d661c6435e81a31cba1a82070c07902ce38b422e898d058e068c4a480e1168a128435d84170d822b142aa40a5801a01e405282950d661c6435e8167147e02ec14e89c0814b003403c80a501ce1acc38c8d7d02ce138c4f7829d1359039e240800d00f202940b38571146226341e2814312921b0412186630cca126405a85ff0b060ec466d83af014e0e04670821b076e286c29c8edb0866170418f84d71ef20fb412b8e69061603fa070c7190d7a2d1413740a588ba059c0528a33147e1acc15686c30e321af46be8edd0ca2270407685d90af102960b3845d01ce1acc20d87170e321b0435e8d7d168a02944a78fb70f6a24ac06886510bce152c2a786010c0614d2052c16704860964121848102ce0b5422e82c70bce19942ff8583014a371405a84d9075d02962c182c7137e0ab405280b501c20f1c31a801481cf12040b382d51462263415683c502860b1c4a486c10cca090c2c18499016a336c1d780a70762057c1c18109021e134c0c2843b01ae005420b873880f3039c03c4179921a264c05c8a3281cf12741d4407d998215542b1855705bd01e67eb845d00fa05e450686b30e32261c6be80b9125201e448680e711e105e622e81790d661c646be80a30e6e02e4161899312ee10640d5417994660a04141407d80fa1acc38b87191af61af42018b45014623f447188c711e6039e15b841905222c32051c6bd168a028c48588c9053a2392051c2450d220a040c380e680fb028c4f4845d048a01f420b841f04ee128c47b8691048a0a8435e80a502f22d144ae42a18ece33142c1819313e505e60528179149109de38c86bd168a09dc38c86bd0e2e35ec79386a9141501f6122845d09421c6435e8b4500fa09de13b88cc80fb01f44bf42778562247c2a288e880fb1174163814d0b0609147c48a0b00fa1022051c45d093a028c25184a1082e) (ReplayFast.packedGroup 6 0x128446d800f042907be38c821911a907b633f807f1305075637b887482f71efc73e892c829702740478e5b1ba9027604e80a902ce263a07bc477044d02a6751814a813b059c0bd80f7015202720bdc16701ee052c4de415d86f637aa071c2f701c62eda07bc0f7029b02a404740f781ee059c0b088a10297076401c41438c720c6c7de411f9afa1af41568a9d1dba194c03a80ed0a92057207bc14b0072076407b8167058e12042308471023e2bac0a18f870b0601d47db84a481ef04f407b8167147904de53880a1001f003c29e40dd859e1062019c2c70c8a07541548461026e2b6c0a680d10e2e1c6439085850aa21b6c35e817b006603740a441e38e32107c25041df882e106c20f89a501e2265a0ecc13d01ef02d424c8eed0b260dec00c844b038e0c3c71f40a983b20b743248471015203da0ecc13d0405052e0ec814b011d076615d808f08ee3bf409e80b50932126a0e6c45f08c2221a0e5c60b1e8506fe2fa8f0a837b1bdc4bd41bb812615b410384568347068c4dd41b19f0e00642b941ab86f611c46e48e0f1b6106360ce818c834709144ed419d833a15d405d419d86920d541ab8bca83332f647cb8343179d063668d8bd6823300fc18a406b80be0462034c06b00d200820c5cc7f036231240948b8882ff147c08e40ff801203fa0bccd3f02e905660bc82bb0792056204fc23d0b36027a02bc5690cea015c253817f050e164433585190b7906260558e38830712442ee808882fb38f47934179999626ea0b2c685047a11dc2b48f5705ea19620b1c4910bed057e05a819c82b3332c51a414b88ee052a082c0ad01620224082802082a30b6427a80f68297391c08fc0b50932047a0a1c0b5093231cc08fce5106e21602086c0b30e4e126457e837b0762043c0848581011237741ea8db1060e14a2054c2d5016a06740878109011202a2082c3110731036e1bd80da81ef126409e837b016a067422c814b0ea502a60548db081b7177424880db0b020dc419680f68207124c23b864706f639442c085dd0bf20cb4044839b15ba07e428583d1033212a207cc497016e3c6a07bc08918e503be0ec8c7081cf11f41d840c788d20fb205ec2ad099902ee6a68d6506a22f62047c007011e279c051808f0072001c00682d10cfe059c37f811b01aa08e467789fd01762e840dd8c7c8177041c47a40a3811e001c4d7408f8146058404740a38072023c05182c10bda047a051c007011e028c0b68a28814700e4003800d014a28947c886110cf629f40518902814b3b9401c408f800e023c51480391e92023c6ea40a38172262a047ce6f0071011e11d80468073001c047803914b1023e01c808f000e28a204ec007136d023e665808e812b1184070408f800e00e45148167000e00e4047845f14ad023e01c8007011e038448b408f800e00345284039811e116c01c408f811e117c01c800714062c544e7408f800e023c516803902c61a4401c82b3001a001c529891b01723ccc4d0408f8072001c006808f01c205840b68902811f05b45124039800e00e4003808f0d0a397466589b6811f025400b87191afa1af4390841b011e001c04e81670fee28b444d8a2b026e0ab476e8a9d09d21c8c4f380ef09ca176416a8219002a0a2c4a381e30a9a00cc6d3898a8067191416385e70dbe18043018032813b023c0038167136d02560478007001a059c512408f811e001c04a803988c200e444d4095812a1a1400b87171af6397404e40959166005c04a87170e3235ec04e80a312062464157821911e9028e00b87171af6100c05c8a2d0782268204ec8e70806274204ac8b501c2217a047c00d000e289400680070d22272402189fc80ff1cfc29285150b6501ee11c86fe80f30b4411f86fe80ef041c47940498c22012405e40478e5e0b6a021c245030d005615b813d05aa093461a803d04ca3a0473f825d05be005200bc47f0d89001e0218007001a005c023807900ee058403d82bb099d01ee22e847f0836128438c8d7d0d7a01ec5a286e3114501ee751894c80f3001c03c80171e0e011c6ea4079808e005c021800708ba00346ea82b900f211fc20d84a10e3235f4271824d0b661494032805d1c263c4203cc905129228c424185b1076e28bc50d8c0313d1011e0b380170086011c0b68007012a117420d847f09421c6435e82d10cfe1bfc11c84051cf201fa023c007001a3b947378a08802f005c0b08007002e0e9403c845d008e11fc20d84a10e3235f4021801702da001c03d8ce309c501e622e8047002e05b40038d9b011d011e00b816d000e00345178eab13d1005e021800708ba003400b8167008e01e423f841b09421c6435e86a1155a228203cc047155a28ba00bc49d002e05d2023c45d008e11fc20d84a10e321af46be86a10ced011e44e8949078a28c200bc043000e01e422e800d000e3b9400b841b08fe128438c8d7d0d7a23b405c80471e8e21e2023c16505e613a200bc079002d010e02381f10086011c04e89ed000e3a8c6ea409d847e001c16882b705ca19fc00340959dca001a023c043008e26b203bcea3145d011e04a8043001a001c0238ee500ee01fe22e80b9130501e624b8484808f3b945044043800e192424e8047049a010c01b874b0d6a04ec0ba40438086011c003800d00f2001c75582b70c9201ec653807f03b2093413180fd01ea)))) (q (q (ReplayFast.packedGroup 6 0x2bc07c808e81e3118405c40af815e0ad404740af800e0274007816d039a3b9423d80af13a9039620b841f01e22712057cee5017223b2054c0c90009028e23b86471ea60dec0518182812b02dc27b407585123f6a02bc397093d01262cd809f016e3f32023c0e507d1007e054804708be007c00c808f0cf602bc00780b90092238a023c01f00ae02a400c88ef008e221c0b689be808f041c00c841b08c202e40aa89bf001e026c023401f8152006420d847f003e117c25087171af601d40b688e50806270203ac0a9083611fc00f845f09421c646be86bd0e2e35ec00c808f07ea02544e0888911e209141568a9d0e4613a45a681bb00ea17642a4809b127e051c06b81eb02a10256054841b08fe117c25087191afa1af400c808f01c2239442b83ad11c609143488a9d0e4613a414085d90a9223140a3876b03d6065c661401f8032023c00f816d0de226fa00fc0a90032055c00f88ef110e02544f141578152006447289c1012a21fa0a8c1970009015e02b808e8157125c04984711f0e02ac56e8561002e0ed472885a103f206c414d8f4080b3002402c414f805e3c8a0a5c417033902ae23880aa814702c405140ef801e25c2041c08301dd01660058058829311bc012413d86f611c405580170355047e08f8c0d03d22ffa08fcce9097234f2088c5531475042e3718f3f0ead040e29c8cd081ef36040de40af8cf608f42cc8a7d0c0e07b2055c13f079e040a03dcf1d0a49006624e8007003201ec01b825280f7023c72d80ab00f60f04003407b811e396c00c849d02ea001c00c807b055e02bc07b810b0222047c4608a5f0d661c6410c8a16823f117c07088b704222822088ca5d117e0254533410b924a218c48e86b3088223ea07bc007003201ec05780f70906042c53388c108be17d42388f0f052e078c526410b803202bc003807b01ee0b24085845f0222047c20f86f71155047e65685df0cf1044622f8019000e01ec07b8483042217d42388f0f052e1c64250841f13ed042e24188bf12c607bc36386bd037e047a07bc163124a218c49384810bea11c4787829703c6244203dc2cd0cfe01ea057c08f1cb603dc055c0191ba90216057845280e70774055837f010a01ca07dc0651e21000e12681d70006099200cc08f000e11c409e8499003203ec0a48451014210cc1e640898682358203cc0b305b23bd4088810b039e022403c4149897a2baa0a1cfa71ccd047e15484610291041607a802081f704340a8407983ba38ba019c4c70986189a00bc47106f60412006c7451735001e003841b0296003c04e801700660b2c00686708067106c08382c5017210e456685ff08c2117c04780f707ea0ff433c811f01f6225200bc14b013a003c0038033002e1a4402140179cde093404780f708360abc1fa8671162a110c0b185ff002e24942f383f30e3100ce047814b013a003c00380f708360fd403c88fd11f6047c07d8859118e00cc47f40fb8bea1a441578dd301f6382c134829104a20b940a78e350986189c31c411f855e10641498b4880f33b9404780f70bea396c0b18079002e1c64492811f10c5040e3248497076500f658a8174801b0b141fa80b9020e10e456685ff07f23f446e240078296001c0068241011e05ec34886fe801b003c04e814b001a001c0db803d058a120c00f8103048a0abc77281430d221bfc14881f1161a1b1c38c8157025612820f8c69103e2105c20f85f51de229220f8ccad0202298455c82e91415050e0a5800d000e06dc12282af04b6223a01ec861003e247c12282af07be3f5c49082c70d2217d41728291161a00f43b38ac5028506de0b6814a800f02740a5800d03e2001c101891d14a229740b68093116e06dc20b841f0bea0e7452341b788be08fc24182af036e1282101cf4b011d001e1c2800683e302740a5800d123a023c0f880f712b6080c20b8a5d083e03c4523420388c2120c25087190d7a35f47ee83bd14b906ae0d583b083e305b445b40798cfe01e20f7c15702021b3c50a41ed8b8617140efc531038d06fe07681be801b036c00641bd8cf60dec1898597092e36e430680b10756181c21d81bc83ab1af46be83d2837b071c2de417b85260a1c5a4416388be1184432410388be095206dc13705461b72052c4910c8e11dc08180da81471244675401f9a7e0292007c01f001e027446980a312de058c4ba845f01c225dc73789668147003c051801f013a234c23d89770592058c4ba845f02f6107c706896a82c7332c00fc969001f02740a581bd011e0d7c00781ed02c605b400f81d50836077a0eac45f0906128438b81f11af625fc2018986803f26ac43d801f134a1c5c3594163801e120c04781bd06be3a9c0f78163083e075410282c9026204ac76a4163811e0d7c75381ef08be120c25081f102c507be24189ab10f6007c23087170942107c2fa8f0f1335058e24184a10e2e35ec3608163130d07b604e814b1dca06f2007c08f037a0d7c15788df08be07b44708481001e2c5446a41ed9d5623520dec08f01ee07b40f7816d0406106c0de81df83be21da0dec41f011e03dc0b689a7040a107c04782af037a09341468b0d10f1081643e822f1339080e4d3845f090612844c181f18e321c5c15782cb049a086437c887c803f007c4c241ef83da2384240808f01ee237c22f82af02da003e42a81ef002e) (q (ReplayFast.packedGroup 6 0x5cc00180da810b1a4411c82d303c100de09e80af01e203440be8b44801f11ac1bd800e800708e41698037055e09340c3808501821a5c0cf80fb043a000c26e862f0392033c0268e3b0a5a17f419240fb81821a5c0d080fd044903060608271036603040428239030e0abc01b821d0c52000e0cf824d04ca1ef400140c1810a059c11c818705a63b3c30b8b2f0c562eda042c167055e00dc16980c101f60abc11c824d0182099c2e78f010a0a0b4c1ee84db036202147a240fb849a189429380fb1d9d030615784b50a0a08e434b8225033e0684060830d043a03f6126823918de0abc0d8824d047231bc0b382d30312384c07e827c8367093411c8c6f055e0b4c0c48543034206c4127843c836309341698505096a099c78080c10bd20f720d5c015048d068e2d2819d83a200fc6bf419b88d2088209ccb9d024a2e42059c167016502f62b7859e816702d4393814e80970564040801f8166076408083c5017d005600f82bf04860054343846d0cba17ec0c7401f847e090c00a816f114208fc121801f0102063c4f682b70335007e1218235047e263c00f824303e607dc00a816f046a08fc0b480d5019a2424450813900960204218809d017a1b1c7c2826d145d02f623480bc827302740b48909096212bc0ce86c7017a0204792818e817b35f435e84650272190c54e84e9070e088c05e8a2f0786121c34f419d9f0a28bc290832b0646337c50f8dd10035066650d8899090e041c76a417b856e09442f1826482e302ac19f8bdc8157054c0448355067a2f4a044c35906ae022200fc015019a090c11a871f1682007c0558370802b08fc003856702ea17d400a814e82a706647cb835b068a356a06fc06504f502ee05d834706a6037a05dc34701760d3419a8bd281772f2c1a08d46813b02740b98a28817305640bd407b80f6076c467407b929a02ec349818f055e02e416182c9058a0b944b2894300f624ba05cc0bb02e2063c63a896312b6041c05c819d0d26121c0a98ed501da19c42fa811b04d21904375800c82e302ec0b8894c833b10c405d40878852021a05cc86902e602e2006c00d026604c45c34197812615b41cf418f937a05cc06d4007800e068a0acc00702b101c60038070831b001c7354183800e281a0bdc00714c505e6003842082cb001c4c04163800e22420abc0071361055600389fe82a3001c4fa414f800e27aa0a6c0071421052e0038a12828f001c47c413d800e23aa09dc007120d04de0038922821b001c51b4101800e289a07cc007143903de0038a3481e7001c49c40f1800e272a072c00713a5038600389ba81b7001c4ed40d1800e277205fc007129502ee00389608173001c43640b3800e227a057c0071105029600383be8147001c1dc409d800e295204bc007117902560038a0e8123001c51c408f800e2992046c007138d021e24485d28103001c0408431146d02060038a3708d228ec003801d146d01e6008838300dd01ce2778ca880d311b434384b280c3192c326811c80b30a1c0c7403980aa0cc200fc0931671006e0c6814b003602ec1a68d5280370d647da40198c16151a007c48d08b1001e00c8039001e07d4003400f811e00e4003823d001e006c0598061055a01a400f8079011a035c018814f0a92034420b8058803f00e400f89b880d302bc4e040618072001c047801b016608f40308079011a035c0a78569137d018600f808f02ca275a01cc03902ce00e4047800708e204344d6403991da02940078461011e038406d89d4801f003c00380610072023a030c00f110900e600f80951101006e6ea800f82da0064057803900d205b400c800f137e117c05789c1090200e4048800709421c5c6bd86c10036373c06889bd0a9208f400f81611ce626e461988e507960204030401b82da02bc01c8479003626b2034c41b083e26e403489b4801f00640b680af00721bc40b088e50c9e270409d800f01e1018605080af007204ec0038f2704e62c444f481010e663bfa007c0af0072001c0838e1b0ec617fc2c18a3b0582377c2ae809100c203cc05f8681012e01cc0438145075e138474b811d045a3d02003c09d001e001c04788ed003e036c474400f801e001c05180b901ee117c0708483011e036c0ea871901ca128207bc0b90146001c22f80e1011e03dc06d888081ef117c070808f027605b4078c137137102e600380b9003e023c05780db13b102e600380a5815e2782051c0070172028c052801f011e03dc07889d681ef385404740f19c1a1bb2052c0f1000e277c04780a5199628ba051c0b9000e02bc07c89e3003e001c04780a301ed03e600380af01e2278c003808f014a03de05789d8817302e404780f7003e03e4047849d02f103de05c80f681f3036c45c40f7800e2212052c137014a04fc00b40b9817204ec047809102da007c27f80f6817302e409d808f01f204dc0b68a2e81f3023c048816d090603847c28107083610e436487630d56160c2008a3b062e01841d780f3002d03de7a98a30817305b409d808f017203da034c09100d103de0578a3f1df628ca05cc08f012205b424180af147e018405c8f85020e106c07684390d9235ec35c86ab0e2e04d42008437028a0d0451140af829a02bc0478091074a125c05580f7027901a66f4837f1e2a109418282ef00d20ca40d9401b8c6202fc00d40af9baa) (ReplayFast.packedGroup 6 0x1c00c82cb04b6185c144807504ea045439440198d2200642d4804909a2055c11986388093006429f8691000e05640ab804b0dfe15fc1b484fb0be500660ab8691000e171c29b81748007012400181f5029e024429b859b016e029c02e801908990246003800319a1012600180070206012202ec0070b8618bc02e40038386000c6528091003e04ec04f81a10186001c0e5831f038e02fc0858100818f1c4c004871c81870564040401f803e059c0a740a389b22a8c1d74097814606ea04ac46d0d1612ca041c19902a603dc5e2407d80fa020c5b581291511020e0cc8123152101f60618a8c808f1c7402383ee80db01b407b81b31a6501b669281231a51007e0b3808300fe01f40868161003d00065d781af0001017e04b8ddc80bb170403f402d805a0c0a00ac0151a962f1c0c38d42802b005404481511ab100565e7813717ad001e02e801500da001c0b58a2e802b005402f4063824e018a00ac0150d1e001a031cc670242325200ac08d00da28f400a894d019624240318081000e025445083c50c360272031c063000e122c03440c396ce049c5bc40638846001a02fc26d000d017602e816b000d0176003843101aa018c00380cd031e0374065806d002a030c08c84c5020e0fd402e8133173d017602e805f00d6384c07485f5018d017608d824d00ca04642628085063606ac2fa82d304d2384c02e82750c563c7a031c015031e046406684c501ba041c1fa80cb00da034c076811b00ca09340318085063606ac2fa82d304d2384c02e8275018618ac6bb406387ea032c0c780dd020e046406680d301da0054262805f1c26030c0318bde818703340c78119018503b600a84c517e2323c64b838d013903ae014809c819b063c08c8015000e10c42fa80ed01a6033407541099916323c0bb8b9a81db001c23580d307e103ae59c814916810376065806d1211032e0b48006818701b400a894d0222027205ac35d07c202ac19840af815e355c6b581b117c102be0578d5103322f32057c0f701122f6a041c2d501c2001c041815f016a043c08484d3030a03ac06b40a984a2178c0a1402b9d923162002c0c1097500060028ba5000204cc65e4005800a00ac1b08cb906da32fc28480a9000232f405786f50e1605e2057c0a9036e0012015c69b196e02a40128005000232f4015838b015e05e2054c3f5015102be38481be800b000465e80051972054c0124005804a000465e866915ce03dc0918cb714e632fa000c0ed000232e41b28ba50196074c65f400181ba32dc01280cb062e02bc08f80050186032c65f838b0001047e21280ec81bb03b41b580dd174903b60658cbf01da2e94093802481db032c65f8025033e05c465b8e63197103761f0812d18a1028e6fd80a28187030c5fb40cb8c6a330a04ac16f000d01b60b98006806718e40198e6680b318cc1488142809f013c02c8213041a31ea02ccc1f041e308a027cc791902085c610403f803600fc006404b850203740b9814707821a4409a82410dfe0a4473f804f0ab6012c29c811e80970f0412086910dfe05b41588293169204d4140804f02e6025416182910af603740ff814b02c61224036804b00b203b40fe8ed509ba0634265863a80db090434886ff0ab604d41488e7f019203ac03680550196047e320863f023e1712065c5a9075d0166222817b0a56006a027c17305620a4c5a482810d22090457881a500b214bc02780cf02aa06d403380cb071203dc5ef41759dae010209ac4170d220ac412086ff02e602540b6829101ba0a045fa85f5084e099c0c680ed02c63b7435f86b900ce04d2025c267001a178c08d84cb1db20c7a003c07f002a0914003804b02e9001e2b38006829316b4707411f8b9e05fa05cc149023e054c05c40a38666028a0dfc33305f906f619982fe82f30ccc0bc41bb86660c720dbc333063102261a8808883670d3c04441b1869a02220cfc34b011106661ab8088831310740444187868a02220bec343011105de1a0808882e30cfc0444153867a02220a8c33b0111053619c8088826f0cdc044412f866a0222094c35b0111049e1ac808882470d540444001867e000207ec47301f901ce2d48072823331d40ac406180c213f207fc4f30231004e00980fe816701942be408d811a02ca07bc349011102ce059847b0c1e0c9a006c0f7001903f62f28da0817702ec0998fa881f73ec407d8125025e2e6207dcc63189604a45c6401b80360de404440c18182056207cc909020e28ba07bc1230256049c5c740f18d0e056206dc51706f902ee5eb812b173101c6004800b05c1000605180710dfa00040bb40b989ce02e45fd81e7182102e60f281e919ad019e0338088810b0ddc0428088815f0dd405d8088811b108c1784089811203e4046820914450236044808d1442022406080f8811b02240468901059203e450f868f015e09b450d40af87ea036c04480f90d1e066407680b913690236044816901f102260b9808900fe023402180ae81b705bc0b680f881a30f2c2ed40c198ea01f40c740b988d210c4571808f887e3d6203ec64f00fa10d4047407d82b210c403e40af93ca05cc0a840ab9fbe0c5204bc3a103350256140808f82b20532044c69100ff02540c780f7011219fc044800300fd022604780b902da059c04b8211026d02160a980ab011205c45e84003810a))) (q (ReplayFast.packedGroup 6 0x401480cf0416005600280ea8027000400480130d6e03cc014809b019a02cc067807301d5004e00080131ba200a400e8007021e00540d68cc8802b001c087800100263744014801d035a0252009c09b01b5002604d80250036013c00d80150a36001c01e80d70662042c00980910012144c0498f0300571a8c05f4025804a006a014c029005e03dc0cc801b002a00ac0958b94805f006c00a80bb0057146c0278fc8805300bc012802f005204c4015402f805200c40178075025600fc6428137191100fe0208b2f01c218ac06a402981ee054c0148031007e01d40958c83008200f4597857d012215aa01fc029006200be710810c8053048c07b803f004b0fbc084862f011d0076012801d005200bc07b812302a6342403a8d02805f00a468281b3026e344403a8d0a805300a46828089176500a607b819917610076014801d024603dc000802f007e147479d853a807f04c4630402f8062399200ec02900a600740868715012e00f4098802b006204ac4a98031021a00fc0d98b6d005e324201fc031167e3214017c4070afa024401f402b98be06cc632401d80020072014c01b00da0052012c0290056343c38a802f0e2a013c37d8025000e34c40e28d64805700a4015819f036201c40418d1900be1bec0e08ce6810700a401581b100e201d602786b680e3006c5da806d809e1c52015c0291a0e1c54015802f809e006a015c715000e349c37d8cc9009e07146a940298002001c08680150056341c6c3851d1cca14ec06c8049005e196c1cf80290172251a015c02b002a0434000812f003a3432015c015021a0004687801d8a3a399429d80311e75000600080cf00e200aa000c06d003a012c00080828057007401580148003000405480b70b6a316a000c19701c6033c00a80c50e2a025c0598cd5017e027c000826a80db01b400e4071803a020c004406d8012005202fc00700da067c693401d821a006c02a801d000e033c02680a100ae001402f85c080af025c0488058808f35d46ab819f1ad5007600d80cf04150046048801c801300f40488007009e1c4c35b847d012e004400480d700b2026431783e9008e029c1308faa809f038431780ca806f2ea40e28bdc8047321c0978c9280331cf405a4005800a006427785b5009e2ff40608576800b01d42f8805500e200142a48023009e015c01b80a10796044c39c803f007a18a47b0407580e2001432a80e700ae00dc050807d00360e541ec807501a101c6002865501ce013c02b8037014201c403e801b072a0f642ed8075864216e406b4071800a195402a833100ea12ea01fc4590e7204241c18104800b039c01b8005098613e400d805501960cc2002c0e700ae00dc00285ab020603c400d876500e200fa078c5f10192029c1f4400581ce00dc078801b0eca040c0048005066104460ad80fa81e301540648005066203042bb8ca90c39039e02784ef0b6a18bc078857700e6150408880cb01cd04462778765020600243894019806e04342f88018821b0454086410f8222043a041c04b073e0e642da844900b100ae064802a802b0054041801502322f240978bd0823300540bb81b11a89045608c81230229046608c815301ee351a08ccd4d026e356a08ac10d02fa06cc6a140d181520342089c3cb0211034604880d0822304440a980f71a45044669581371a4901b60368d3a821f34b4698812f1a4d04360868d4b1a8a05c46a9410d821a35640a68d64821b04bc0cf8d60812b00940978cd28003025400040b5816a000202fc05f0001042e0fd800082131a94000402b80560002038c0710001023e0478000820f067400040ab81560002081c1a3000104060cd8000801f003c0004087810e0002079c703000103be0d4800080d301a400040ed87ca0002074c71f000103960b5800081c70a3c00040e184da000206fc6a70001007600e800081bb198400040d584be0002069c4130001033608980008197074400040c38a0e000205fcb41000102de569800081672cf400040a989160002051c42f0001025e2468000812311a4000407f891e000203ac68f0001017633e800080b312cc0004057895e0002027c4ab0001012e2358000809305cc00040438a1e025a020c169000100f60b78000806f12c400040339ee6000200fc4310001006600084b10109000e31a800c800301fc0018001029e007c01e400381c200067728691000e00642e2803700020a040ab4001800603bc34880070032171429b81910b8600cc0c980670a92008c114800302b229c426a80f30462028c22680c9000100de02582af0dfe0a442fa8142806700cc0208107006d0106348801f028e010c09e40378d22001c00c8193008200cc0c485c50006007c01b811b158e013c23e8691000e064c2e281570192012c15786ff00b2042201bc691000e00642e285c3003e0a04021816d01e600dc0e581de80831a440018165008603ba019c1830d22010c072401980320124348800700ae012c15786ff052200cc29b85a901520102019c2330065015e0ab804980321a44001801f000e0b2c140825b008605b40248057199e02cc07980750a7218b406f805c80eb001c071405d800e1564001823101dd015e165800704b6012430a816d0d22010c1408729034e3af413880110012004c06b800d00ae0262024c28900ea145413a40198006) (q (ReplayFast.packedGroup 5 0x2532001c0490082023406e805d002a046c001400180160024000400b80820394024890880130b2404340058016002400080a3060a03f405e8e91000a033c32a839c8017000400580cf0289002e00083050146003400d400982ba0002002c0df0003007c0004003992600140048c8715be2b84007800b191a054c0018c988017004c0078009190e2b7c5708a73174206640054013801e00246438c9b024e05c45d080131919003e05180b28013002407b800b803e3262004c00500960e1400582f915be2b8400b8ba1004e00241b18c8d0032327428b809719aa0dec00784ef17fa047403085d11942327c28884eb096e38c40de4019808a00141c28042802f0014005836f0165002e06f800a8013326406f80f6800b015c06f80051742049c0d881771936321c64680e1018d001606f8009000a321c005819518ee005c0678bf2802f13b41c580a50dfa368c0164009991a00240b88af91935005603b89e8802701546634011803e01a2006ccd5041603bc062802a8017324c0cf8c9a8013008c646400580aa00d400c400387ae003a000c0050006032400080bf06ce03a2000c0110002000c01a8005062a130c01c800719be033c2f88201017201ea002c0a900020144001c0010006001c06b803b0012001404b80a1028202ac196831500f2008403783a1072a03d438e85c1031d002604280e90e39001600080070006035c01d8005062a130c7e4800d000e000c06b8005000200ec38e807d0e2a337c04b80a1072a01241ed83a10b8228bc0c4808a800b1c5400080070006035c048809700b2028402080bf061e00140358fab0002001c00180d70722025c050807d07b603ec0c5800900c62ed40dc8bdc8013048c0cc8138800b04fc1e78392800700241d18097018a001c02d804d074e000c024809100b2028422c8101079e11f400b8005031217045174009800603140208001000e021427980b10012013418a800b020e024406a86670a320602005c08509e60c5407f800b00ca04440cc8153171604945cb400380060004009808509e6019c54680c50082002418a81030016024406a80330cce045c312818080070004009808509e6010400a831501fe0194048800301a5005600980c50013000404284f301da087c2d480088027001c0338bbf151e2a34000805b002611f4056803719be370c1e7800e8027019c5478a8d07460402004c5170a7e002408e807f00ba030c05b872a8013001c58385a6800300a400480010026033c0648beb1882310c1c5820b0139004e01480090026310462181b11705004e0008029018a082c00a80ae801300a40098009008d004e00980098012) (ReplayFast.packedGroup 1 0x394000803d00922282000c0490002000c51e4001800a027404b800b00920104003800101f23c9c363818f0d7a00445a28081050a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23312 : (runProg 6 (evenMask 217) (s23312,get4 s23312 0) p23312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h64 h72 h76 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u20 (R u12 Z1421 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1427 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1430 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1433 12) 20) 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4535 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1144,(R (R Z5676 u27 27) u56 56),Z1144,Z1144⟩,⟨Z2211,Z6953,Z2211,Z2211⟩,Z3011⟩,⟨⟨(R u72 Z275 72),(R Z5121 u26 26),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1472 29),Z5990,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z7339,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3298⟩,⟨⟨Z512,(R Z5258 u32 32),Z512,Z512⟩,⟨(R Z1736 u42 42),(R Z6400 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2558 113),(R Z7577 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5527 u27 27),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6730 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2786,Z4155⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4583,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(R Z5715 u32 32),Z1193,Z1193⟩,⟨(R (R Z2263 u42 42) u60 60),Z7056,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,Z3043⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5144 u32 32) u56 56),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1497 93),Z6024,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7397 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3325⟩,⟨⟨(R u12 Z567 12),Z5302,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1791 u39 39),Z6456,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),(R Z7629 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩,⟨⟨Z980,Z5558,Z980,Z980⟩,⟨(R u103 Z2015 103),(R Z6778 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u103 Z2830 103),Z4216⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4703,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1242,(R Z5757 u56 56),Z1242,Z1242⟩,⟨(R u109 Z2315 109),Z7130,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨(R u103 Z346 103),(R Z5189 u56 56),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1536 93),Z6082,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z7508,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5443 u27 27) u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1825,Z6542,Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R Z7684 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3842⟩,⟨⟨(R u28 (R u20 Z1000 20) 28),(R (R Z5607 u26 26) u32 32),(R u28 (R u20 Z1000 20) 28),(R u28 (R u20 Z1000 20) 28)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6823,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R Z2889 u104 104),Z4363⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5067,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,Z5862,Z1353,Z1353⟩,⟨(R u45 Z2333 45),Z7251,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3209⟩,⟨⟨(R u1 Z420 1),Z5234,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u80 Z1648 80),(R Z6292 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2524 49),(R Z7543 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5499 u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1848,Z6588,Z1848,Z1848⟩,⟨Z2770,Z7776,Z2770,Z2770⟩,Z3879⟩,⟨⟨Z1095,(R (R Z5649 u26 26) u56 56),Z1095,Z1095⟩,⟨(R u106 Z2177 106),(R Z6868 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u124 (R u106 Z2975 106) 124),(R (R Z4471 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4540 u32 32) u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z5694 u27 27) u56 56),Z1148,Z1148⟩,⟨Z2235,Z6973,Z2235,Z2235⟩,(R u124 Z3028 124)⟩,⟨⟨(R u72 Z284 72),(R Z5126 u26 26),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1485 93),(R Z5998 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R Z7362 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u124 Z3303 124)⟩,⟨⟨Z550,(R (R Z5264 u32 32) u56 56),Z550,Z550⟩,⟨(R u106 Z1752 106),Z6412,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2578 49),Z7591,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3726⟩,⟨⟨(R Z908 u26 26),(R Z5532 u32 32),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1936,Z6752,Z1936,Z1936⟩,(R (R Z2810 u39 39) u56 56),Z4172⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4603,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1198,(R (R Z5721 u32 32) u56 56),Z1198,Z1198⟩,⟨Z2273,Z7085,Z2273,Z2273⟩,(R u124 Z3079 124)⟩,⟨⟨(R u72 Z328 72),Z5151,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1508 29),Z6046,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2468 80),(R Z7493 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3331⟩,⟨⟨(R u12 Z574 12),Z5312,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1800,Z6466,Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z7646,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3773⟩,⟨⟨(R Z986 u84 84),(R Z5583 u56 56),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z2023 103),Z6799,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2867,(R Z4239 u56 56)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4716 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,Z5777,Z1254,Z1254⟩,⟨(R u109 Z2319 109),Z7176,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5211 u32 32),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1569 29),Z6120,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z7524,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩,⟨⟨(R Z694 u16 16),(R Z5458 u32 32),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1829,Z6550,Z1829,Z1829⟩,⟨Z2734,(R Z7740 u64 64),Z2734,Z2734⟩,Z3848⟩,⟨⟨(R u28 (R u20 Z1004 20) 28),(R Z5619 u26 26),(R u28 (R u20 Z1004 20) 28),(R u28 (R u20 Z1004 20) 28)⟩,⟨(R Z2107 u42 42),Z6841,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u49 Z2895 49),Z4386⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5091 u32 32),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1357 u92 92),Z5954,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7273,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3258⟩,⟨⟨(R u65 Z447 65),(R Z5241 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6356,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z7547,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5510 u26 26) u32 32),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1858,(R Z6604 u104 104),Z1858,Z1858⟩,⟨Z2774,(R Z7799 u104 104),Z2774,Z2774⟩,Z3885⟩,⟨⟨Z1111,(R (R Z5657 u27 27) u32 32),Z1111,Z1111⟩,⟨(R u106 Z2183 106),Z6887,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u106 Z2982 106),(R Z4492 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4552 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1156,(R Z5700 u27 27),Z1156,Z1156⟩,⟨Z2239,Z7004,Z2239,Z2239⟩,(R u124 Z3032 124)⟩,⟨⟨(R u72 Z288 72),(R Z5133 u27 27),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1489 93),Z6006,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7371 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u124 Z3308 124)⟩,⟨⟨Z556,(R Z5273 u56 56),Z556,Z556⟩,⟨(R u106 Z1756 106),Z6426,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2589 49),(R Z7606 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3739⟩,⟨⟨(R Z931 u84 84),(R Z5540 u32 32),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1957,Z6758,Z1957,Z1957⟩,Z2818,Z4184⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1202 20),(R Z5741 u32 32),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z7089,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5161 u56 56),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1528 93),Z6054,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2480 80),Z7497,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3375⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5429,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1815,Z6476,Z1815,Z1815⟩,⟨(R u124 Z2659 124),(R Z7660 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3799⟩,⟨⟨(R u20 Z992 20),(R (R Z5593 u26 26) u27 27),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6808,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2873,Z4252⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4732,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R Z5803 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2323 109),Z7203,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u72 Z391 72),Z5221,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1583 93),Z6148,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),(R Z7531 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩,⟨⟨Z722,(R Z5463 u32 32),Z722,Z722⟩,⟨Z1833,(R Z6567 u64 64),Z1833,Z1833⟩,⟨Z2752,(R (R Z7747 u64 64) u104 104),Z2752,Z2752⟩,Z3861⟩,⟨⟨(R u20 Z1008 20),(R Z5624 u26 26),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z2121 109),Z6849,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2927 113),(R Z4432 u26 26)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5103 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,Z5962,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7311,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3263⟩,⟨⟨Z491,(R Z5246 u26 26),Z491,Z491⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6368,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z7555,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3644⟩,⟨⟨(R u80 Z819 80),(R Z5516 u26 26),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1865 u104 104),(R Z6612 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2778,(R (R Z7811 u64 64) u104 104),Z2778,Z2778⟩,Z4132⟩,⟨⟨Z1131,(R (R Z5662 u27 27) u32 32),Z1131,Z1131⟩,⟨(R u106 Z2187 106),Z6925,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u124 (R u106 Z2986 106) 124),(R Z4511 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4568,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1180,(R Z5708 u32 32),Z1180,Z1180⟩,⟨Z2247,Z7017,Z2247,Z2247⟩,Z3037⟩,⟨⟨Z298,(R Z5138 u32 32),Z298,Z298⟩,⟨(R u93 Z1493 93),Z6014,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7382 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3318⟩,⟨⟨(R Z560 u76 76),Z5283,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1786 u39 39),Z6434,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),Z7612,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3759⟩,⟨⟨Z936,(R Z5547 u56 56),Z936,Z936⟩,⟨(R Z1972 u104 104),(R Z6771 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2822,Z4200⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1235 72),(R Z5746 u32 32),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u45 Z2298 45),(R Z7099 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R u103 Z341 103),Z5181,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1532 93),(R Z6070 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2495 49),Z7503,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3434⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5438 u26 26),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1821,Z6534,Z1821,Z1821⟩,⟨(R u124 Z2671 124),(R (R Z7666 u64 64) u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3817⟩,⟨⟨(R u20 Z996 20),(R (R Z5602 u26 26) u32 32),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6817 u64 64),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,Z2881,Z4332⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5061 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R Z5813 u56 56),Z1304,Z1304⟩,⟨(R u109 Z2328 109),Z7209,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3205⟩,⟨⟨Z406,Z5225,Z406,Z406⟩,⟨(R u93 Z1593 93),Z6214,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z7538 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3559⟩,⟨⟨(R Z748 u16 16),(R Z5477 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,Z6574,Z1837,Z1837⟩,⟨Z2763,(R Z7769 u104 104),Z2763,Z2763⟩,Z3874⟩,⟨⟨(R u93 Z1076 93),(R Z5642 u26 26),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z2170 106),(R Z6857 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2946,(R (R Z4454 u26 26) u56 56)⟩⟩,⟨⟨⟨Z265,(R Z5111 u56 56),Z265,Z265⟩,⟨(R Z1410 u92 92),Z5978,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2364 109),Z7320,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3294⟩,⟨⟨(R u106 Z503 106),(R Z5253 u27 27),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1712,Z6379,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z7568,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5521 u27 27) u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1870 u104 104),Z6630,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2782,(R Z4148 u32 32)⟩,⟨⟨Z1139,(R Z5670 u27 27),Z1139,Z1139⟩,⟨Z2198,Z6949,Z2198,Z2198⟩,Z2990,(R Z4519 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4536 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1145,(R Z5678 u27 27),Z1145,Z1145⟩,⟨Z2212,Z6957,Z2212,Z2212⟩,Z3016⟩,⟨⟨(R u72 Z276 72),(R Z5122 u26 26),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1476 29),Z5992,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z7353,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3299⟩,⟨⟨(R u12 Z513 12),(R Z5259 u32 32),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1737 u42 42),Z6402,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2574,Z7588,Z2574,Z2574⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5528 u27 27) u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6741,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2787,Z4156⟩⟩,⟨⟨⟨Z35,Z4584,Z35,Z35⟩,⟨Z1195,(R Z5716 u32 32),Z1195,Z1195⟩,⟨(R u106 Z2269 106),Z7064,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3044⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5146 u32 32),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1498 93),(R Z6026 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7489,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3326⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5303 u56 56),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u103 Z1796 103),Z6460,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),Z7643,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3765⟩,⟨⟨(R Z983 u84 84),(R Z5573 u56 56),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z2016 103),Z6793,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u103 Z2832 103),Z4220⟩⟩,⟨⟨⟨Z88,Z4704,Z88,Z88⟩,⟨(R u72 Z1243 72),Z5759,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2316 109),(R Z7145 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z380 72),Z5208,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1553,Z6092,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z7511 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩,⟨⟨Z671,(R (R Z5450 u27 27) u56 56),Z671,Z671⟩,⟨Z1826,Z6544,Z1826,Z1826⟩,⟨(R u113 Z2714 113),(R Z7733 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3843⟩,⟨⟨(R u20 Z1001 20),(R Z5608 u26 26),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2083,(R Z6828 u64 64),Z2083,Z2083⟩,(R Z2890 u104 104),(R Z4376 u27 27)⟩⟩,⟨⟨⟨Z141,(R Z5069 u56 56),Z141,Z141⟩,⟨(R Z1354 u92 92),(R Z5864 u56 56),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2337 45),(R Z7265 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5235 u26 26) u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u80 Z1652 80),Z6350,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2525 49),(R Z7544 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩,⟨⟨(R u80 Z806 80),(R Z5504 u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1852,(R Z6598 u64 64),Z1852,Z1852⟩,⟨Z2771,(R Z7781 u64 64),Z2771,Z2771⟩,Z3880⟩,⟨⟨Z1105,(R Z5652 u26 26),Z1105,Z1105⟩,⟨(R u106 Z2178 106),(R Z6873 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u124 Z2976 124),(R Z4475 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4547 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1151,(R Z5696 u27 27),Z1151,Z1151⟩,⟨Z2236,(R Z6974 u104 104),Z2236,Z2236⟩,(R u124 Z3029 124)⟩,⟨⟨(R u72 Z285 72),(R (R Z5127 u27 27) u32 32),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1486 93),(R Z6000 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z7363,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3304⟩,⟨⟨Z551,(R Z5266 u32 32),Z551,Z551⟩,⟨(R u106 Z1753 106),Z6416,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2579 49),(R Z7597 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3729⟩,⟨⟨Z926,(R Z5533 u32 32),Z926,Z926⟩,⟨Z1937,Z6755,Z1937,Z1937⟩,Z2815,(R Z4175 u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4608 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1199,(R Z5723 u32 32),Z1199,Z1199⟩,⟨(R u124 Z2274 124),Z7086,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u72 Z329 72),(R Z5153 u56 56),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1509 29),Z6048,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),Z7494,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3333⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5420 u32 32),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u103 Z1808 103),Z6470,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2626,(R Z7652 u104 104),Z2626,Z2626⟩,Z3793⟩,⟨⟨Z988,Z5586,Z988,Z988⟩,⟨(R (R u103 Z2024 103) u104 104),Z6800,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2868,Z4247⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4719 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5784 u56 56),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u109 Z2320 109),(R Z7180 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z385 72),Z5212,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1580 93),Z6124,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z7525,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩,⟨⟨(R Z695 u16 16),(R Z5459 u32 32),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1830,Z6552,Z1830,Z1830⟩,⟨Z2742,(R Z7741 u104 104),Z2742,Z2742⟩,Z3852⟩,⟨⟨(R u20 Z1005 20),(R Z5620 u26 26),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6842,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u49 Z2901 49),Z4420⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5092,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1358,Z5956,Z1358,Z1358⟩,⟨(R u109 Z2357 109),Z7307,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3259⟩,⟨⟨Z455,(R Z5242 u26 26),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6362,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z7550,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3637⟩,⟨⟨(R u80 Z813 80),(R Z5511 u26 26),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1859,(R Z6606 u104 104),Z1859,Z1859⟩,⟨Z2775,(R (R Z7802 u64 64) u104 104),Z2775,Z2775⟩,Z3934⟩,⟨⟨Z1114,(R (R Z5658 u27 27) u32 32),Z1114,Z1114⟩,⟨(R u106 Z2184 106),Z6894,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u124 Z2983 124),(R Z4495 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4556,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,(R Z5701 u27 27),Z1158,Z1158⟩,⟨Z2240,(R Z7009 u104 104),Z2240,Z2240⟩,(R u124 Z3033 124)⟩,⟨⟨(R u72 Z289 72),(R (R Z5134 u27 27) u56 56),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1490 93),Z6008,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R (R Z7376 u64 64) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z557,Z5275,Z557,Z557⟩,⟨(R u106 Z1758 106),Z6428,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2590 49),(R Z7607 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3741⟩,⟨⟨(R Z932 u84 84),(R Z5541 u32 32),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1968,Z6767,Z1968,Z1968⟩,(R u103 Z2819 103),Z4187⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1229,(R Z5742 u32 32),Z1229,Z1229⟩,⟨(R u124 (R u106 Z2282 106) 124),Z7092,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u72 Z334 72),Z5163,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1529 93),Z6056,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u104 104),Z7498,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3382⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5430,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1818,Z6480,Z1818,Z1818⟩,⟨Z2660,(R Z7661 u104 104),Z2660,Z2660⟩,Z3811⟩,⟨⟨(R u20 Z993 20),(R (R Z5597 u26 26) u27 27),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6810 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2875,Z4314⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5058,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z5806,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2324 109),Z7206,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5222 u26 26),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1590 93),Z6150,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z7532,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3501⟩,⟨⟨Z724,Z5464,Z724,Z724⟩,⟨Z1834,(R Z6568 u64 64),Z1834,Z1834⟩,⟨Z2754,Z7748,Z2754,Z2754⟩,Z3866⟩,⟨⟨(R u28 (R u20 Z1009 20) 28),(R Z5638 u26 26),(R u28 (R u20 Z1009 20) 28),(R u28 (R u20 Z1009 20) 28)⟩,⟨(R u109 Z2122 109),Z6850,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2933 113),(R Z4435 u26 26)⟩⟩,⟨⟨⟨Z244,(R Z5104 u32 32),Z244,Z244⟩,⟨(R Z1407 u92 92),Z5966,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7312 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u106 Z492 106),(R (R Z5247 u27 27) u32 32),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6376,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7556 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3645⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5517 u26 26) u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1866 u104 104),(R Z6616 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2779,(R (R Z7814 u64 64) u104 104),Z2779,Z2779⟩,Z4134⟩,⟨⟨Z1132,(R Z5666 u27 27),Z1132,Z1132⟩,⟨(R u106 Z2188 106),(R Z6931 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u124 Z2987 124),(R Z4515 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,(R Z5711 u32 32),Z1181,Z1181⟩,⟨(R u12 Z2249 12),Z7039,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3038⟩,⟨⟨Z300,(R Z5139 u32 32),Z300,Z300⟩,⟨(R u93 Z1494 93),Z6016,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),(R Z7387 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3319⟩,⟨⟨(R Z561 u76 76),Z5284,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1787 u39 39),Z6436,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2604 113),Z7614,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3760⟩,⟨⟨(R u20 Z946 20),Z5549,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨(R Z1974 u104 104),Z6772,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u103 Z2823 103),(R Z4211 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,(R (R Z5748 u32 32) u56 56),Z1236,Z1236⟩,⟨(R u45 Z2312 45),(R Z7106 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨(R u103 Z342 103),Z5182,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1533 93),(R Z6072 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2498 49),(R Z7504 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5439 u26 26) u56 56),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1822,Z6536,Z1822,Z1822⟩,⟨(R Z2677 u84 84),Z7667,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3818⟩,⟨⟨(R u28 (R u20 Z997 20) 28),(R (R Z5603 u26 26) u32 32),(R u28 (R u20 Z997 20) 28),(R u28 (R u20 Z997 20) 28)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6819,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z2884,Z4334⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5062 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z5816,Z1341,Z1341⟩,⟨Z2329,(R Z7214 u64 64),Z2329,Z2329⟩,Z3206⟩,⟨⟨(R u1 Z408 1),Z5229,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1594 93),Z6246,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R Z7539 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩,⟨⟨(R u80 Z755 80),(R Z5495 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1838,Z6576,Z1838,Z1838⟩,⟨Z2764,(R Z7770 u104 104),Z2764,Z2764⟩,Z3875⟩,⟨⟨(R u93 Z1077 93),(R (R Z5643 u26 26) u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2171 106),(R (R Z6862 u64 64) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z2967 u42 42) u60 60),(R Z4463 u26 26)⟩⟩,⟨⟨⟨Z266,Z5113,Z266,Z266⟩,⟨(R Z1411 u92 92),Z5980,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2365 109),Z7328,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u106 Z504 106),(R (R Z5254 u27 27) u56 56),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1733 u42 42),Z6380,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2555 113),(R Z7570 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3689⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5522 u27 27),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6638,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2783,Z4149⟩,⟨⟨Z1140,(R Z5671 u27 27),Z1140,Z1140⟩,⟨Z2199,Z6950,Z2199,Z2199⟩,(R u106 Z2991 106),(R Z4520 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4538 u32 32) u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,(R Z5679 u27 27),Z1146,Z1146⟩,⟨Z2224,(R Z6958 u64 64),Z2224,Z2224⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨(R u72 Z277 72),(R (R Z5123 u26 26) u56 56),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1483 29),Z5994,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R Z7354 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u12 Z517 12),(R Z5262 u32 32),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u106 Z1749 106),Z6404,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2575,(R Z7589 u104 104),Z2575,Z2575⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5530 u27 27),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1924,(R Z6747 u64 64),Z1924,Z1924⟩,Z2802,Z4167⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4588,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1196,(R Z5719 u32 32),Z1196,Z1196⟩,⟨(R u106 Z2270 106),Z7082,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3045⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z5147 u32 32),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1499 93),(R Z6028 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7491,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3327⟩,⟨⟨(R u12 Z569 12),(R Z5308 u56 56),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u103 Z1797 103),(R Z6462 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2615 113),(R Z7644 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3767⟩,⟨⟨(R Z984 u84 84),Z5575,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z2021 103),Z6794,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u103 Z2833 103),Z4231⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u72 Z1247 72),Z5760,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2317 109),(R Z7148 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5209 u26 26),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1567 29),Z6114,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z7522,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩,⟨⟨Z688,(R Z5454 u32 32),Z688,Z688⟩,⟨Z1827,Z6546,Z1827,Z1827⟩,⟨(R u113 Z2719 113),Z7734,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3845⟩,⟨⟨(R u20 Z1002 20),(R Z5611 u26 26),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u45 Z2095 45),Z6839,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z2891 u104 104),(R Z4379 u32 32)⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z5071,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R Z1355 u92 92),(R Z5865 u56 56),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2338 45),(R Z7266 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z5236 u26 26) u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1654 u92 92),Z6352,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2527 49),(R (R Z7545 u64 64) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩,⟨⟨(R u80 Z807 80),(R Z5505 u56 56),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1853,(R Z6600 u64 64),Z1853,Z1853⟩,⟨Z2772,(R Z7797 u104 104),Z2772,Z2772⟩,Z3881⟩,⟨⟨Z1107,(R (R Z5653 u27 27) u32 32),Z1107,Z1107⟩,⟨(R u106 Z2180 106),(R Z6877 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u106 Z2978 106),(R Z4476 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4548 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R Z5697 u27 27),Z1154,Z1154⟩,⟨Z2237,Z6975,Z2237,Z2237⟩,(R u124 Z3030 124)⟩,⟨⟨(R u72 Z286 72),(R Z5128 u27 27),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1487 93),Z6002,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7369 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3305⟩,⟨⟨Z554,(R Z5267 u32 32),Z554,Z554⟩,⟨Z1754,(R Z6418 u104 104),Z1754,Z1754⟩,⟨(R u49 Z2586 49),Z7598,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3733⟩,⟨⟨Z927,(R Z5536 u32 32),Z927,Z927⟩,⟨Z1940,(R Z6756 u104 104),Z1940,Z1940⟩,(R u103 Z2816 103),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R Z5724 u32 32),Z1200,Z1200⟩,⟨(R u124 Z2276 124),(R Z7087 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z5155,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1510 29),Z6050,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2474 80),Z7495,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3337⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5422,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u103 Z1809 103),Z6472,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,Z7653,Z2628,Z2628⟩,Z3794⟩,⟨⟨(R u20 Z990 20),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6805 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2870,Z4248⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4720 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R Z5785 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2321 109),Z7181,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z5216,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1581 93),Z6130,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z7529,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3467⟩,⟨⟨(R u80 Z708 80),(R (R Z5460 u32 32) u56 56),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1831,Z6554,Z1831,Z1831⟩,⟨Z2743,(R Z7742 u104 104),Z2743,Z2743⟩,Z3854⟩,⟨⟨(R u28 (R u20 Z1006 20) 28),(R (R Z5621 u26 26) u56 56),(R u28 (R u20 Z1006 20) 28),(R u28 (R u20 Z1006 20) 28)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6847 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u49 Z2908 49),(R (R Z4422 u26 26) u27 27)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5097,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1359 u92 92),Z5958,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2358 109),Z7308,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3260⟩,⟨⟨Z459,(R (R Z5243 u26 26) u56 56),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6364,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z7552,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5512 u26 26),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1860,(R Z6608 u104 104),Z1860,Z1860⟩,⟨Z2776,(R Z7803 u104 104),Z2776,Z2776⟩,Z4123⟩,⟨⟨Z1119,(R (R (R Z5659 u27 27) u32 32) u56 56),Z1119,Z1119⟩,⟨(R u106 Z2185 106),Z6903,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u124 (R u106 Z2984 106) 124),(R (R Z4500 u27 27) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4565,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,(R (R Z5703 u27 27) u56 56),Z1164,Z1164⟩,⟨Z2241,(R Z7011 u104 104),Z2241,Z2241⟩,(R u124 Z3034 124)⟩,⟨⟨Z290,(R Z5136 u27 27),Z290,Z290⟩,⟨(R u93 Z1491 93),Z6010,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z7377,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3314⟩,⟨⟨Z558,Z5276,Z558,Z558⟩,⟨Z1761,Z6430,Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R Z7608 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3756⟩,⟨⟨(R Z933 u84 84),Z5542,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1969,Z6769,Z1969,Z1969⟩,Z2820,Z4188⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1230 72),(R (R Z5743 u32 32) u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u124 Z2285 124),Z7093,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5164,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1530 93),Z6062,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R Z7500 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3384⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5432 u26 26) u32 32),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1819,(R Z6490 u64 64),Z1819,Z1819⟩,⟨(R u124 Z2662 124),(R Z7662 u104 104),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3813⟩,⟨⟨(R u28 (R u20 Z994 20) 28),(R (R Z5598 u26 26) u32 32),(R u28 (R u20 Z994 20) 28),(R u28 (R u20 Z994 20) 28)⟩,⟨(R u103 Z2029 103),Z6811,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2877,(R Z4325 u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5059,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),(R Z5807 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2325 109),(R Z7207 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3195⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z5223 u27 27),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1591 93),(R Z6168 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z7533,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨(R Z746 u16 16),Z5471,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1835,(R Z6570 u104 104),Z1835,Z1835⟩,⟨(R Z2757 u56 56),Z7749,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3868⟩,⟨⟨(R u29 Z1044 29),(R (R Z5639 u26 26) u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2128 109),(R Z6855 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2939 113),(R Z4447 u26 26)⟩⟩,⟨⟨⟨Z247,Z5105,Z247,Z247⟩,⟨(R Z1408 u92 92),Z5974,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7314,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3292⟩,⟨⟨(R u106 Z495 106),(R Z5249 u27 27),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6377,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7560 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3647⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5519 u26 26),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1867 u104 104),(R (R Z6626 u64 64) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2780,(R Z7822 u64 64),Z2780,Z2780⟩,(R Z4143 u27 27)⟩,⟨⟨Z1133,(R Z5667 u27 27),Z1133,Z1133⟩,⟨Z2189,Z6946,Z2189,Z2189⟩,(R u124 (R u106 Z2988 106) 124),(R Z4516 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4575 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1187,(R Z5712 u32 32),Z1187,Z1187⟩,⟨(R u12 Z2251 12),Z7054,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3041⟩,⟨⟨Z314,(R Z5142 u32 32),Z314,Z314⟩,⟨(R u93 Z1495 93),Z6018,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z7394 u64 64),Z2435,Z2435⟩,Z3320⟩,⟨⟨(R Z562 u76 76),(R Z5299 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1788 u39 39),(R Z6448 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),(R Z7622 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3762⟩,⟨⟨(R Z962 u27 27),Z5550,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1975,Z6773,Z1975,Z1975⟩,(R u103 Z2827 103),(R Z4212 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u72 Z1237 72),(R (R Z5749 u32 32) u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2313 109),(R Z7110 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u103 Z344 103),(R Z5183 u56 56),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1534 93),Z6078,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2500 49),Z7505,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5441 u26 26),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1823,(R Z6538 u104 104),Z1823,Z1823⟩,⟨(R u49 Z2682 49),Z7668,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3823⟩,⟨⟨(R u28 (R u20 Z998 20) 28),(R (R (R Z5604 u26 26) u32 32) u56 56),(R u28 (R u20 Z998 20) 28),(R u28 (R u20 Z998 20) 28)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6821 u104 104),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R Z2887 u104 104),Z4336⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5063,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1350,(R Z5858 u56 56),Z1350,Z1350⟩,⟨(R u45 Z2331 45),Z7231,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3207⟩,⟨⟨(R u1 Z414 1),(R Z5231 u56 56),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1595 93),Z6274,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,(R Z7540 u104 104),Z2522,Z2522⟩,Z3591⟩,⟨⟨(R u80 Z757 80),Z5497,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1846,Z6580,Z1846,Z1846⟩,⟨Z2768,(R Z7771 u104 104),Z2768,Z2768⟩,Z3877⟩,⟨⟨(R u93 Z1082 93),(R Z5646 u26 26),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2172 106),Z6863,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R (R (R Z2970 u26 26) u42 42) u60 60),(R Z4467 u26 26)⟩⟩,⟨⟨⟨Z267,Z5114,Z267,Z267⟩,⟨Z1412,Z5982,Z1412,Z1412⟩,⟨Z2382,(R Z7331 u64 64),Z2382,Z2382⟩,(R u124 Z3296 124)⟩,⟨⟨(R u106 Z505 106),(R Z5256 u27 27),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1734 u42 42),Z6382,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2556 113),Z7571,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3690⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5523 u27 27),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1905 109),Z6656,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2784,Z4151⟩,⟨⟨Z1142,(R Z5674 u27 27),Z1142,Z1142⟩,⟨Z2206,(R Z6951 u104 104),Z2206,Z2206⟩,(R u106 Z2992 106),(R Z4529 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4539 u32 32) u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1147,(R Z5693 u27 27),Z1147,Z1147⟩,⟨Z2230,(R Z6970 u64 64),Z2230,Z2230⟩,(R u124 Z3026 124)⟩,⟨⟨Z282,(R Z5125 u26 26),Z282,Z282⟩,⟨(R u93 Z1484 93),Z5996,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R Z7361 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u12 Z519 12),(R Z5263 u32 32),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1751,Z6410,Z1751,Z1751⟩,⟨(R u49 Z2576 49),Z7590,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3724⟩,⟨⟨Z883,(R Z5531 u27 27),Z883,Z883⟩,⟨Z1934,Z6748,Z1934,Z1934⟩,Z2805,Z4171⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4600,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,(R Z5720 u32 32),Z1197,Z1197⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7083,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3051⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5148,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1500,Z6032,Z1500,Z1500⟩,⟨(R (R Z2461 u16 16) u64 64),Z7492,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3328⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5309 u56 56),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1799,(R Z6464 u104 104),Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z7645,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3771⟩,⟨⟨(R Z985 u84 84),(R Z5582 u56 56),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z2022 103),(R Z6798 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2835,Z4235⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4715 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1249 u84 84),(R Z5775 u56 56),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2318 109),(R (R Z7151 u64 64) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u72 Z382 72),(R Z5210 u27 27),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1568 29),Z6116,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R Z7523 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩,⟨⟨(R Z692 u16 16),(R Z5455 u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1828,Z6548,Z1828,Z1828⟩,⟨Z2731,Z7735,Z2731,Z2731⟩,Z3847⟩,⟨⟨(R u28 (R u20 Z1003 20) 28),(R Z5612 u26 26),(R u28 (R u20 Z1003 20) 28),(R u28 (R u20 Z1003 20) 28)⟩,⟨(R u45 Z2096 45),(R Z6840 u104 104),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R Z2892 u104 104),(R Z4380 u32 32)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5072,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1356 u92 92),(R Z5871 u56 56),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2339 45),Z7272,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3242⟩,⟨⟨(R u65 Z446 65),(R Z5238 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1659,Z6354,Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z7546,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5509 u26 26) u27 27),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1854,(R Z6602 u104 104),Z1854,Z1854⟩,⟨Z2773,(R Z7798 u104 104),Z2773,Z2773⟩,Z3882⟩,⟨⟨Z1108,(R (R Z5654 u27 27) u32 32),Z1108,Z1108⟩,⟨(R u106 Z2181 106),(R Z6880 u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z2979,(R Z4479 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4551 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,(R (R Z5698 u27 27) u56 56),Z1155,Z1155⟩,⟨Z2238,Z6994,Z2238,Z2238⟩,(R u124 Z3031 124)⟩,⟨⟨(R u72 Z287 72),(R Z5132 u27 27),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1488 93),Z6004,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z7370 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u124 Z3307 124)⟩,⟨⟨Z555,Z5268,Z555,Z555⟩,⟨(R u106 Z1755 106),(R Z6420 u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2587 49),(R Z7605 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3735⟩,⟨⟨(R Z930 u84 84),(R (R Z5538 u32 32) u56 56),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1943,Z6757,Z1943,Z1943⟩,Z2817,Z4183⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1201,(R (R Z5739 u32 32) u56 56),Z1201,Z1201⟩,⟨(R u106 Z2279 106),Z7088,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u72 Z332 72),Z5156,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1527 93),Z6052,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2477 80),Z7496,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3341⟩,⟨⟨(R u12 Z580 12),(R Z5427 u56 56),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u103 Z1810 103),Z6474,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7655,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3795⟩,⟨⟨(R u28 (R u20 Z991 20) 28),(R (R Z5589 u26 26) u27 27),(R u28 (R u20 Z991 20) 28),(R u28 (R u20 Z991 20) 28)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6806,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2871,Z4251⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4731,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z5788,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2322 109),Z7202,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5218 u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1582 93),Z6132,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R Z7530 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨(R u80 Z709 80),(R Z5462 u32 32),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1832,(R Z6566 u64 64),Z1832,Z1832⟩,⟨Z2751,(R Z7743 u104 104),Z2751,Z2751⟩,Z3855⟩,⟨⟨(R u28 (R u20 Z1007 20) 28),(R Z5623 u26 26),(R u28 (R u20 Z1007 20) 28),(R u28 (R u20 Z1007 20) 28)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6848 u104 104),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u113 Z2921 113),(R (R Z4426 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5098 u56 56),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1400,Z5960,Z1400,Z1400⟩,⟨(R u109 Z2359 109),Z7310,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3261⟩,⟨⟨(R u12 Z460 12),(R Z5245 u26 26),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6366,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z7553,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3642⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5515 u26 26),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1864,(R Z6610 u104 104),Z1864,Z1864⟩,⟨Z2777,(R (R Z7807 u64 64) u104 104),Z2777,Z2777⟩,Z4124⟩,⟨⟨Z1128,(R (R Z5661 u27 27) u32 32),Z1128,Z1128⟩,⟨(R u106 Z2186 106),Z6918,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u124 Z2985 124),(R Z4507 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4567,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R (R Z5704 u27 27) u56 56),Z1167,Z1167⟩,⟨Z2242,(R (R Z7015 u64 64) u104 104),Z2242,Z2242⟩,(R u124 Z3035 124)⟩,⟨⟨Z291,(R Z5137 u27 27),Z291,Z291⟩,⟨(R u93 Z1492 93),Z6012,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7378,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3317⟩,⟨⟨(R Z559 u76 76),(R Z5281 u56 56),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1765,Z6432,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3758⟩,⟨⟨Z934,Z5545,Z934,Z934⟩,⟨(R Z1971 u104 104),Z6770,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u103 Z2821 103),Z4196⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4679 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1231,(R Z5745 u32 32),Z1231,Z1231⟩,⟨(R u45 Z2297 45),(R Z7094 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z5179 u56 56),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1531 93),Z6064,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z7502,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3385⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5434 u26 26),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1820,(R Z6492 u64 64),Z1820,Z1820⟩,⟨(R u124 Z2665 124),(R Z7663 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3816⟩,⟨⟨(R u20 Z995 20),(R (R Z5599 u26 26) u32 32),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2041,Z6812,Z2041,Z2041⟩,Z2879,(R Z4328 u32 32)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5060 u26 26),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),(R Z5812 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2326 109),Z7208,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3199⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z5224 u32 32),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1592 93),Z6186,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z7534,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3531⟩,⟨⟨(R Z747 u16 16),Z5472,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1836,(R Z6572 u104 104),Z1836,Z1836⟩,⟨Z2762,(R Z7753 u64 64),Z2762,Z2762⟩,Z3873⟩,⟨⟨(R u93 Z1070 93),(R Z5641 u26 26),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z2164 106),(R Z6856 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2942,(R Z4451 u26 26)⟩⟩,⟨⟨⟨Z256,Z5109,Z256,Z256⟩,⟨(R Z1409 u92 92),Z5976,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2363 109),(R Z7319 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3293⟩,⟨⟨Z502,(R Z5252 u27 27),Z502,Z502⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6378,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7563 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5520 u26 26),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1869 u104 104),(R (R Z6628 u64 64) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2781,(R Z7826 u64 64),Z2781,Z2781⟩,(R Z4147 u32 32)⟩,⟨⟨Z1134,(R (R Z5668 u27 27) u56 56),Z1134,Z1134⟩,⟨Z2197,Z6947,Z2197,Z2197⟩,(R u106 Z2989 106),(R Z4517 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4576 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1192,(R (R Z5713 u32 32) u56 56),Z1192,Z1192⟩,⟨(R u12 Z2260 12),Z7055,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3042⟩,⟨⟨(R Z321 u8 8),(R Z5143 u32 32),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1496 93),Z6020,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),(R Z7396 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3323⟩,⟨⟨(R Z563 u76 76),Z5301,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1789,Z6454,Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R Z7626 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩,⟨⟨Z979,(R Z5555 u56 56),Z979,Z979⟩,⟨(R Z1976 u104 104),Z6774,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u103 Z2829 103),Z4215⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4695 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u72 Z1241 72),(R Z5752 u32 32),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2314 109),(R Z7117 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨(R u103 Z345 103),(R Z5188 u56 56),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1535 93),Z6080,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),Z7506,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5442 u26 26),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1824,(R Z6540 u104 104),Z1824,Z1824⟩,⟨(R u113 Z2708 113),Z7669,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩,⟨⟨(R u20 Z999 20),(R (R Z5606 u26 26) u32 32),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6822,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,Z2888,(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5064,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1352,(R Z5859 u56 56),Z1352,Z1352⟩,⟨(R u45 Z2332 45),(R Z7249 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3208⟩,⟨⟨(R u1 Z415 1),Z5233,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u80 Z1642 80),(R Z6290 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2523 49),(R Z7541 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩,⟨⟨Z776,Z5498,Z776,Z776⟩,⟨Z1847,Z6584,Z1847,Z1847⟩,⟨Z2769,(R (R Z7775 u64 64) u104 104),Z2769,Z2769⟩,Z3878⟩,⟨⟨(R u93 Z1083 93),(R (R Z5648 u26 26) u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z2176 106),Z6864,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u124 Z2973 124),(R (R Z4470 u27 27) u32 32)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5116 u26 26) u32 32),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1468 29),Z5984,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z7336,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z506 u76 76),(R Z5257 u27 27),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1735,Z6386,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7572,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5526 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),Z6658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2785,Z4152⟩,⟨⟨Z1143,(R Z5675 u27 27),Z1143,Z1143⟩,⟨Z2209,Z6952,Z2209,Z2209⟩,Z2999,(R Z4531 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23312 ok23312)
