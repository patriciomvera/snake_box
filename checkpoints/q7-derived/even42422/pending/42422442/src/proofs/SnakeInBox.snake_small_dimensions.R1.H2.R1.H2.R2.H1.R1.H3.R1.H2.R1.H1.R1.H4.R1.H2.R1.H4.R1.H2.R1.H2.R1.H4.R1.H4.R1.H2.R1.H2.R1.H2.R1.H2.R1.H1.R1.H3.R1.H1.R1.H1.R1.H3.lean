import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 125355869642884) (lf 131955757547606) (lf 125355869642884) (lf 125355869642884)) (node (lf 1153027620096901296) (lf 8707655911099364409352) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 59930564993069)) (node (node (lf 684626317392527492) (lf 6346382602065745772560) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318524477583) (lf 9371810776238875213870) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663119) (lf 8560117990604973473806) (lf 1663119) (lf 1663119)) (lf 141303419314353)) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 140746883817484) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 17181098006) (lf 761931) (lf 761931)) (lf 2072827)) (node (node (lf 1677910025) (lf 9372080982320913285148) (lf 1677910025) (lf 1677910025)) (node (lf 1548459) (lf 1130522265537675312) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 8560262128882793775160) (lf 1925349) (lf 1925349)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 14430052487) (lf 135249057988616) (lf 14430052487) (lf 14430052487)) (lf 132507057627309)) (node (node (lf 42333143965709) (lf 95667175669776) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446959) (lf 9371954895824997842998) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544200349672228290580) (lf 9076897040647423164430) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 1024117)) (node (node (lf 12013723795) (lf 7084369463003828371480) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1130493676355878932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826971) (lf 135250937036836) (lf 1826971) (lf 1826971)) (lf 9445872513900345000124)) (node (node (lf 101715094462613) (lf 105564659515436) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 14496784472) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 135253084520516) (lf 16443580645) (lf 16443580645)) (lf 3260709))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 131953610063926) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012041) (lf 96766418878476) (lf 15638012041) (lf 15638012041)) (lf 13503584176538450182190)) (node (node (lf 112710479093893) (lf 9297933711458680799248) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607889) (lf 9372081019704308629600) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134423) (lf 107762072190996) (lf 14430134423) (lf 14430134423)) (lf 7986798647)) (node (node (lf 99516339658901) (lf 138548935098396) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 1098963531296833558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 101166881374256) (lf 6241755165) (lf 6241755165)) (lf 141304359002353)) (node (node (lf 1286299) (lf 139649654702126) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 140751984590875) (lf 12684992669) (lf 12684992669)) (node (lf 7986798631) (lf 129757942218856) (lf 7986798631) (lf 7986798631)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 8855220876281263800364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 8560262104693537964044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856946225)) (node (node (lf 96216999387271) (lf 9371810759746200797200) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 140747891343368) (lf 1482805) (lf 1482805)) (node (lf 729161) (lf 91269531746326) (lf 729161) (lf 729161)) (lf 7986913385)) (node (node (lf 100615582834823) (lf 7379508363183486566428) (lf 100615582834823) (lf 100615582834823)) (node (lf 105565532897460) (lf 1130537657895387172) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827031) (lf 8560262124484747264048) (lf 1827031) (lf 1827031)) (lf 3187075)) (node (node (lf 4362313745) (lf 109964048269376) (lf 4362313745) (lf 4362313745)) (node (lf 1144019871287656622) (lf 5534689829625983565832) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 132506789388489) (lf 9003074076237361938520) (lf 132506789388489) (lf 132506789388489)) (lf 3473729)))) (node (node (node (node (lf 155655) (lf 3490135) (lf 155655) (lf 155655)) (node (lf 1324087980348203014) (lf 138553498501216) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11953940561512800755716) (lf 101164197019656) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 68726792233005)) (node (node (lf 900803498022609030) (lf 1179664) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403384938639) (lf 7527136372163099492404) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 9002893891570336563214) (lf 16040845455) (lf 16040845455)) (lf 1153054011731804336)) (node (node (lf 97316510998665) (lf 131951596797976) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 747682759824424974) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 9076897045045469675542) (lf 680011) (lf 680011)) (lf 2072701)) (node (node (lf 48929945346057) (lf 1490998) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 12348489755) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 9076770962947600744504) (lf 1990891) (lf 1990891)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 126458200129670) (lf 9003056017858387312648) (lf 126458200129670) (lf 126458200129670)) (lf 9298240007368016167116)) (node (node (lf 86321394720907) (lf 112159850332176) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695672337) (lf 9298077853035035983936) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 8707538824106122330132) (lf 1761367) (lf 1761367)) (lf 139104664576181)) (node (node (lf 1220629) (lf 9298023787849274884120) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 882790749048438804) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056395) (lf 96768163708966) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118)) (node (node (lf 119309428007063) (lf 131952938975276) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 15838961772) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 9076770969544670511172) (lf 15906676933) (lf 15906676933)) (lf 3211559))) (node (node (node (lf 1543626759) (lf 3506553) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 117660629778496) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 101164465455116) (lf 1663051) (lf 1663051)) (lf 16175194343)) (node (node (lf 7526974222789667537028) (lf 9297942718657935556624) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8855301943827497320592) (lf 698139315229851656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1777753) (lf 129752305074196) (lf 1777753) (lf 1777753)) (lf 140204310421687)) (node (node (lf 810733705035423890) (lf 100066027552796) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1515577) (lf 1130494776941264932) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 9076626843361478115376) (lf 15101304989) (lf 15101304989)) (lf 141304358904001)) (node (node (lf 1946329101) (lf 112162266251316) (lf 1946329101) (lf 1946329101)) (node (lf 4362592311) (lf 1108016360619688046) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 17181769832) (lf 15638257831) (lf 15638257831)) (lf 3424565))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 9297969755648862617644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 9003056020057410568204) (lf 130305886871693) (lf 130305886871693)) (lf 1657386792662171696)) (node (node (lf 11745222791) (lf 9371864802941729341456) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 738675560435449868) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288921) (lf 9076590800270807924758) (lf 6510288921) (lf 6510288921)) (lf 7986815033)) (node (node (lf 118209782145159) (lf 9371765730346996776988) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532881048) (lf 882796796832153638) (lf 105565532881048) (lf 105565532881048)) (node (lf 1585320401457348696) (lf 1153040263674527792) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935)) (node (node (lf 6509764625) (lf 131954281152576) (lf 6509764625) (lf 6509764625)) (node (lf 106115691389105) (lf 8707529810309797806088) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108541542600) (lf 9003074085033454960744) (lf 128108541542600) (lf 128108541542600)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 139654889193596) (lf 100617059360903) (lf 100617059360903)) (node (lf 112163609419908) (lf 107761266884616) (lf 112163609419908) (lf 112163609419908)) (lf 132507057873069)) (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 9371864822732938641460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 130851414065166) (lf 16309215443) (lf 16309215443)) (lf 16577896691)) (node (node (lf 96766755192972) (lf 100065759117336) (lf 96766755192972) (lf 96766755192972)) (node (lf 9002839869819446395028) (lf 16845488142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 9002803831672416895012) (lf 1827037) (lf 1827037)) (lf 14020088513050138345532)) (node (node (lf 5972893717) (lf 1753174) (lf 5972893717) (lf 5972893717)) (node (lf 1466523) (lf 1130537659237564472) (lf 1466523) (lf 1466523)) (node (lf 7852597349) (lf 9003074058645175894072) (lf 7852597349) (lf 7852597349)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 138550143057966) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 1153055654153191432) (lf 57729259970569) (lf 57729259970569)) (lf 9298226494919463764140)) (node (node (lf 112710479093899) (lf 138548129792016) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524526737) (lf 9298239982621621616704) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564384979) (lf 96766955749396) (lf 14564384979) (lf 14564384979)) (lf 138554908754100)) (node (node (lf 3556974613) (lf 98966515908636) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669463) (lf 1130537656821645332) (lf 135802102669463) (lf 135802102669463)) (node (lf 794717) (lf 9002893904764476096550) (lf 794717) (lf 794717)) (lf 141304358953199)) (node (node (lf 119309428007049) (lf 100067235512366) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107741) (lf 16375832692) (lf 8389107741) (lf 8389107741)) (node (lf 15369543845) (lf 9003083072441500418116) (lf 15369543845) (lf 15369543845)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 139650862661696) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 9002839847275296391180) (lf 1663115) (lf 1663115)) (lf 17114718443)) (node (node (lf 7527046286980976582788) (lf 7527082309176361648144) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3691421747) (lf 882790748243132424) (lf 3691421747) (lf 3691421747)) (node (lf 5973401625) (lf 17181081620) (lf 5973401625) (lf 5973401625)) (lf 140204310192311)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 1130511269615927332) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232406172) (lf 9002893910262034235440) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 141304224555201)) (node (node (lf 846763051944411276) (lf 138550545711156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 140753998405750) (lf 8523341879) (lf 8523341879)) (node (lf 2023655) (lf 17181802604) (lf 2023655) (lf 2023655)) (lf 3359035))) (node (node (node (lf 9740205143287027277828) (lf 83572547584016) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026184060943) (lf 9298077842039919706156) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629901) (lf 1153055654421626892) (lf 130306960629901) (lf 130306960629901)) (lf 141303419363565)) (node (node (lf 1140973581) (lf 85772107743256) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 882790748511567884) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622395033) (lf 9076626829067826954262) (lf 123709622395033) (lf 123709622395033)) (lf 7852466233)) (node (node (lf 7896026202252887867526) (lf 8855301932278463594524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499739) (lf 1130533259983028262) (lf 499739) (lf 499739)) (node (lf 123709958095064) (lf 9076897059339120836656) (lf 123709958095064) (lf 123709958095064)) (lf 3514795)) (node (node (lf 1351717) (lf 131954818023496) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 8559964864919107715080) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 9076897093423981297774) (lf 7449976939) (lf 7449976939)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 126456052375686) (lf 105564659515436) (lf 126456052375686) (lf 126456052375686)) (node (lf 1761481) (lf 127552476479496) (lf 1761481) (lf 1761481)) (lf 132507057823949)) (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 7896071254737473241142) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852466245) (lf 9002983963562884136974) (lf 7852466245) (lf 7852466245)) (lf 16577880243)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 1098963530759962638) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810587) (lf 127554355527716) (lf 1810587) (lf 1810587)) (lf 141304224719037)) (node (node (lf 5972893705) (lf 2080894) (lf 5972893705) (lf 5972893705)) (node (lf 2056347) (lf 1071964473856475204) (lf 2056347) (lf 2056347)) (node (lf 7315693605) (lf 118760409858116) (lf 7315693605) (lf 7315693605)) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 131953475846196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638012101) (lf 8707538819708075819020) (lf 15638012101) (lf 15638012101)) (lf 69826572574767)) (node (node (lf 95118293082253) (lf 7084324422609508073488) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849681) (lf 9372081008709192351820) (lf 132503030849681) (lf 132503030849681)) (node (lf 16577667287) (lf 7969822183543728963604) (lf 16577667287) (lf 16577667287)) (lf 8523800691)) (node (node (lf 86321931657363) (lf 112160655638556) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322663) (lf 10403102742) (lf 135802505322663) (lf 135802505322663)) (node (lf 761933) (lf 9002983976757023670310) (lf 761933) (lf 761933)) (lf 9445881521099734106334)) (node (node (lf 972878684850667656) (lf 117659421818926) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980123837) (lf 2097307) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 130856380121176) (lf 7986815079) (lf 7986815079)) (lf 3506477))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 131955757547606) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601153092) (lf 129751768203276) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 17114718383)) (node (node (lf 9961448974183116652550) (lf 9371765723749927010320) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 1098963530357309448) (lf 12282388627) (lf 12282388627)) (node (lf 5973401625) (lf 1153051256911921172) (lf 5973401625) (lf 5973401625)) (lf 1144050111280234678)) (node (node (lf 84023517546404981246148614) (lf 9371720694350722990108) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 1062939682415673380) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523604055) (lf 130853695766576) (lf 8523604055) (lf 8523604055)) (lf 1157564759124213952)) (node (node (lf 8117414155484147122316) (lf 117659958689846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 78074452492296) (lf 17114341567) (lf 17114341567)) (node (lf 7047274569) (lf 17181884534) (lf 7047274569) (lf 7047274569)) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 7084234350616960499728) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318524510375) (lf 9372080991117006307372) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472097464460) (lf 7969786151448175050766) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141303419363505)) (node (node (lf 3288473615) (lf 94568200896536) (lf 3288473615) (lf 3288473615)) (node (lf 134702322573461) (lf 1062934733606715404) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311374549144) (lf 127553416003606) (lf 119311374549144) (lf 119311374549144)) (lf 1693418338057388088)) (node (node (lf 1677910037) (lf 9298077833243826683932) (lf 1677910037) (lf 1677910037)) (node (lf 417835) (lf 882802294390292528) (lf 417835) (lf 417835)) (node (lf 140752589652184) (lf 129754720993336) (lf 140752589652184) (lf 140752589652184)) (lf 3260681)) (node (node (lf 125906229502117) (lf 123158993305676) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545776) (lf 90169080578056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15772246187) (lf 3391829))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 125356406513796) (lf 138552827412566) (lf 125356406513796) (lf 125356406513796)) (node (lf 1613893) (lf 9002803816279254106120) (lf 1613893) (lf 1613893)) (lf 68727060930637)) (node (node (lf 7379382255801213173892) (lf 7084252365015470014480) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403519221927) (lf 9371954891426951331886) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040681615) (lf 9002839848374808018958) (lf 16040681615) (lf 16040681615)) (lf 1153054011731837160)) (node (node (lf 79724190736521) (lf 112160387203096) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 140747891376140) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 9076770944255903072278) (lf 761883) (lf 761883)) (lf 2089211)) (node (node (lf 3825410071) (lf 1409068) (lf 3825410071) (lf 3825410071)) (node (lf 1548443) (lf 1130537658700693552) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 8707836081472738623544) (lf 1990885) (lf 1990885)) (lf 3244303))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 131952938975276) (lf 11611234443) (lf 11611234443)) (node (lf 1892567) (lf 17180983304) (lf 1892567) (lf 1892567)) (lf 139104127590605)) (node (node (lf 42334217707533) (lf 100065222246416) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688721) (lf 9372026953419035902006) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308438262711205908) (lf 6789077440436839301140) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 8389566517)) (node (node (lf 14161207443) (lf 9371765728147973521432) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 747682760227078164) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 17181212708) (lf 1728715) (lf 1728715)) (lf 9445872513899808129212)) (node (node (lf 119307280507029) (lf 112161729380396) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575901) (lf 16846094424) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 17181474884) (lf 15638241477) (lf 15638241477)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292621) (lf 139650191573046) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 7969786150348663422988) (lf 128107668906181) (lf 128107668906181)) (lf 140203907735787)) (node (node (lf 112711552835717) (lf 9371720687753653223440) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 9372081028500401651824) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577716439) (lf 7969876226739257507860) (lf 16577716439) (lf 16577716439)) (lf 7986667575)) (node (node (lf 99516071190661) (lf 139648446742556) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 1130537656955863062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369885) (lf 7969822198936891752496) (lf 8389369885) (lf 8389369885)) (lf 141304359002337)) (node (node (lf 1269907) (lf 100067638165556) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 1108013062084804712) (lf 16980091053) (lf 16980091053)) (node (lf 16040927463) (lf 130857453863016) (lf 16040927463) (lf 16040927463)) (lf 3244337))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 7084360466799689891884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601103884) (lf 8707836057283482812428) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 62129856913457)) (node (node (lf 9731956871) (lf 8265060158517142978576) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 698136016963354636) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973286937) (lf 9076545764274534137878) (lf 5973286937) (lf 5973286937)) (lf 7986913369)) (node (node (lf 118207768879239) (lf 7527082315773431414812) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845495992472) (lf 1107975678689460260) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17114587351) (lf 8707836077074692112432) (lf 17114587351) (lf 17114587351)) (lf 3195139)) (node (node (lf 6509797393) (lf 112163071557696) (lf 6509797393) (lf 6509797393)) (node (lf 1581121) (lf 6789068426640514777096) (lf 1581121) (lf 1581121)) (node (lf 1080992019110461640) (lf 9076897081329353392216) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506497)))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 1324114368627269638) (lf 139653010145376) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125907840344261) (lf 7969822176946659196936) (lf 125907840344261) (lf 125907840344261)) (lf 110016382146554406048989228)) (node (node (lf 900803498022609028) (lf 94567664025616) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7010555477762724118670) (lf 8855301945472603127860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783528078) (lf 118756785979406) (lf 130856783528078) (lf 130856783528078)) (lf 1153054011597586608)) (node (node (lf 792713258540826760) (lf 138548666662936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 6936804533563976614036) (lf 792718756098211854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 679963) (lf 91270471270436) (lf 679963) (lf 679963)) (lf 14020088513050675347548)) (node (node (lf 48932092846103) (lf 1572928) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564827) (lf 16845832248) (lf 1564827) (lf 1564827)) (node (lf 133056612319460) (lf 9003056044246666379320) (lf 133056612319460) (lf 133056612319460)) (lf 3162391))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981860438154) (lf 109962840309806) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1646665) (lf 1153049057083326472) (lf 1646665) (lf 1646665)) (lf 9298240007368016167084)) (node (node (lf 95117487743115) (lf 117657408552976) (lf 95117487743115) (lf 95117487743115)) (node (lf 62126769446929) (lf 9371909865326282195008) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426915254295) (lf 9076473705580984451092) (lf 65426915254295) (lf 65426915254295)) (lf 139104664461493)) (node (node (lf 15944596496403) (lf 1277980) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802505339063) (lf 10403086356) (lf 135802505339063) (lf 135802505339063)) (node (lf 1663131) (lf 101166210285606) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 101715094446217) (lf 138550008840236) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 16846258284) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 1153040265016705092) (lf 15906676901) (lf 15906676901)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 7969822179145682452492) (lf 1679563) (lf 1679563)) (lf 17114734831)) (node (node (lf 7527046280383705464964) (lf 6715425569931664982032) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564880016) (lf 698140414741495816) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6510288983) (lf 130851816718356) (lf 6510288983) (lf 6510288983)) (lf 135805995245751)) (node (node (lf 810731505810817156) (lf 105563585773596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 828752501791981604) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 1153022671488221232) (lf 16980353229) (lf 16980353229)) (lf 141304358772929)) (node (node (lf 85837127663780156267462668) (lf 117659824472116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 140753461534830) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 130857722298476) (lf 16577847527) (lf 16577847527)) (lf 3506485))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 8855301941074556616748) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 9076842996352382992396) (lf 130306960629957) (lf 130306960629957)) (lf 1657386792662138928)) (node (node (lf 783705509597364358) (lf 8855446040869469945872) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987297813) (lf 747682759690207244) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 101165136543766) (lf 123709622509769) (lf 123709622509769)) (lf 7986683961)) (node (node (lf 819738705199775878) (lf 7527136358968959959068) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516157) (lf 11141341222) (lf 516157) (lf 516157)) (node (lf 141302345490649) (lf 9003056039848619868208) (lf 141302345490649) (lf 141302345490649)) (lf 3416479)) (node (node (lf 6510092313) (lf 138551351017536) (lf 6510092313) (lf 6510092313)) (node (lf 141300197744825) (lf 6789077433839769534472) (lf 141300197744825) (lf 141300197744825)) (node (lf 131957033582792) (lf 9076897090125446414440) (lf 131957033582792) (lf 131957033582792)) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 100067236438150) (lf 95669054717996) (lf 100067236438150) (lf 100067236438150)) (node (lf 1026932878649892996) (lf 7969876220142187741192) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 139104127639757)) (node (node (lf 11476770955) (lf 105562780467216) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 9298122882434240004148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 135249460641806) (lf 14430134419) (lf 14430134419)) (lf 16443662547)) (node (node (lf 96766755192968) (lf 105563317338136) (lf 96766755192968) (lf 96766755192968)) (node (lf 9002857884217955877012) (lf 972862741193359374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 101166076067876) (lf 1810643) (lf 1810643)) (lf 114852565098911132447113276)) (node (node (lf 31337759285257) (lf 1835104) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 13154607172) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 9076897063737167347768) (lf 7047258181) (lf 7047258181)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 100067638165556) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 78074720927756) (lf 57730333745161) (lf 57730333745161)) (lf 9298240007367613317292)) (node (node (lf 86321394720901) (lf 139647641436176) (lf 86321394720901) (lf 86321394720901)) (node (lf 132503030849709) (lf 9372081002112122585152) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748119) (lf 7969786154746709934100) (lf 119311441748119) (lf 119311441748119)) (lf 134706416615604)) (node (node (lf 29139004465157) (lf 100066027552796) (lf 29139004465157) (lf 29139004465157)) (node (lf 100617327796375) (lf 738675561106538518) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 118758396592166) (lf 6510321741) (lf 6510321741)) (lf 141304358953183)) (node (node (lf 828746454143238280) (lf 105564793733166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 16846323828) (lf 12953559221) (lf 12953559221)) (node (lf 9003074085041038983332) (lf 1153055658179723332) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391789))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 117661166649416) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 107761535320076) (lf 1679437) (lf 1679437)) (lf 16040943791)) (node (node (lf 1171471) (lf 8855247882485865283600) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 10402988040) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 9002983966861419020308) (lf 6510288983) (lf 6510288983)) (lf 135805189939383)) (node (node (lf 47832447000599) (lf 139648446742556) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543157) (lf 11007123492) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 118759067680816) (lf 1826911) (lf 1826911)) (lf 141303419248833)) (node (node (lf 990878240020267148) (lf 139650057355316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 76974940848136) (lf 8523341871) (lf 8523341871)) (node (lf 16577781927) (lf 135255903092846) (lf 16577781927) (lf 16577781927)) (lf 3391803))) (node (node (node (lf 84122371432583) (lf 6346364587667236257808) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049810471) (lf 9371864818334892130348) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464516) (lf 90169483231246) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192107185)) (node (node (lf 26939175854093) (lf 7084252369413516525592) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740181) (lf 10403020812) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687688) (lf 107762206408726) (lf 123159866687688) (lf 123159866687688)) (lf 7047159865)) (node (node (lf 963870386017198214) (lf 9298023790048298139676) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516147) (lf 1071947981182058534) (lf 516147) (lf 516147)) (node (lf 1153045214564942040) (lf 107764488110136) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567)) (node (node (lf 1315106069726666756) (lf 138551887888456) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 141300197728433) (lf 8707538817509052563464) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040960235) (lf 1153056760912593012) (lf 16040960235) (lf 16040960235)) (lf 3490125)))) (node (node (node (node (lf 80273610948740) (lf 3514795) (lf 80273610948740) (lf 80273610948740)) (node (lf 1035927981531652230) (lf 109962706092076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1892553) (lf 129751499767816) (lf 1892553) (lf 1892553)) (lf 132507057823917)) (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (node (lf 26941189365777) (lf 9371810780636921724982) (lf 26941189365777) (lf 26941189365777)) (node (lf 5973254165) (lf 9076770939857856561166) (lf 5973254165) (lf 5973254165)) (lf 16309182643)) (node (node (lf 10134659219) (lf 7084324427007554584600) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1107970730014720014) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 129753378816036) (lf 1827027) (lf 1827027)) (lf 141304224653501)) (node (node (lf 5973155865) (lf 95669054717996) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150015983770) (lf 1098986071620747332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564549) (lf 127556503011396) (lf 7852564549) (lf 7852564549)) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 138550545711156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490495625) (lf 90169349013516) (lf 13490495625) (lf 13490495625)) (lf 110621361578709332567834670)) (node (node (lf 112710479126669) (lf 7527046280379342618640) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 9371954913417183887446) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564384919) (lf 8560117993903508357140) (lf 14564384919) (lf 14564384919)) (lf 7986896951)) (node (node (lf 99516071190675) (lf 117658213859356) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 1130533258909286422) (lf 135801968320663) (lf 135801968320663)) (node (lf 1024093) (lf 1153040263003439142) (lf 1024093) (lf 1024093)) (lf 9445881521099733975230)) (node (node (lf 972878684850651272) (lf 123156980039726) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 2097403) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 134154915053656) (lf 7047274535) (lf 7047274535)) (lf 3522861))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 138553498501216) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249052438445024641036) (lf 134149814779916) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 9372026984762366017710)) (node (node (lf 1215997189231337478) (lf 8265006115321614434320) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 16308953267) (lf 1130537656016338952) (lf 16308953267) (lf 16308953267)) (node (lf 6510288969) (lf 1153055654958497812) (lf 6510288969) (lf 6510288969)) (lf 1112522164304265398)) (node (node (lf 10256777044238889312262) (lf 6715398554930970476572) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107974297) (lf 1130533259848810532) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 134152230699056) (lf 15101321431) (lf 15101321431)) (lf 1157564758318907584)) (node (node (lf 1946361873) (lf 131953610063926) (lf 1946361873) (lf 1946361873)) (node (lf 12819292335) (lf 7969633025762309292040) (lf 12819292335) (lf 12819292335)) (node (lf 7584161865) (lf 9003056061838852423768) (lf 7584161865) (lf 7584161865)) (lf 3375425))) (node (node (node (lf 110510650499205) (lf 7895891089861657165840) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318524510351) (lf 7084369475098456277038) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 9002803819577788989454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419347177)) (node (node (lf 1140957193) (lf 95667712540696) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447589) (lf 1071941932861472780) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866572952) (lf 129752439291926) (lf 123159866572952) (lf 123159866572952)) (lf 1693417238545760312)) (node (node (lf 13745439023113) (lf 9371864809538799108124) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 1130511270421233712) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 876645) (lf 130854232637496) (lf 876645) (lf 876645)) (lf 3293449)) (node (node (lf 125906229436549) (lf 131955086458956) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 91268592222216) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9224444023324234301610) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 1026919682631049348) (lf 139652339056726) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5167980613) (lf 9076590792574226530312) (lf 5167980613) (lf 5167980613)) (lf 68727060930605)) (node (node (lf 900799099506311300) (lf 9297861653864642740240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971431) (lf 7084369478396991160372) (lf 131403384971431) (lf 131403384971431)) (node (lf 1826959) (lf 9076626824669780443150) (lf 1826959) (lf 1826959)) (lf 1085498367919587504)) (node (node (lf 97316511015053) (lf 117657945423896) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702591025301) (lf 140746884603916) (lf 134702591025301) (lf 134702591025301)) (node (lf 778323) (lf 1153040261929697302) (lf 778323) (lf 778323)) (lf 2056435)) (node (node (lf 5972893719) (lf 1425454) (lf 5972893719) (lf 5972893719)) (node (lf 2056381) (lf 882806692436803640) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 8781623057767711047736) (lf 1925351) (lf 1925351)) (lf 3260687))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 138550008840236) (lf 15772000427) (lf 15772000427)) (node (lf 1761415) (lf 9076770936559321677832) (lf 1761415) (lf 1761415)) (lf 139104127590573)) (node (node (lf 42334217805837) (lf 105562780467216) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605713) (lf 9372080996614564446262) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308436063285182484) (lf 82473304375316) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 958517)) (node (node (lf 14161436819) (lf 7527136356769936703512) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 828747553519894548) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 8707836070477622345764) (lf 2056403) (lf 2056403)) (lf 9335178535360133824700)) (node (node (lf 101715094462601) (lf 117659287601196) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389140541) (lf 15570526312) (lf 8389140541) (lf 8389140541)) (node (lf 15638241445) (lf 8560262135479863541828) (lf 15638241445) (lf 15638241445)) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3424633) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577771) (lf 109964048269376) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 8707655913298387664908) (lf 119310502109321) (lf 119310502109321)) (lf 16175194347)) (node (node (lf 112711552966797) (lf 7084333429808762830864) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564880044) (lf 698134917183275016) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16577650839) (lf 118757188632596) (lf 16577650839) (lf 16577650839)) (lf 69826975031351)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 1130538756467507222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 8560118009296671146032) (lf 15101305037) (lf 15101305037)) (lf 141304359002305)) (node (node (lf 1269899) (lf 105565196386356) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 1130534364192292972) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 134155988795496) (lf 16577798375) (lf 16577798375)) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488486540) (lf 7527082324569524437036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 9002983962463372509196) (lf 130305886871749) (lf 130305886871749)) (lf 62129722695729)) (node (node (lf 11745239183) (lf 8855355968876922372112) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 698139315498287116) (lf 31339638464533) (lf 31339638464533)) (node (lf 729113) (lf 96767089967126) (lf 729113) (lf 729113)) (lf 7986913337)) (node (node (lf 118209782161559) (lf 9297969746852769595420) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717040857240) (lf 1130538757407031332) (lf 101717040857240) (lf 101717040857240)) (node (lf 2089183) (lf 9002983982254581809200) (lf 2089183) (lf 2089183)) (lf 3219847)) (node (node (lf 6510092317) (lf 117660629778496) (lf 6510092317) (lf 6510092317)) (node (lf 4362543153) (lf 81372987424776) (lf 4362543153) (lf 4362543153)) (node (lf 131957033582820) (lf 1153055659521900632) (lf 131957033582820) (lf 131957033582820)) (lf 3522881)))) (node (node (node (node (lf 1161938600137375748) (lf 3440987) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324114369164140550) (lf 138554572243056) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 112713432342661) (lf 8560117987306438590472) (lf 112713432342661) (lf 112713432342661)) (lf 139104396091627)) (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 9298023803242437673012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 127552879132686) (lf 1728595) (lf 1728595)) (lf 1990771)) (node (node (lf 79724123619464) (lf 139648178307096) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 882790748645785614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 614427) (lf 96768029491236) (lf 614427) (lf 614427)) (lf 14020088513050675347516)) (node (node (lf 1677893641) (lf 1638472) (lf 1677893641) (lf 1677893641)) (node (lf 2056383) (lf 1130522266074546232) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 9076843020541638803512) (lf 1876069) (lf 1876069)) (lf 3211543))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 1153051256106614792) (lf 57730333745221) (lf 57730333745221)) (lf 8855504637150434525356)) (node (node (lf 112709673787531) (lf 123154966773776) (lf 112709673787531) (lf 112709673787531)) (node (lf 11216124826914795126800) (lf 9298167925027583557696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856315822162) (lf 90169885884436) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 138554908754148)) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 972862741596012564) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956932425629850) (lf 7969822193439333613606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544365527102)) (node (node (lf 119307280490633) (lf 139649520484396) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 15973179502) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 1153049061109858372) (lf 16443547845) (lf 16443547845)) (lf 3260711))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511141) (lf 131954281152576) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 8560117989505461846028) (lf 13758980235) (lf 13758980235)) (lf 140203907735727)) (node (node (lf 7527046286980976582794) (lf 7084360451406527102992) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080969475564863632) (lf 738675560167014408) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973401673) (lf 134150351650836) (lf 5973401673) (lf 5973401673)) (lf 140204310323415)) (node (node (lf 810733704834072708) (lf 112160655638556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 1130504672546062372) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 107763951239216) (lf 14832738461) (lf 14832738461)) (lf 141304224686305)) (node (node (lf 103914386137229) (lf 123157382692916) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 1108019659154571380) (lf 8523358271) (lf 8523358271)) (node (lf 1958119) (lf 134156257230956) (lf 1958119) (lf 1958119)) (lf 3522869))) (node (node (node (lf 9740205143286557491204) (lf 5756068777307456864272) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 9298023798844391161900) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1153051256375050252) (lf 121509793800333) (lf 121509793800333)) (lf 1657386792527921200)) (node (node (lf 1187857) (lf 9371954874934276915216) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 792718755963994124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509721) (lf 7969822184643240591382) (lf 123709622509721) (lf 123709622509721)) (lf 7852597337)) (node (node (lf 963853893275631750) (lf 7896071240443822080028) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499763) (lf 16845684774) (lf 499763) (lf 499763)) (node (lf 141302345474265) (lf 9076843016143592292400) (lf 141302345474265) (lf 141302345474265)) (lf 3449251)) (node (node (lf 6510092305) (lf 139650862661696) (lf 6510092305) (lf 6510092305)) (node (lf 141300197744817) (lf 82472499068936) (lf 141300197744817) (lf 141300197744817)) (node (lf 131957033566408) (lf 1153055660595642472) (lf 131957033566408) (lf 131957033566408)) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 126456052433063) (lf 98967589650476) (lf 126456052433063) (lf 126456052433063)) (node (lf 125357748953220) (lf 9002893888271801679880) (lf 125357748953220) (lf 125357748953220)) (lf 139104127639725)) (node (node (lf 13624254603) (lf 112159850332176) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9298167918430513791028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 17181032462) (lf 16309182611) (lf 16309182611)) (lf 16443662515)) (node (node (lf 96766755176584) (lf 109961363914776) (lf 96766755176584) (lf 96766755176584)) (node (lf 9002857885867424645268) (lf 1071941932995690510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 107763145932836) (lf 1810635) (lf 1810635)) (lf 141304224719085)) (node (node (lf 48929945329673) (lf 1966192) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 16845930564) (lf 1400987) (lf 1400987)) (node (lf 7047258149) (lf 1153055657374416952) (lf 7047258149) (lf 7047258149)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098123517960) (lf 1152999579327774732) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1957999)) (node (node (lf 95117487743109) (lf 6420241635954756255760) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783057) (lf 9371954907919625748556) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967054551) (lf 8707655917696434176020) (lf 14967054551) (lf 14967054551)) (lf 138554908639412)) (node (node (lf 3557007381) (lf 105563585773596) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418983) (lf 1130493676490096662) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 127554489745446) (lf 8389402717) (lf 8389402717)) (lf 141304358953151)) (node (node (lf 972861642219094152) (lf 109962840309806) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 16510050422) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 127557845188696) (lf 1892455) (lf 1892455)) (lf 3440941))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 130304812916909) (lf 123158993305676) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710789) (lf 118756651761676) (lf 59928551710789) (lf 59928551710789)) (lf 17114718439)) (node (node (lf 9961448974183116652550) (lf 9297969740255699828752) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 16845438984) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 9076843000750429503508) (lf 53332287348761) (lf 53332287348761)) (lf 1144050111280365782)) (node (node (lf 10256632912558071889926) (lf 7527046286976412385308) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825639449) (lf 16845668388) (lf 3825639449) (lf 3825639449)) (node (lf 6510338135) (lf 127555160834096) (lf 6510338135) (lf 6510338135)) (lf 1157564759124345056)) (node (node (lf 990895282651873428) (lf 105565330604086) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575607) (lf 8707493781512778776584) (lf 12953575607) (lf 12953575607)) (node (lf 1892519) (lf 135256305746036) (lf 1892519) (lf 1892519)) (lf 3440955))) (node (node (node (lf 110510650499207) (lf 6420151563962208682000) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 9371954890327439704108) (lf 61026049777679) (lf 61026049777679)) (node (lf 990904631520952460) (lf 91268994875406) (lf 990904631520952460) (lf 990904631520952460)) (lf 141303419363561)) (node (node (lf 1140973577) (lf 8264843990133075312664) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025331) (lf 16845471756) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008925627905540248) (lf 7969876227838769135638) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1693418338862825560)) (node (node (lf 963870385950048390) (lf 9371810766343270563868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 1098969578946330662) (lf 516139) (lf 516139)) (node (lf 140752589668572) (lf 118759604551736) (lf 140752589668572) (lf 140752589668572)) (lf 3178761)) (node (node (lf 1315106070263537668) (lf 139651399532616) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 141300197695665) (lf 9002686722688942260232) (lf 141300197695665) (lf 141300197695665)) (lf 15906726059) (lf 3539277)))) (node (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 112161729380396) (lf 3154485291) (lf 3154485291)) (node (lf 1646727) (lf 130851011411976) (lf 1646727) (lf 1646727)) (lf 139104396091597)) (node (node (lf 42333143932939) (lf 139647641436176) (lf 42333143932939) (lf 42333143932939)) (node (lf 62125695688749) (lf 8265105215404137693238) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852302357) (lf 9003056021156922195982) (lf 7852302357) (lf 7852302357)) (lf 9224480056519836713138)) (node (node (lf 12013707411) (lf 6715425574329711493144) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 140747891392526) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 130852890460196) (lf 1827019) (lf 1827019)) (lf 9445872513900345131228)) (node (node (lf 48932092846089) (lf 98967589650476) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 1107993270875504708) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 129755526299716) (lf 6778560549) (lf 6778560549)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 139650057355316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143177) (lf 7969732107153134878732) (lf 15638143177) (lf 15638143177)) (lf 13503521126143666995246)) (node (node (lf 112711552868493) (lf 8264916043329066860560) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607917) (lf 9372026971011221946454) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415255) (lf 8707691946493453205524) (lf 135804250415255) (lf 135804250415255)) (lf 8523800663)) (node (node (lf 99516339626131) (lf 123155772080156) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 1071941933532561430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761885) (lf 9076897053841562697766) (lf 761885) (lf 761885)) (lf 9445881521099197104318)) (node (node (lf 237595) (lf 131953073193006) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 1071975468972752984) (lf 12685058205) (lf 12685058205)) (node (lf 7986864231) (lf 135254426697816) (lf 7986864231) (lf 7986864231)) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884109) (lf 139654889193596) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124496039062568972) (lf 135249326424076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1974385)) (node (node (lf 96216999387275) (lf 8855301925681393827856) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308920467) (lf 1107970729612066824) (lf 16308920467) (lf 16308920467)) (node (lf 794713) (lf 90170020102166) (lf 794713) (lf 794713)) (lf 1144050110474928310)) (node (node (lf 100615582834835) (lf 6715425576528734748700) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 1130534359360454692) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 135251742343216) (lf 1843423) (lf 1843423)) (lf 1157563658807279808)) (node (node (lf 4362313753) (lf 138550679928886) (lf 4362313753) (lf 4362313753)) (node (lf 17114325175) (lf 9002650693891923230728) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960349040712) (lf 9076843038133824847960) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408193))) (node (node (node (lf 110511187370117) (lf 85771570872336) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221931) (lf 9371765740242601426990) (lf 131403519221931) (lf 131403519221931)) (node (lf 1062970472097415308) (lf 101164599672846) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507057856689)) (node (node (lf 26939175837705) (lf 98966247473176) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916265447573) (lf 1098963530625744908) (lf 103916265447573) (lf 103916265447573)) (node (lf 778333) (lf 134150485868566) (lf 778333) (lf 778333)) (lf 1024123)) (node (node (lf 31337759301653) (lf 9371909845535072895004) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 11812429872) (lf 1564861) (lf 1564861)) (node (lf 1594336947366314084) (lf 134152767569976) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326217)) (node (node (lf 98967590576260) (lf 138552156323916) (lf 98967590576260) (lf 98967590576260)) (node (lf 1153027620231151792) (lf 96766150443016) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1941613) (lf 3473749))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 5167947781) (lf 1153018270757289992) (lf 5167947781) (lf 5167947781)) (lf 62129722466349)) (node (node (lf 900803497552822404) (lf 9371648630159615164432) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384971407) (lf 7527091336166825705524) (lf 131403384971407) (lf 131403384971407)) (node (lf 1958031) (lf 107761669537806) (lf 1958031) (lf 1958031)) (lf 1153054011731837104)) (node (node (lf 97316511015049) (lf 123155503644696) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702859460757) (lf 698140415144149006) (lf 134702859460757) (lf 134702859460757)) (node (lf 778315) (lf 9003074039953478221846) (lf 778315) (lf 778315)) (lf 2056427)) (node (node (lf 31337759301641) (lf 1474612) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 1130511270958104632) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 9002983986652628320312) (lf 1990887) (lf 1990887)) (lf 3195157))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 1892487) (lf 1153040260990173192) (lf 1892487) (lf 1892487)) (lf 139104127393965)) (node (node (lf 81000834017446539126980612) (lf 109960827043856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 9298059838636526469184) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262711091220) (lf 7969669061156398088212) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 8389566517)) (node (node (lf 7748434236364146507923) (lf 8265006119719660945432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1130504671472320532) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 1153040262869221412) (lf 1728667) (lf 1728667)) (lf 2089087)) (node (node (lf 119307280507017) (lf 123156845821996) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 16846225512) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 9002983993249698086980) (lf 16443613413) (lf 16443613413)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 112163071557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296242312) (lf 9076590794773249785868) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 140203907735783)) (node (node (lf 6346382602072256233604) (lf 8855220860888101011472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080961229026328720) (lf 698136016694919176) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571222) (lf 127553281785876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310421719)) (node (node (lf 702645114753925252) (lf 98966515908636) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 747687708499165220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 9002839867066505691184) (lf 16980386013) (lf 16980386013)) (lf 141304358904033)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1099009161364930670) (lf 1564735) (lf 1564735)) (node (lf 1908967) (lf 135255500439656) (lf 1908967) (lf 1908967)) (lf 3391797))) (node (node (node (lf 9739988966106397196292) (lf 3473791) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 8855247897879028072492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1153040261258608652) (lf 112713566560397) (lf 112713566560397)) (lf 13577312605488510992432)) (node (node (lf 11745222795) (lf 9298077826646756917264) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 698140415009931276) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 8707655918795945803798) (lf 6510288969) (lf 6510288969)) (lf 7986815065)) (node (node (lf 118209782145171) (lf 7896026204447548293148) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897432) (lf 140748495478820) (lf 105565532897432) (lf 105565532897432)) (node (lf 1843297) (lf 9076770958549554233392) (lf 1843297) (lf 1843297)) (lf 3227907)) (node (node (lf 4362280977) (lf 123158187999296) (lf 4362280977) (lf 4362280977)) (node (lf 11806208975238779568176) (lf 7969660047360073564168) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1080992019110461640) (lf 1153056759033544792) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 139654083887216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125358017413317) (lf 8707691939896383438856) (lf 125358017413317) (lf 125358017413317)) (lf 132507057873101)) (node (node (lf 1006739467) (lf 98965710602256) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 9298077846437966217268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 712787) (lf 129751902421006) (lf 712787) (lf 712787)) (lf 7986913395)) (node (node (lf 792713258540826760) (lf 98966247473176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002857885867424759956) (lf 10403037198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608356753915930) (lf 7969786163542802956324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675216444)) (node (node (lf 3825410069) (lf 1671244) (lf 3825410069) (lf 3825410069)) (node (lf 1466539) (lf 1098979474550980664) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 1153049060304551992) (lf 7315726437) (lf 7315726437)) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 131953073193006) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 9076897037348888281096) (lf 48933166948361) (lf 48933166948361)) (lf 9298240007368015970476)) (node (node (lf 95118293049483) (lf 131951059927056) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783085) (lf 9371954901322555981888) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 91269397528596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1135041812513980596)) (node (node (lf 1946361877) (lf 95667980976156) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669479) (lf 1071941933398343700) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 107763280150566) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 119309428007061) (lf 98967723868206) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107757) (lf 16846274670) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 9003074065242245660740) (lf 16443547813) (lf 16443547813)) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 138551351017536) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925323) (lf 8707691942095406694412) (lf 1925323) (lf 1925323)) (lf 16175194287)) (node (node (lf 7527046286980775231620) (lf 7379508356586416799760) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 792718755695558664) (lf 1466419) (lf 1466419)) (node (lf 729175) (lf 135249863294996) (lf 729175) (lf 729175)) (lf 140204310323383)) (node (node (lf 810733705035423876) (lf 117658213859356) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4362543159) (lf 882795697320525860) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 7969876242132420296752) (lf 16980353181) (lf 16980353181)) (lf 141304224686273)) (node (node (lf 121506572181645) (lf 131953475846196) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 140753864188020) (lf 4228309039) (lf 4228309039)) (node (lf 16040911015) (lf 135255768875116) (lf 16040911015) (lf 16040911015)) (lf 3359031))) (node (node (node (lf 9740205143287027277830) (lf 83572547584016) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026184060967) (lf 7896125292435443646508) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 9076897039547911536652) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107241)) (node (node (lf 9346855575561) (lf 9298239956233342550032) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 828747552983023628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441666201) (lf 9002839852772854530070) (lf 119311441666201) (lf 119311441666201)) (lf 7852597305)) (node (node (lf 963870386017198226) (lf 8265006121918684200988) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499755) (lf 1044926383417786406) (lf 499755) (lf 499755)) (node (lf 1153045214564942040) (lf 9003074054247129382960) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3482023)) (node (node (lf 1297071878934036496) (lf 117661166649416) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 106115557171377) (lf 7969669054559328321544) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 1153056760107286632) (lf 1925227) (lf 1925227)) (lf 3440973)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 126455515504774) (lf 100067101294636) (lf 126455515504774) (lf 126455515504774)) (node (lf 125358017388676) (lf 118756383326216) (lf 125358017388676) (lf 125358017388676)) (lf 139104396091621)) (node (node (lf 11476787339) (lf 123154966773776) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 9372080995515052818484) (lf 1450033) (lf 1450033)) (node (lf 133055269986450) (lf 8560262105793049591822) (lf 133055269986450) (lf 133055269986450)) (lf 16577880275)) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1130534357884059662) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 118758262374436) (lf 2056413) (lf 2056413)) (lf 141304224719069)) (node (node (lf 3825410057) (lf 2064508) (lf 3825410057) (lf 3825410057)) (node (lf 2056363) (lf 1130533261996294212) (lf 2056363) (lf 2056363)) (node (lf 7315693637) (lf 1153056756886061112) (lf 7315693637) (lf 7315693637)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 117659824472116) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 82472767504396) (lf 14564270277) (lf 14564270277)) (lf 62129856929839)) (node (node (lf 112709673787525) (lf 6641602564839673528336) (lf 112709673787525) (lf 112709673787525)) (node (lf 132504104607919) (lf 9372026965513663807564) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881943) (lf 101165002326036) (lf 122610110881943) (lf 122610110881943)) (lf 2023543)) (node (node (lf 83417800140907063963435012) (lf 109961632350236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 882790749182656534) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 130853024677926) (lf 6510321693) (lf 6510321693)) (lf 140204310388927)) (node (node (lf 972878684850667668) (lf 112161863598126) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 16846340214) (lf 12953559197) (lf 12953559197)) (node (lf 7449944167) (lf 129756868477016) (lf 7449944167) (lf 7449944167)) (lf 3457325))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 131955086458956) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 127552744914956) (lf 59928551661581) (lf 59928551661581)) (lf 16040911023)) (node (node (lf 1215980696489771014) (lf 9371756716550672252944) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16308936883) (lf 1071941932593037320) (lf 16308936883) (lf 16308936883)) (node (lf 5973401673) (lf 9003074038853966594068) (lf 5973401673) (lf 5973401673)) (lf 1144050111280365750)) (node (node (lf 10256777027746147745798) (lf 9297933718055750565916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362543129) (lf 1130522264732368932) (lf 4362543129) (lf 4362543129)) (node (lf 8523620447) (lf 129754184122416) (lf 8523620447) (lf 8523620447)) (lf 1157564759124345024)) (node (node (lf 990895282651873420) (lf 112162400469046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 9002641686692668473352) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 17181868148) (lf 1908841) (lf 1908841)) (lf 3522875))) (node (node (node (lf 110511187370119) (lf 6641512492847125954576) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122169894) (lf 9372026947921477763116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 96766553096206) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507192074417)) (node (node (lf 26939175854089) (lf 1245208) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 972862741059141644) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866687640) (lf 118757322850326) (lf 123159866687640) (lf 123159866687640)) (lf 1693418338862694456)) (node (node (lf 1253401) (lf 9371846795140289593372) (lf 1253401) (lf 1253401)) (node (lf 516123) (lf 140748629696550) (lf 516123) (lf 516123)) (node (lf 140752589668568) (lf 127555697705016) (lf 140752589668568) (lf 140752589668568)) (lf 3211529)) (node (node (lf 99517413499013) (lf 117661435084876) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 9076473698983914684424) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040943787) (lf 3375445)))) (node (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 7181033515) (lf 117659287601196) (lf 7181033515) (lf 7181033515)) (node (lf 15503909065) (lf 134149546344456) (lf 15503909065) (lf 15503909065)) (lf 139104396091565)) (node (node (lf 24740957921293) (lf 94567664025616) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416622097) (lf 8855401025763917086774) (lf 35737416622097) (lf 35737416622097)) (node (lf 12544308438262711205956) (lf 9076842997451894620174) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 2007157)) (node (node (lf 14161191059) (lf 7084360455804573614104) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 698140415546802196) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 134151425392676) (lf 2056415) (lf 2056415)) (lf 9445872513900345131196)) (node (node (lf 84122774184073) (lf 100067101294636) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 140750642962500) (lf 4362575925) (lf 4362575925)) (node (lf 15906709733) (lf 134153572876356) (lf 15906709733) (lf 15906709733)) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307602444) (lf 105565330604086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270217) (lf 6789194529629104635916) (lf 14564270217) (lf 14564270217)) (lf 13503584177088541540398)) (node (node (lf 95118293049477) (lf 8855211853688846254096) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 9372026976508780085344) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577650899) (lf 9002839851673342902292) (lf 16577650899) (lf 16577650899)) (lf 8523800631)) (node (node (lf 86321931657349) (lf 131951865233436) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 1130534358420930582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 7231952435987167510576) (lf 8389369933) (lf 8389369933)) (lf 9408965512754617893054)) (node (node (lf 221203) (lf 138550143057966) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 1130537661385048152) (lf 16980091061) (lf 16980091061)) (node (lf 7449927719) (lf 17181638744) (lf 7449927719) (lf 7449927719)) (lf 3178801))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 7084333445201925619756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285601153036) (lf 17181016076) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129856946281)) (node (node (lf 9731956875) (lf 9298023783451228373008) (lf 9731956875) (lf 9731956875)) (node (lf 1089971177462849682) (lf 1130538755527983112) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510288921) (lf 9076536757075279380502) (lf 6510288921) (lf 6510288921)) (lf 9372058511608756486326)) (node (node (lf 118207768879251) (lf 7084360458003596869660) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 1098968479434702884) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114603743) (lf 17181311024) (lf 17114603743) (lf 17114603743)) (lf 3162371)) (node (node (lf 6509797401) (lf 139650191573046) (lf 6509797401) (lf 6509797401)) (node (lf 17114325167) (lf 1152999579059339272) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404873) (lf 1153049062452035672) (lf 132506789404873) (lf 132506789404873)) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 85771570872336) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015240155303) (lf 8855301942174068244526) (lf 105015240155303) (lf 105015240155303)) (node (lf 1958091) (lf 7969822180245194080270) (lf 1958091) (lf 1958091)) (lf 141303419347121)) (node (node (lf 3288473613) (lf 100065759117336) (lf 3288473613) (lf 3288473613)) (node (lf 134702859493557) (lf 1107970729880502284) (lf 134702859493557) (lf 134702859493557)) (node (lf 761939) (lf 135249997512726) (lf 761939) (lf 761939)) (lf 1040507)) (node (node (lf 48929945346069) (lf 9298239962830412316700) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 16845766704) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 135252279214136) (lf 1892581) (lf 1892581)) (lf 3195149)) (node (node (lf 125356406571173) (lf 139651667968076) (lf 125356406571173) (lf 125356406571173)) (node (lf 1153027620231119024) (lf 7969786148149640167432) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129722712141) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p31218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0e1a1838706893c5e01581031de9055e02481569e2b16842f44f138092023c00640d584da082c06a87ab1e2320fc3c14f0f8b0e3c3625d84289e17004c007816a9e13003c0b64f078b76013410643158f5a20c43c74311862a0dfc1884f0580c2393272fc55d0ae929a62b2864b0e711ad61ef8e5e82e705cc54683af14c505ce1d2839f074229a20b7c173002e05ba358c03503f918ce35a85830d6118be31985810c5d3c0e2a3874d0ae93c0637e853f01463a3c304823b193b21643dbc83b0f6d1eee3f387ba993317cc32d4c978122031a63fc3db0679318664b8c7e98a3046c0b64c4b98c2312c6288c4c990715fc640c5810cb531fe63f8c810dda320a64bcc970de61bbc64c4c97992e1bc464e4eff8fb220a2630ceff18ca1bbc6304eff8de61bc46344c518dda314277dcefb1b8a36d43788d769dfb009c11a81f29df73bec6dd86ef1ae93bee37986ed1af93be608d814a9db73b6c61980ff18ed3bde04880ea9deb02440654ef38e061c043ac46dd8d221aca36cc6d90b0e1b72778cd571ab2197c6aa4eef88de105a776c90903d2281a775c5d304353ba62a28e989dcf24fc0ed890888c70f5c2314ee18a8a105a2bcc9271dc115de2bc85110aed21ae2a48e988faf21ac1bd87e70fad248e36186bd12453b962e587310dad3b8e2d684169dc3241c0ed893c9dbf3b7c77081ed12013b864838edf83d2079c4f341d78382075a47ac8f503da07a40f188f29dbb3b740f381e111e13b7648081db12693b6e07c80f11881352604880c89a8b35246a24ed98446006a76bc3d707ed3b5607181129bc7378c37786ed1b11378e6c986f31bc53b4e169839a9adb069c6b64d818dca1b8c6c04ed18076051a767c5cf0b153b360c0831f00ce3b2e1068ec99c161dd2763c1230966125a762c053042d3af614b8ebc9d871a9435088d49d8301ac3cec79d109e1dda3e1c83f0f85208e2ee820b1c16208a3dfc84d0f7d3afe07f8c5a9d7b328c610485f90be21843fb4ebb84420a2a598cb9105ca2cc275cc49f1d6f215c3fdc8470ff53ad6222803108293ace2c587050d2e14b2758c0e300353abe01d84149d5b170c2f24eab8d2a1ab2754c3cb07cd211642b86f70edb1db44224ea78a6a1c2a752c4f7083213ea751c5190a5611d2386c6fd0e19328e07d810118812b2e0c68181032e328a385c6fd0e152b267518acb02f22b22751c18d03022c7a750c6fd07561c3274fc6ad1d2f1c1474b4e9d8e2a3a6e2d386ac9d3315742b84e978d2614b274ac221012e03aa068c11b028d0336066801101a13a4e38185630da21cea748c6ff0d7a1ca2747c3af0c121c42391c70307b2157c3a5873b0b960ee42a387231d1717cc0a745018abe3a2a231c221055e0a4222ec45d0a02118a746c53109b615a2702c53f0c063812745c7030e963a261ec873c924f07a40f188f091eb3a2447a81e1124d3a260ed81e712dd10062a58722829f1c0439087230d22169c2c541498292004c0a743ff805e16bc1818202811710041be83fe8113022c00780889adb01440444765807610423b1c7650ec5359e6ff88109ac30abc7194d459ac235143758d6c9a9335246a186e91acd352637986e71a913a1e1ef873e9d0b168c2074e838b2a07ca740c32d043139fe25c84289cdf1d947374e7d8b92085a73dc5a10bc939e62e8869106621b6a73bc2db073539d6169833e993f327c6ba8d770dce35fa64fcc9f1b6a1bac6e34c9f8de61ba46de4c9b823605c2642ce75193e326c3798c849ceb39d464b86e918fd39d637586e719011cfe381873e9ce700f400d4b178b5211ac20b4787909e1e1a58acb17162a14b2738c5b1007a104a737c787026d39b6427879c9cd71a4436d47a5823a0e6a3b4c7690f4902660e2809884ff09fc13c839a9cd31514733c44b08e9399600c81749cc7046c0b547958a921e52730c2210521391e0e08e469cbf1c0c2b286590e7939762ea821a9cb70edc1fe4781907e1e0272cc3b907f939160e08e448f1320c43c4482d907e20b272bc6910d591f362a284748ee71dcc3e64e558a8e394e1df8e518e021c8a727c84f0fd139362ea82189007218440147b390aa1eca725ce0110253926401886110a1202640d8808900f1db44034e3f838238fa723c54d1c8b0edc0eb4e43876a38b26fbc54d1bed39063e488470f2538fe2a78e3d878a075a71dc6a307561c3a41cc8390cd138e63e4884710ad38de110828c8bdb15fc36b45eb8bd615fc2f648538ee2216a3b5c8530c0a1dac41b866c9073217c43088348edf1dbc41c4e21875a388271acdff10a138ce1da83f69c530ea47144e3186be37ea717c38f052938b611082649c571c041e186270e49383e37e8e0e9c531bf42a186a30e1d1e4642a87909c4f38641f347c790aa1f1a712c4cf091e128a701ce030cd9388e302823a9c43150c30287109c3f0b4c70ec22107760e6a70dc6fd06a61a8c1f3870d1c3338043ee4e17892e14b270ac3bd1c2705040ea4e1183ae074c1de814a9c1f150c3874e0d8b5a1052705c84d0f4d207643583e70fcb1dcc3f247618ec220742be4e0982c206e23dec83b0f79381e08d801a9c0b19a43888e03906e380642a88529bff218442f4dfd86fe0cfa6fdc3b307ed37e642f88610fb537de0e080c50f2b0f040eb47718ee21e520eac1c103a937d62fd83950a59) (ReplayFast.packedGroup 6 0x2e06a800b02a93e0610b8f6581ca02227aec005085617a23e8c8610fa20dea7aac17709f13d3e6908f151f291b763c788310ef118067d68cac800b3464002860100b631cc02a8bf900be33740308d0b0b8e010436e8d171e9e34347b28f809e9f1b7468b818901ee3eec000831f0ef6348440787af1e9a16fc7ae8d1d1a2a3d3c7bc46dd887a3d5436e8d0c865712e436d86d50aca0cac39e4f55887a171c07b826d1eaa1dec40787af1e9a08242e085bf062e348468e84b90db21b6c32585830bc5180602f805500c22fe4020805b18e6342c6898cdd030e0c6c7dd8d0d1f7a17042df8d211a3a19dc7df8d171ef23454012806d0ef6203c3d784991a3e348c2d086910c013de62e38f789f7f171c21e84b90bc6160c7ab86d49f7b03d47654fbb81ee09b40008ec904113ee61ec874907f93ede2c285e49f6b34742f88d1a9f6704040004fb18d221b527d7cd1d1eae1b627d6c5a30b423e5e7cb8d149f57044c4444f658b4616847b24fa9835a3dfe0168082800b00145fc8f7f1a313e9e0cf80869eff171c2208f7f1e2a3dc468f8d151f4e021c016849d19593e9e68a8d1f0362126468b4f7f9a26171c22085e90b42347c7bf8fa58de2345a7bfcd1f1a2639fc7bf4fa382f232b27d0c49b19593e7e33a8eac9f3b126c68b4f998b8a17927cac6e51a3d3dfe3728d208f7f1efc3d3446787aa0cf41bf83f6800b3464002806f08cd18ee01b863a85fb0bf4179839a9eeb112c2454f638be2182a792c30502910c96192832b04a5119e23380470086342c6398f991f291b767bf85ea88cf3db42338d210dba342c2e08f2519ba3e6c68b819900da1dec40787af0416083418e8d131ec63dd468d4f258b820c7c10687a7109a1dd47924f9b8b8e10f47864f99850239f27c7c493098d1b767ca8e7d050203d463944678b8a119c2cf8f8f1f2918ee237841288cf346c36e8d0b008e39fc68b84670c76344c0cc8f6300d9119e2e28b5516a600740128f1f1a2a168c21c8429082612fc261846d08ce14b231dce7f1a2e011c0ce863b00d93de62d18f789f2f127468f46dd8b8a2d545a98e7f1a2e085c10c8f71066a345436e84990202347c68685a10d221ab41df827e9cff171421e8e7e9f2b040468640059a3201bc0024f93812e08aa7c6c5471d3101be0378f8c9f231a541cd4f8f8cfa179219cc33506720e6a7c6cd1b0b2e3e2e7b88d149f13213c40f857c9ee3171c21c8f709f0f3dfc6864003800603627c2ccad1f070c143594f818bca3dfe3408d229efb06346564f7b8032033a002cd19000a01be2e3806e9eeb3dd42e386b98b3e1792038cd1d090e31ca037c59f0d710006037800100e13de621c85e29eef0cbc10c4f758cde19f47ba8d1c9937068464d4f738cf617927b7cf2d0c511ae635c85e49ebf1a4438a86ac8d7319ec69140059a32346c7af8d17000a342c02386b91a263dbc7b1c777109e1fa47b18f730872345401284090932126c7ae84571a3e32b46908c3b060a0c7c0198cdd03423be27b9c5c71ee634843718f151a3d3dd61378d0c9ee73d7468a8f718b4617a27b7c06b1edb00740128d151ed710e47b3c5a308293d8e023877b101e1ebc10682090b8216fc6908d1d1d0210e468a8f5d8932126c36e8d1f060a32b2740c48718e609b468686770bd51ae67af8d17008e0674037863b8ef6203c3d780470dd61bc46918d211a3e1a442d08601062e0c6c7b384c519b918062e3820d0b7e347433a87310bc60c1e20c86d4800b346c7af8d170b8e0c1c6898e8119ba086410b804503120c5c197826b00de34843bb877d0ef61dd4255884f0fb2203c426881f0fd220cc3e2878b02b200142e386e31a3e348c2d08f151eba179421c8d0d0cba19d468a82ad1a3a102430085bd0d7218ea183cd1b060e3d8c72e4f6981ca044a7b3c5c708521b6c21c86911ecb345424c8d1e9ec7346c7af8d170b8e2d5437586f11a46348468f85a10d223b942c58229089e17ea399c48702251c5e0e6814c8dbb126468f85a10db90c1e18b8f5f1a2e06742e386eb0de2348c6908d1f06760cd419c85a10d2233742c5804500de1dd4426878b060e133c0ac43078d222d545a98117023232b438b8733097e130c29685f907360c1c38c86ae8e671a4436a8733089e385a38bc7170d593d7e2e3843d085212ec25c8cdd1a4201147aa877d0ef61f6440788330f5e3d7c68585c1063e08327b0c3171e093d7e2e3843d085212e469082170bd609ac32e864f1a3a17c42de863c8d731ae42be4f5180763d427aec5c91eb71a042f24f599a3a3d5e3988d229eab01ac7a9c01d004a34542d18f5188861052765c18706363b2c0374f4f8cea348a7a6c26d04153d2e0d880889e93003c7064f4780aa2fe407a805b18e53ce62dd818900da348c3be877b0fb2203c41487af0bba197432f8f391a39094e129824307353d167358d1e9e87003c00b8f41860a052a79fc11919593cf636c86db0b96140279dc51d08e53ce61068f2304160c5c690826b0b961cc47728f378b12196a25bc025081112ce25b84b30a593cd6137820a9e6716ec2be4f318e2a3cbe3158f2d8b121ab2795c6f11a3d3ca60218c729e4f01140ac800500d93c960c0806c9e470c7c7834f218de61bb468983051a3d3c7e011801f18753c76407877a9e37069c02880869e3317441a2c0550851)) (q (ReplayFast.packedGroup 6 0xec20a85ad0b350cae3d48bf9096e10ac68b832b195a06345fc8d17096e10ac3d4832b195a00847c3882f19ba20fe0d484f8905f0404033877b101e1ebc41784290b6a17442ea8d211d9a342a417c00300c2016c6858eff18e51ea60018d171a263d745fc8003096e10c468a842b1a26000c3d484290ba23d623d4c0031e921bbc68f44b79a2e2fe400187a9195a00844178d131f0e12dc25484b90976348466e817b023201b43bd8775101e21343d7878b1e4605647b08d0a896f2fe43d48cad105e344c010818d1a2e2fe445389151f0e01b441f87770efa348442787d90fd220a425b483f907e01b2453cd1717f2000c14b81a919ba040402280010eee1df43bd884f0fb2203c3f488290f5e20fc69084b71e46229c68581130baa3d4a41fc5d11e9e342c1978f04905f345c0018f5d0326345c4178cdd020200043be87d910523b2c69085d1107e3d4c7944ecb8dd2000a41fc5d11e9e342c19d8f04905f000c7ac8193004201140368775109a1e2c08c8d170ba23d3c6858f05062e05523d4cd1717f23b2c68987a9097633740c084bb19ba011400184b91a4216e40d789150dc210dc68f8d231a2a0c142c9883f0c66177438a86651a351ea668b8ecb1a2606bc5fc80031e9a060466e805f023605c418b832d0662342c69085bb008e08343d487b1109e1f643f4882909f212de0018437105e34542298593096d3d3e00185bb0efa1dec3ec880f10521ebc7a98f4e9e9b3b2c6898bf91e9a3e1e02380451a1633747bbc32d1e093d365fc8d171d96344c0d78003122a10dc68a80250b260a5c41f806d0eee213c3f4840908a620bc69085d11ea631cc07b811310e13bfe2dd8f4c9d97345c0018f5d1d963bfc7b6c05f18a13bfe7658d1717f2000c14b8cdd008a061c77f86e91a2a348441f85d11ea631cc07b8faa9d97345c5fc8003052e05dc0d18cdd020200047d5877d0fb220a47658f531ebb12e47acc6e91a413b2e02285b50baa3b2c6854f5380b6000c2148437090e345468e8f518b2616dc33185dc9e9f3d346394f438dc23482795c6910b5a3e0a77fc0030dde1ba468f8d211a461a442d68f5f0d5a13dc68d874d0cca245a757c5d31eed3a066568021031a01b268cc24b073520fe0128827101e1dec080806a905f000c21b8d150b2610ac2dc85dd0dc2197433286631a46347c68d8d1d0b4e1eae2f986418e2a18a2300c00316aa2d4c3708d231a3e15b42d6852d0896103a2cdc6e11a3d130677f877c88db1964743432b835e13e20bfc84d0eea3eca002c11902fe0562001cd19000a10ac2e3864100062fe42f480550c02036e0d58fc280073464002800319ba017c7cd8f8a80df3b2403340039a320014001806f063e34847c58003062e34642e38005085612e436d85830bd1000e03780471a32171c002842b1e2a3dc42f585e91a3e34542c685830b3e10bc68d8d1701b63434001846c81b701bc3208d190b8e2d5433b86811a3a0cac2df85f11a42083434787b10afa1f6441040038006016c63980051a323dc468a842f1a2e0094037804701b603dc69085c11d99000e0028d19085617ac0018f8688db3374104c05f1f35000e0028d190006168c68a842f1a2e01bc0238e7f1a421704104820c800701bc0238d190b8e00142158b5516a6000c69085c1041a1e9c42687750b36345c2178d150f56337402f84291eda15842608eaf195a065403380f701fa31cc61d8481006e14b423684128f5700142178d1500de011c2e0820d0f5a20c43c7842b095606244174783890a14b22cdc06f008e000c69085c1041a1e9c42687750f52213c40f8005085634642e385e30c823d4c3c1805f00b6337463980f700ce05dc0bd8cad1e863d4468f8d150d1e166c7da478380de011c0018d210b82083468c8f9b19ba08260c08d191ea61e9c426877500de011c7e44003800a10ac68c85c700de011c79f8cdd01b6345c21781891a2a3a0402d8c7304da08243d387ab0f5a213441f88310eea1e0c3c780029d0300142158d190b8e3cfc66e806f1e561e3c41887ad041a08242df8e811a39036e03780471a3239fc06d805b1eb2082279fc05f098a10a2001c005085e3454037804703123cac02d8c7301ee09b400180669e5734642e38005085610a4254882f82b23abc79f40db8f5620fc3c1806f008e346473f805b18e603dc06d406f9a16018468c85c70c8200142158f151a3e08641978d210d1e085c13585eb0bd201bc32e864f0b3e347468d85bd0be218f47c4882e8c83190468b8d131f963caa038c26f00e1190668c864100aa3d3a7acc26d18e519067d28d0b17f2011c68c8fcd00be016c66e8c731eba168c68a80250c8234842e080f51d9919060028d190b4634542178d170b3e346c2c18d1319ba3e94685831b18e6011c2e384b90daa1c9c7ac85bf04ea17c41068fbd0c813d7668c85c71eb93f366898bf91a3200147e58d1f0dca348473f8f8b9f16345a7e5c005085634642e38f149f4b00142158d190b8e018468985e90b42347c7d28f4f1a313e2e2178f8a9e9f344c2e38005085639fc7a74fb58afa348c33a867b1f6920ae427882a9f9304040334fc7889614b27b1c2330b2e115c7b14fc5835a3f0e01680869f83082c7dfc63d1f7b1ec43ec88329ea3168c7a84fbb81da03cc041802b18753eb63a38f958abe15d206dc26d01b5) (ReplayFast.packedGroup 6 0x3c6426184bf0902121c2968d1d0cc609bc10587b10fb220cc31e857b0be2163c68d842d162e3452002c04d000a0c547834157809a09b40ab8315041517660058d1700e21d8c0d58cad0c7e015432f85d90109197e08c804d0ff201c402a81570f1e20c43c2865f0c7f18fc038465f810a03b4084865e8ec7002c68b807100aa036c0438cad0c7f00c424d8d14801701c402a843f0016166e03880db1f45002e038804d0f4e348418f81b1087e000c0058c7302aa343478387b10f5a1f6441888330f1e18fc0ac8117023232b40168f410b3518fe00180710f4e348421f80550b7612a421485cd1a3a198c13786bd0c7d05560838f4a801701c402687a71a420c7c0d8843f00aa000c2dd81551a1a3eec78387ad10621e3c005415580e206c421f80551e96036c0438109195a007461d811902aa3c4c3b1878c896f000c689881f096d1fe63fc8070903f344c0018071101f1e9c7ac47f9895212ac78c8d208fd3006406347a981ca04423d3c43f09723c623bec5f30c511a3600186f31e42344c3468d228c7716a431d477b87b6387a3bcc0531d5d1c663ec87b08dbb1cc436c468d87ea0da232fcc3b011e035a191c3230735190622584788c03172c77545d9820e31ca2c7c26f0cc6208a27ac031088a3c6a25bc6f31a2d0bfe196805d1cc501c65fc800304aa10ac2198d1700e2010402380451a1633742ea8f0c80e32fe40018255086234542198d1708562d545a9858f00e206bc01d8765082a160c2bf85ad1a3e0bfc25c8f4285ff12dc27a40718b1e2fe400182550866345c21580710352083625d84f880e32fe465680210b1e000c12a84311a2a10cc68b80711a1a2d4c66e811902f6083425484b5097212c469082ff02b21e3c41887ad0ef23c1c0338d0b00c21754782821706460a04141812718e6122c0778451187600dc00d420d97f2095400184311a2a10cc68b842b0bb2083469086e11a3e16b47a484f3082a10a42ae80130b0e125c300420d8ba210a402d806118e6342c10687a7109a1dd47a38066841b0834105831704ea3eba2c7c25508562fe400184311a2a10cc68b858f1a2518de40985ff90aa1fe22c7c0030dde1ba468f8d211e9212e42e8842884ab2fe43208d0b008e190468585ff0c6e095468b8bf90952000c37386ed1a42347c69184c50d2233742c78cad1e423cac68a8593004a3ce468d85a70e2a1aba320c5ff04aa3b2c68b458f8d22000c48a86dd0efa0c5c3ec8ee5105234742db849b1a2a190468d858f0cbe1772320c5ad1ebd18de2ff82551a2e2fe400186e70dda348468f86371cf2337231bc0030dce34843768d1f0c6e342c02381890c8224540368cad004a3cac68a4641800618dc685877b101e1ebc78383170ba239aa31bc5d3065e39aa2ffc2550f16345a2f7c11f0a590cae79b86d485ff0c5c18f8f051a1509560018bf904aa12a425c8d21097633743748d1300e234345aa8b530dc2348c68f82ff1a163c8c18f87a70f5a213441887750f1e060479342ff80c217547828217064609fc17f87190c6509565fc832b1f0e095219dc2750415095612a863719ba0cac5fc800316a60cec69086e11a46347c74081a902360c1427b814b029218cc2b680331c790cee12a863719ba017c1958bf90ba20cc47a6833a84ab18dc66e805f065606a45fc80030eee1df43bd8255109e1f644078d0b103e1fa441487af0b76083418b8c9b02e232b400980210d1a348400186bb0dc2348c68f85ef1a2a10dc70645ef8006164c204857d0bba114c2f7865d0bfe346c2d386408d1b017c64d8cad0ba23cfc73584371f2d18de3468d2117f20cac31b80030dc2347c0c0806d067600842c3857f1f091a365fc86370ba2060419d463780061ddc3be877b109e1f64407881f10521ebc12a8d0b0b763c8c1058f071a420c5c2e88e6b0db21b6c68f868d0b2217747ab8d1d0c6e3cca12ac77d0fb220a419580711a1a000c5aa8b5300c217542148f05042e10dc1978323050609fc68a8d211a3a164c2dc85dd0cba197c3708d1b1a46347c2d382551e610cae0018d131eb201c46868bf90656011c02280431a16337463982810f510cae2e8832b17f2065c19dcbf9000201b40128d15086e3d1c214432b80e234345fc80030656011c02280431a16337463982810f523d62195c0030ef6203c3d78e9d1eb21744001832b1e8a0c5c19d8d1d1a1616dc1064e9d99ba1dec40787af0efa1f6441480030dde1ba468f8d211a461744348832b1e8a0c5c68e8f070b6e342c0308429086e34542c985dd0cbe3a7468d4f4f877e0e6a7a6cc9b1ef93d1600186ef1a3e348c3488eeb8e621b52453c0ef00d51ea602e833b1dd50cae00186ef1e8905fe2d38f5e80e32fe419580710f5205fc66e8003098a229a794c8a700051e2e3c580028dbb011448a86dd000901c60018bf9065610cc3d48f8702fe337402f8f771a1601c43d3884d0eea24546568c9b0662229a0bfcf87000610cc0c48ecb1a1601c40bf87a680e3000c2dd820b1dfe01c2765c0031e0a0cbc45349158042065403648a78dce3482417c0e700351ea6001832b0f171bcc68944b78a8a10a400b844b0aba385a195cd1717f2000c25b842b086234543d4832b095212e425d8d2119ba06047c3882f195a008408c80030b72040476680671a161dd4782884d062e1e2c0ac482f8006))) (q (q (ReplayFast.packedGroup 6 0x15247fa50078c3e3942802c85b20071f242b450019fc23f4a7ffcfd30d42218c7008ea69ffb18847fdc0bd04c93fe629d87ce96870c14319483990721cb256dcadb03022d0a7fbc78d08bd3fd63a98e5e9fe70ee47ee4ff19d2e1aca71cce3905dd3fbe4318e010f9d3fb61898feb871e09827f4c38904c13f9e1ec874b07f93f9629d86a10e1d3f8e35084c29fc31bdc7efc76d10c9133620284cd1b513f7615a8fdb87ae0ff27ecc3d705213f5e2a48d209fab1b143954fd387a21afc3954fd1874e14e40528fcf826a072a7e6c76d10ad202640488689f9716bc0ff4fc99c521a8c7e1c8570eda1bea7dec6a11bc13eee42c879508bd3ed605c81d69f67097c11286289f5f169c3578fab8b1218a26fdc3d506b237ea7d2c03903f93e8e4d480a5127d31b63048c6c9c8b15247224fa18a92075a7cec3d506ba0fea7cdc19f18a13e5e2d28f8b805e0802656c44119593e2602180f700cd3e1e019814a9f0b10f46db41cf806605340e081cf0a59381e02b8e069e9f1acc35682d31e9d3e0608e82de9efb17dc1cd4f65804603f47608f4a9ec703ec0004f618b121aca7afc11b00be05aa7aec033021916c62d8803d04013d6601a82008f5f1ebc2158f1d00d53d5e08980cc8d2b1a5416f471780661c5a7a9c03708213d3621b84149e9716547944f498b6200f420b4f4787aa38c22fbc5f704553d162c485810d653d0e2ca85b70cc63c3c79448a7803e010c4534f41897610dc40f430980720c247934f3f8b6200f420a44b5896a12c42964f39807638323c1c4810f053cd62df8f349e670b4c1a04f318b8e3cbe21e85e89e57175410b40d580960352794c027045e07ca06ac08f01e60352793c5af04053c8e28884c69e43169422085c70bd13c4e0af812690c301444304f118b4a0802787ce6d104a177268bc5c31a2d3c361da83f71e0f0e241324f018062104277fc24f04013bf601781fc9dd715847ba4ee580a6020274ec0551d393b360408ecb802203aa757c43b01093a76220808488fb05041de854d03a911de23b851508f93a4e2ea80e5042d3a4631086849d1f0a242e7821a9d131b7c24a8699024d3a061ae83f69cf3092c2fa8e209cd70b4c1854e638ba6085a72ec2290b1538f628d8523091538ee093801a9c5716143144e238bee3886049822a8cdf170c2cf866f0bc931ce0288c729c3f0f741cd4c7398e6020243dc4e909a621ea708c54508e503661be8346801b003406c4e0f8b46104a702c18311ed37d628e85749b03014c0434d618b8a17a2691c055010d34861db81d49a3f122c22580950191347616a81269a3700ac0424d178cea178a68ac2d9024d0036788800c9a2714742b84d0d80a62082685c5a90c81245601880551229337634085ea995b015440d45e78b3e19bc2f34c73802605b261dc45109152fe60258efe96ab16ec1054b538b261772534c5cd08512456214857f082921860d2808690ab16a4209484f88a2006a426c83b0bd5211e054801a90771d4c04548338a92074a418c6750bd520a632e85ea90473a642ae815890430a0c2e78216903f1754214481b8b8e10a240cc0451d99203e37e8e04901b0704708458f8b76163a195c5cb0655202e1d78f008fff1c1c6fa47f9875e388a3f9c1af1e811fc60218efe8fdb19847b147e78dc236023ecc6fd1d1d1c8e39185008fab156474847138dfa1c4a0e5c1bd03951cbe37f872e8e571bfc39547298dfe1ca23e9c6fd1c411f3e37e8e3a8e1f1bf438747118dfa1c42396c6ff0e591e5e3f387968f93206c40c47b190361ffa3d6c81b0fe51e5641d87f08f1f211c3e4476790aa1d9a3c6c8550fd91e1643087848f1721843e7477f909e1dfa3afc84d0ebd15f6410857c8a1f203428747859016143a1bdc7d506f51d9e3e9837a801b1d9c006475f8ebe00323b1c7150b4e3cba39ec5890c551cee02f8f0e8e73166477e47258e0629a2200c70108011c861eb8d608e3f1c0c744471d83821e52093c1c3024d1a76382869c8d1b1c0c39c465f8e061cea31fc7030e7907460e081d083a707040e941d9838207622fdc7070bf518f638087208bb31c0438f459b8e021c722bdc7010e49130e1d88e0e88db159423644b78ba23cfa18ac3dd1d250c1e0308e5c84c7152c7154071871e0e2419f400582ce006a001c071000a098c0018d1704d3069c106426380e210fc68b8003800a000c37986e70dda344c6908d1f098a39e20adc263070209a20acc5150915001603880051a26000c0ac880f1a2d0566002878a82af193c342400b825206da002c071000a014c66e81571a2e0564005843f0b35056603881571a2e06c4002805319ba012463985d5087e3e02005c07102ae345c0d8800500a633742ea8f05087e085c18b80db010e0224214826b1eca32b401580ed095231cc08c8c3b02b2023c3c7800b01b1055e03880050ef23ca2005c8310f09001666e8d0b096e002c68b818519ba342c25b800b1a2e013400185bb00e20014215843b1a2a164c0ab8d0d0b1e34742e686e70dda348468f8d230d221cc418340d782b61e3c418878501ad055e66e8d0b096e0c54656815700161a3468b431580e2001421d8d1500163e720abc071000a10ec68a800b1a2e06ac7d040058016345c038804d000616ec5a98b550ff21d8c0d58cad023218fc2ec8d0d02ae31cc002831f1a42) (ReplayFast.packedGroup 6 0xbc5a74b2f8a56146457d8ad704662d62003c7bf04d6447c00e800715f2000c2cc81f30f3e1f0c3e282ad0cc22eb2003c39507161efc146911f0706099429581c30a320714739847b000e1f1607e8af2800f00e40e281c31ce609ac00e8007165e19845798233055a1f043e2882b1e3a1fb40338b2902ee05ec0c98b37170a0cb61968f0a965f2bec5cc877f8466449a003c1c5038639cc0038af3175a198411982ad0f821dfc89080a692ab070c0bb819302f62d2c599832d02d51efe88f8383072a09944aa8af9165e1984891911d22562b3407e91250f7e2d1a892c95507060e54132911f165e198457c9124898313040355125a24a288a895d12315a644741c1839504ca447c4aa8b2f15f2198439c879f0f8603f4156826f1e562daa88ec383072a099488f8955165e198457c8383072a099488e8a2315d644968928216a2470e0c1ca8265223e25545978af922462ba42cc80310cc217c400e912b03e5448e28c852b223e00c423d8383072a09944aa8b2f0cc217c457c91230b321ce4895c79f105a44a6890860aa24700c48938b4e965f2be45974b598062448a597cafb0a56070428c894516b22cbc01d912388f6449c5cc4b5983922bea4aad11f07060e54132852b0386070428c81c51ce600e423d8b5917322bec5978457046607244aa4b598a3214ac0e281c31ce611ec88f802f07060e5413285f10cc2448c5628b591e562baa891c2332246449e22b8a1ca24b17243425123846644747958b68a23b09bc50947bf84de16fc02382ad0f7e082a7e0c4b906812d6613785bf008e3f0257ccb59223a2be25acc22f04662d6258acb1504e209b45b94b158a56148428c8527161209bc58a4ec99d9201aa890caf308ae2e4a787cf0f1d05447e0e181c5003544761188ae8a21307b4884460f8c1e18642c5511b9c7e00cc871511983ca07ac4365117844e0a4288ac6a90d56162a889c5870afe1aca888ce3f0a9e0f140ea8033082e3b8c30b857aa21f112c239836f8b5a3ce420a823f8182076211cc23f06de08e2886c55713d9442e449910983c624d2883c369068144161e2863ca207123c26884a29f7714fc7dd9080a0ff153c83f50e38a9e438a755ceab061541c61a99070a203050418850fb87420a6487d50038a66400a874c54f21d10a4e32c828f85260e2414750b7877a42da87fc0e50c9e0ae414850fd80b610a23ecc533200a1f6287dc21d047543e674b8496a1ef1d1c877c64d21dd430636890c0a1eb152480650f38e563f7c80ac353202943c635e84aea1df0f7c31f4805900a43b67008fe2a1d7152470a50e98282438a873c0bb1c7d43962a3855f0e8615d2871c3c503a941be2a3906ea1c3026c0948832a1bf02ec0e950dd858220ea86dc3d90e96432286cc7530aed42be2a390aea1af156c2b950d58a6a1f3a405c21d0536202a869c493024d43461eb82c6a19f00b404250cd87721d447ce50cb87723942864c3b306be0fea863c29d043a181c862c0a50475430e25b881f067d41ae8358856a18305941a050bf87b21d141fd50bd8f1a17fc22f8509210942ee2288098a1730f5c15a83f6a16f05040e850b58b560802843c3d7210d42ce1d68fd10d4e1e5c42e9080a1631d4431e8e511ec3169c7b0862ca15f1d447284f378b0e3cda856c53f0e2142ae34b8496a15315247ca50a7853a402a7c0c6991f0142962a387511cbd428e42284c2a1431bdc7ef872a9f2b1d2c7ca50978136425a84fc5ab03fd42762a48e5e90a7420442981caa13715147d6509988be141c2b4509782520742176c2d1069a0bb284ac3b707f5424e3dc877103954246298908f89ba15a2846c5af0b5615ea845c0bb1c8d42261eb82b707f9421e15a8e30a10b13742515083843a0a7411d50818c1214fc389507f878a394283ec53f0fb141ee2258472a0e31a941d090710fba0f9c1ba837304760bbc3c787b4a0e31ecc3e39070a0f30f9c83bc37305dd41d632780e5091541ce26786a10ded12be24784cf095d41c611d837905dd41be3a68e5ea0db157c39f484b8ee6212a835c7fb094541462289050a0d3186c308858aa0cf01e408a50298ab240a2832c3cd0e553a061ea8e809fef20e433485071fee20da831c5571fa5418615e8fb8a0bf0f0405c81d1027204fc7da851500e6006c76c9025020e026282ec48f099e1af4251885f0e55416e3258686a00f0f0c803400b82a2002a82cc5450ae1414e05a9052a0af088415880e50cb20f7c14850558c721cb2829c0ab0035414606f8098a09f147423c504d8aee15c42af8756a09716a420a50499c4e1c3a823c7731001411616890438d4e407a820c53b0dee3f34387503f87ce386438850398a9240e281ec7470aed40ee2af87430ae540e638e81d5006602bc09c801aa03f0eac80f5037829a06d2803c547200d40d62a481d4a06719341ef828d00b20a42813c3c1204d40c610880e1051540be3cb8800a05b1f9442550078e9a401a815c74d0aed40a635e872aa04f15247da5025817240926b5c6331ad540960e8826504be04fc810502384be40862d58202a03f0bbc3c7901d90ae1c3a80dc3d9076a1d141fe90199c7e153c12b8e509fb70ed41578fdaa02f02e471f50158d4a1bda809c5471cbd40462ad84ed0ae5403e2898e98a01b13b474c500b8c7220e27d5c5831f5540262ae85729feb)) (q (ReplayFast.packedGroup 6 0x229e0e181c500c2006a440c59d00523b040f9482b80b6006a3e2c52b038214640e280cd018e00dc23947c3806a447a3e0c5c70bc91eae01d814c8f3f2874156c09f1299082e260820b172503560e082ad038203523c0c54307621c42305c0611e550ab643e81e5112d03ee7a587c1055903c6003860b15da03ec0788acf009e2c2a305c10101fe03e4562804f15c5035688588da804f10b44c6401f8b760352003c00703860714013801e8bcf21fc45480a5113d12760e181c50062006a095c3950716071407584870519009e017801a803f2bcc0038b7d072a0e0c12f8003045e447c0e0802d02562caa003c027174a001c2cf801f0baa179433d8bb8833b2cb40ce8b24803f2b4c579801f0c16171c215852b072a14841c581c50bce0a3424e848a80df011c0378f348bcf179c003401f96fa1f1430580070cde007c0238b6a803f2dac00f806b0eea382c79a8bac8c17009c5d245dd821622822dac38307160fda0c4c1890b2222e414e88dc8b230a6415088be831322d446382a71189043e2cf8fb70c5902762cf862d0b0a178a033c5c90bc9009e0038067031210ac5be81c3038a13042d48e73021e2b14566822f004e3d2c3cf8781090e2b1c04e8453081d043e1c18395038a070c0c484c11ce6097c0338b7d0f8a2bcc001822f090e043c44540678312070c0e280671ce6130656984311725019e0c48b7d00ce2b4a24ec11501d5019e0e181c5086610c43e28b9317422bcc78f8bad0006198c1178f4b0f3e1e8c3e18f1d055a09bc5b58f4100362ce401d806716550626579852b0a3207140e185911ce611d400385ab098206242f986290f562e4c5dc849d0e2a2ec20c4cb7d03122b4c3e28591038a070c7398ba110562e4a2c8cb7d15a60624001860b0b2113060c484c1174116467b28f4300862ef42438b128983001c5be818915a6130430580030bae001c5be8ad3031213042da86890cba1f140e181c51ce6006c01c882b17322ca42db88810bba16444538b9a95a31abc2c48630914f001c38a81c5038639cc0bf8b9d0dd22e1418186329103007c4138f1d110120ae00f882b104e3c743d588819ec6019c0bb877f167120ae7a88bac8b6b19743e2860b038607142f986710b9a16d478e882716ce16ac73987ab0b162e7c5a9849d0b722ec43488bb48f57070c0e2801b00722caa2dac01f1ec6229c0358177008a1dfc2da460b9e963d947a187a30086011478e8f6302ee1dfc59e85b5890e2c1a260c7c50cba2bdc2608ae90b2a008c30587771e3a39b441381f50b6a177457885b70b7210dc57d882b097229a22dac65d05c20e0c28c8f5116a61a9457d85b50b722bf42f986711056053c319460b8c1601ac0bb80450f5513060e181c50b5639cc00d8af1003a00e457284c10c16019c0bb87ab8efe2b9a260cf1d104e12747a88b5315fa2bec2dc85bb0be62bfc57586911d9d082e2608b5283132df4003839503860e0c0e2818904162b1456885a91ce6097c5668f4315ae17cc3768ad915c21c54338862a84172df400381c3038a1bcc37686e7041639cc41587ab15fa2e3c5af8f651e86011c0218bc716ea2c641978e8e90572bfc5b18f651e86010c5e4848716351eae0e281c31ce605fc5818b671eca3d0c023882a8c173d8c579420b97362e7c0bf8b9c8313001c37686e703122b64570817f15b906265be80070de6062437386ed0eee3c7472788271ea2182c10585bb0f5619c45e8882b179d1eae2c987aa84173c744138f510c162d4c32e820a8c172f245e5817f178d082e2e685f31e3a209c7a887751c161ddc72785930f561fc4023820b04d6121c32d8b1d0e622c6a0c4c025093612640c4860b15dd062644080fd1ec601ac0bb8189008e07045ba8f25164506260c4888183822b9457e8305029205dc0d0806d008a2b9a0c4c1c11ec605dc0c4888105fe05241828b4091033ddc58f482d8386070401c81468f57009424c840908a62ec42d3882b17921eac5e8482b8b4e1a440bf8bcb16ee1fb62f98ece8f7f10644c6477f8386029a3afc1f704bd1ce62c286308c1706647b1447b83860e2c1c8816d02ea06a419f400796fa001c5d440a7897605b2033c04502f6019a04ec08f01e6029a003c383072a099488f800715a62bcc11981c1006200b404e8b29025707244a2409d8a3214ac018847b0efd001e579812b01fa08cc0318007223e00741c1839504ca14ac28c84790c1644845d2803d00063d2c3cd87a31e3a121c0878b0f008602747c4460b8a56146423c80fd0466018c1c1839504ca045445d412b800e447c305852b0a3211e42cc8f290f463c743cd80fd0466018c00e8383072a099439c80670f7e027600e81c111762204890809d00761d7c0958b2a8e73010c39c47bf890e043a39cc487161d182e001800707060e54132852b038614640e28e730b4a11ec1198a1d1f3e115c5cf40078f7e447c00e80070e722ccc118859903e61e7c416860b15ae00c45cc460b9666166411885f10cc2182c569803122411ce61c1839504ca09ac39c852b0a32100c23d87ed15a600bc07f8ae88fdb165c00e823103e61e7c41687ed224e2bea3f6c597080617c433091288e73007459786610e722b14018802f15e22be45748597055a07cc3e0ce6d0f811ce63308233055a1f044158e6d0fda1ce4599cb33007a00c45664b3395a2) (q (ReplayFast.packedGroup 6 0x1c420b5c05702d544761ec911ca25f1904239912d806e325a895c3d90e924322894cef7001e325a893c5db0cd92d8e27e872c96370ebc58d8c9d16c544963b88868a24741547318340a23b1d2476751198a0a17fc2514ffd8b863ff2885c30521c53fde15183d30c723fda882cef7001e3522860c54f21c60c142bd50bf809e014c14542f7871e0bdc13050b58d7e1bda5c2c70107762e141308519060615ea857c12f220542b61dd86ab0c4a1762853c74f011542168349081979e162a54ec6bd1539417e32c846d0ba62f1a82ac2d30679413e1dd8145017e0742820c081207200b40e8503b90a237fc57f50398056020280cceb70e153ffe028816a9ffb171439f4feb9d2a3bdc1324fd5871e097a7dbc02b01053ed635683129d9b013c7664ecb809e3b2c0424f4d8c6a3d32335c5db0cd53e8e1e990289f3f172c79b86d69f370f641fd4f8980a6398a2e7c2910516173c02982189ef7156459e4f738c961a227b7c0c51ecb15343204f63874a1c3a7aec6d10e7d2da61dd8b6906153d5e310815a845315ec88a8229179d3d462ed86fa9e9b1adc39f4f4b9ee211da767c64b1d9d3d0e3a086b4880318742004f418aca192c3f84f31880a1172727c64d1c9d3cae22b8d729e5314448274f258e0e08941cd4f1f809e02125e4c0c517913bfe87e848a9ddf00d40654ecf8aca18fa417c0e9105d38760e182d51c393b260fb814306213b0635084e5208108fe0a2823e9d2707c41854e8f9cae0c32739cef7001e3bd2295c1c50a56122c20e80ea9cdb1ab41874e5d827a051400d4e4f83821594225854d097d386e1e589ba9bc70e3c1c0830c9a1704ec00d4bd1861a0c3c01c8200979f113c2fd4bcb85aa006a5e4c54d03b12de63678b78978f0a3402c8290977b174436d44bf8e063a1c29685d10d2e12fc36d47c58a3214ac3e28478977300dc2234ba183aa2e840eb4bb19cba0e6a5d6c0351e21016602c8218974300cc0654b9f85ae0e6a5cec5830afe1b6a5cdcb6906252e161dd8b849733192c3414b93806e105a5c7c05304252e1613082f185e20e6a5bcc6c90b152d8e3048b6296ef18d43344b75878203141324b738f6e43ea5b7c0351dfd2dae30190ac96d30e3c1334b6782b6099c11082ca96c7028c11d4b5f8c8a19242c54b59877a07525aac56109152d4e1108260969f0f4c8534b4b95e6417a576c55d15d92d1e29890849683155c7ff436f8b5a0dba59ec3d320a92be62258af88b230a7c2c84b3987ba430259bc1ed22312cce1e19018965f0afc7fe4b2d80c23a4a57fc3d115fd2ca62ae8f74964b15745774b238a8a190206ac56701a91dfe02f877e963f0ee485f42ff83420bfa58ec0511f352c6e1d7908096330f047da4b158a8e40ea589c03b1e992c3e02f8f40961b0e9470d4b0b9bc61b8437486e71b0d177617c85dc8b6f16b42db4b09877242ba583c54f2209207e030881e9607075c88d80ca95ff15647ea4afd8abe0f7432f436f881e15341b74afb8ba212fc2144af99a1611d257bc3c120712bce05c90b695e31d7435a4aef8a8a15ba576c48b0a2a15ba575c2a11d512b5e3a78e5895a70eec7f5830c92ab0e947f247f18fe2122a453c03b2095209e2a681d6904b3cfc23b47f180b63bda3bac5fd0d0d11ae232846b0a591a5601981cd1ef61c5a2eec11d0d2916de01d84168b3b12e436c45938b4e3dba23dc05f096e11ea2c7c05f08f712ec23d44c180ae05d2204c04f15ad095602a80848003000402a8255223d00060008ad284ab003c0158006841700a42ce81f28257016c095419d83ca23c2000c0010b8e2ea45748bb88003018c5d485dd000210ac31d806b89822e92000c0011749010e3998688808316a401b8eee800317740318ba903820714000801d004a008c57680cf04b60952000c5dd0002010402185928083177400080410087229c01b8b928083000402081c3038a010c7398003175a2df45b585950415010e5bc8b69033a011c5bc8b0d01ee01ac5bc8b150b1d010602080610811000600080430082102602d8b7d08122daa021c0010086164e5b5804716fa121c204cb0f01ee3b243f840438002164c2018b7d033a2c5420480430b1e03dc035458f8eea3c74705882716aa2baa204cb09175a082e023858e833b018c0958bad01da16dc3318b6b008e082a000c5dd0002067407688a7006a2ea40e08955104a393c7368409019a08b47418002833b121c5be80f7161d00062ee88a700662cac45385dd006600d42c9819d00c62ea40e080010eee393c736840912aa121c0018e83045a3d5a4aacbad1ea22df2000c18d000106760078825104e39b478e806b000201140bb8955163e0cb43bf819c92ab255409881f48813114c2048aed88de2e4a293c52107160e44293869d0e2a197a204c59308112bae5b78b731ea22da22eecb7d000e016c03085dd16d609b458745dd8716001c02d839500c20a2c07880630bb92b6601a8ad895d3167c7b94ac78b3e19f47db8ac695cf03947ae4ae59f4627ea571c5a9081d2b860b281b695bb067c0404ad98b56096c10040d58382442406a4ad78206041c0034acf805e236a566c10709152b1e33e859f0c592b162cf8f3091bb07042bc886e91b7094485a4819885601aa2e0c5c11031231e45b80a511a122e6218898c916b0e541c181c1038a0324066803504c1) (ReplayFast.packedGroup 6 0x45e6a98069a3da262a010c0210856106403481750eee045c7374cb389ba037c0718e5d077a159c0e8809b1e2e3a94659898b03d623e414c88fa996714c46598bff031a23e448188fb1216393e10e87138d4218243894d439cba0742696c6c907be34b268ecd1d13360a7c4454d1d85320a944464d0f988608d468746c983f6192c2b2873f1a860ef407280e301be2ec472e8b5903a2144c05986c9003612dc68e4d8589ce26326a1c64b0aca1cfc1de81fb1a5a393c07480e71a863612777d117131536162b2864b0e9207ec39f8d2d1c9e03a40738d851ddd445e0f688889ddf0ef472e85d1096e074436d80cb005612e40da8ede9b0b0ef43648d4385ae1a4472e83131dde0742696c749077a192c89d90b71dbd2ec61de81c10b123e4c5cf482ba0fa226a367cd431a5a09bc6c246c988322ef2198c29b11490c9627089ee83f7192c2b283dd03820ef438182d307360c947ba833103f6122c28a844f0d92094c0eb46c984560ae45d041fb864a0cc42b2864b0e820f7439f91f503f61b3c36483bd0e060704169839b0e922ec409e911723de20ac11551ef864a1594325844f09152ec619885650c960f7439f91f50d9e1b241de870303820b4c1cd91eb065e0a3c8f78f25105741a45bc81f902b602e476f433188a22ec2192c7410c9615941ee873f03f61b241de870303820b4c1cd8097066209ec192813d10550c9616983bd038247ac8f7832503a147be11585811f690cc60e083bd0e060f74169839b012e1d0432585650e7e47d40fd8749066204f48f791f31dbe47c605c8114a3df013c00d433183820ef438183dd05a60e6c04b864b0aca1cfc8fa86c923d647bc19891f91dbf159c76f91f110dd47e605c80e323ef076400d8513024d47d616983bd02820d6c8f551f38c9615941ee873f0d921d040e083bd0e060b4c1cd81fb23de04f404b882aa3e307ac44951ef85a60ef48f583311f6a16047c99117024e144c5ac4fb584023ed20fdc14503f62ec428a8b589763192c2b2848a83f70514325856507ba1cfc36786c9077a1c0c0e082d307362ec40fd906903ee02fc0ad41fb877a070438183dd05a60e6c0a28bb1047e07ec78b81d09763003c008827b01d602cc0e841fb877a192c2b283dd0e7e0b4c0a286c90d9e070438191ef176207ec189817f0b42055a8f7c00f002203ac0598114a3db261414c8982a3d70c3c3488e6ca27b13a437c4e6da27a39b28f4c55509593eee30483af1f75479e1d78ec09977005c007814c903b0f3440e9028989b31340e48cbaa043099401c90209d5b0d940454c8186ba022a2e1cead0b8632028f2cb3d1c6a2daa8bac6a322e90cd619a827ea3c7176c4c646af8b5e1aba54ac6a10d4a2a528f0cc9323c231f2260d1d90981478618e8c749efb006416c8f7ca3bf02fc09f81d0a3bb0cc41b14ca399462f4c07f8bfca3b700bc04051d98032005c0754fcf875214f47e751d784262e3c02e81b2a3ab0b1c1fe51cb8a9a04fc8e551d393ce078449e51d1903a2bfa70cce191d51473e1c38f5897930f045e450d18272438a84fd0d107f53f2e7e5909f0bb11c36302870c85df0e7c17751cd8c0a2c328e5c0c103a5472612b82c8a38f0e9438851c5a2ce3eda759c5d11d65470e2478405093d440e09891028e1b1a8c3864b758c422dd28e0d0e32236052a8dfc3c3073546f636184cf0ded46ee2b2858b16f2195439f51b98786189c8b98262a36f187c8b985d882b314440ac51b587b638da8d9c4950d39325664a8d5f01ee308a8d8c019002603228d7c019019146b63aa8fdaa3570eac5b54e41826a39028d4c02b0191469e2bf865aa34b0b641a051a38c3a166a8d0cdff2051467e368846c8507112c141848aa33b1a4436b4f5d87ba3d728cdc1350d4a0bba8ccc5c70b1544be2a5861d089644ba8cbc37f0681405624784a08fd3133c80a471780661fa438b45f78d22444c36b4287850e17da1bcc37905c608da8cac131197d464e2d59188a3230b641cd518f844238b48c6c261006a462e2d28202a31300bc10151879c52461671a9028a30716940ad51818b920162821c543026a410a8bec22122f945fe2bf86aea2fb417c32c8e36a2f71684357517987ae0abc1fc4e419c820bba8bbc013002e02028bac543203d45ce13282611e4f00d4793510b8a3a11d255dc03500660c2a550c3bf22160fea54ecabb153a2a8255dc6bf0d862aea25fc659097d45c61eb82b715ad03be6248c0901de31f28b7c6bf1fc145b61d0823aa2d71ecc11d5169801e051a8b3c015001e032a8b2c3bd22c1458e8a7802f061545860a08f59216d457e7828294a2bb193c7ba515b973e162a8acc5a50b420c428abcf05051d45562c485850db5454e2e986daa177089c85d5117905e445a8a8c3af055218143fc8c9d0e19453e185913d0401453632986570b15452e2c2862aa22f0a3c88b821100352e7e3828b9ea29300cc01a8310a277159489d87f10a2a11445d0510ba2162c1a2fbc0970bed451e5fe8c7701de310211fc54d077a08fa8a2c6910bda1ab2404c8090959450e249852ca283028c30385391fed44fe187913d1d3d3d6689e8f59061544f618585af061d44ee2b2864b08961fc289cc05f02e144de3c685ff08b6142424f4713875e08ec64e8712a26b0c342d58bd0a2670ebc7f251318a9618742bd4b6396c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c06351318baa162a842c4cb1405104e01b8412a1032d542144fb5871e0b5c8404d859f6a36122bcc579082108962c58225210944be2bf8428a1f30efc2bd50c1870e0df418650558032004c0654feb823e051a7dac35f0ffd011602287589f0b153c2bd4f6f8ace1d62022c54f0089002624380089daf0ecc76b47a3998e072462b447788623662127cf3f049e11da004c05b0012361415e8dfb0f460f5c7828e369e3b39740ea47a38012361415e8dfb0e9e0eec0108feb1dee17f465187a29b0b159c01087591b0a3b7a789c35b07c23c7239ac98b0e6a222270bc3bd1cba2f2c8fb4b938bfa00020fac4931e2500262b380090ffe07d40108b930eb2385c114c22911113cb62ea860e9e3b0efc38081c10a9e0e6c17a857a83eb1ffc0fa874f1b0b43a45de41f58ffe002401085670eb236142b38e1703e939c60b290549c2f0d7c0a08f40992f08c41178c5890e3249c4384bcf892a39b2415c82b11152e6e738840f0eca16b41884b93877e152c89791310c3a443a5a0c54f1c7e024458149678b4e3cb431848a390f217a4440cbd10b0e1ab243cc5a10b4a0c32438c87f03be21c23d1c8b311462d0445847a18d4222c2095c12b08211e261df90c08af300f45cd452b8af22222215c6bf12cd0bde1dd82f68817453c0d982d502e901b61df8045a22a15ea00ec4df10dd002600480450d0219fc0108567003a0fd415b82bd07661d3c1f69205192e01b42238477099207d60fa822983c624aa0fac89d0aae225444587d9113501b620c841b00b6121424085b101d614ac04b8bcf173e162c20585ad0aa205c4186401d977a00261de80450cfe106c24080090e9e153c2bd9115045217ec11282c28013071c02286810832106c215802105c2159c3ac83f5056e0af41f6860b17621b543ff8177028211f485b8ef52292007401a86ad0b1a002460c8c210dd23022004c00303ea1e843d187891e3a01b40048047026e32ba3ffc88905e707a447b412b877a051401b81d0808b04ac2428481008a38c41eb87f119462222022c045177908fe2a584728257011420c841b090a12040108567047e0ecc3a78dfb1d4a3c1409582f30ffe19ec22385a9162e105c0b88e9104023ed40a3811f1ede1c1430747ff9bf63c14095874f0766016c34285e11ee21ffc1fb838707ae47647f58147229d1ffe6fd86d90766159c1f587ff08e611dc28b8091192e3a548be47ff9a92154443c8f1102e23ed40a3811f060a46cc3ff858a82e30b540b848799d2a0992179c23f1bf6106400991391e0a00842b38ea5008a007436c84dd0ace15e460b8dbd19ee1704699423f808a21e20b8c39305ae385a022c05b0042159c1de8045028243a40e887591c620f5c77b40458ace3a9411f83bd008a1a142238b170b52105c23781d6808b08fc20c805b090a120421580210ace19ec440804502e23c343908ef682e337ec782805b07d60bcc71b8ef6808b12047b88b931bf613741de805b1e223bd40e8813d02e2354c0018c55182e366467b8ca3045e0112179c3eb05e52e4e2a6847285e70ef40e0805b03a2075c17985170736025c72e4881877a1d6487c854f027a2d6211fc5671d4a08fc0a283bd11021a142238b9303a122060a28013077a106402d8485090210ac01085670cf63dc426e90f91bf607440b880351aa63e140018c171b3233dc1188101008b011444050f983821d64908854f21f215ea908c1c10eb23bcc2a7852ca41f0284496520da2aa2e74318520b9576033a904c0b700353c4e16a8f128e7315fc39c52078a6a14cc47352058022003c075402180421d248fcd1f913153ed61898e971f693cae7958d78a407021c900c02b022147fe0198d0aa3fb44845d451fb93c6079449c4fed87763fb28fcc1e5125506760ce890103be24d20cec1eb033947d608f8782972716a45c94eab87763aaa8f9c02d1a16021a8f7c2d5062547b601683129c3f262c1a78988807f050c01f495787460e841d28956966f01540178084855b028c15642fb912a029443e42f185f60bc2488c70305a6387a47ac911069e244a43cc567166e23d444181df10f144ee2d686ac97370eec01b803b17353d2e7a58684a22f10a42c384969edf04ac3c14d1d85aa04ec0934bbda212224c0f2887c8e6b0a944c143318a6a14cc4fe422b9a3a0cc20fdc5350a662aa2010c1fb077a07043a4864b0aca159c0108f6f0d02122c28a844f08a244ec15c82bf1c2a08ac7528367222e39742128bbd0e6a327a89dc64b0aca008424585150e92385476f4bbd8e7e2e7c5de4f6f8042192c7b7874903f644ea8becbcb073544ee2b2848b0a2a38541b385650916114428a83bd2276076405c9116a277397402a8112a22f0ef42b281d91eb202cc1c382d505ae1cfc00d85d1084a1b6a7b7c7491ddd3d060dd81b3097613ca198ca2906622862737c3870e7d384e2c3857f0d59350e3108f6e9a5b0ef485b8e130a2a3d02010c74900423bbc1de80b901c6037c6a14cb387be45f2364cd5d1aaa1ba46a041179112262c14f8984804307ec1de87410e921b241c383df1a5a038c06f81170042209e05d8826822f0ef40828d428043037c07180ed077a071c1708cb302ee050485b8e131e2e02cc289830722c2006c09381a902be045c01091ed0eef134c524402199622ff46948047004210444c6842f1a99) (ReplayFast.packedGroup 6 0x251c097890e80a7014c06d4bff876e42225edcbff020203e45ed4bff98f203d45ff4711875e181429a8710a3a7077447b45998bb626520f9c59903e5469e8fc89928c5317cc8d386289cbb151c72e4ef38a3e145c7794bbf8b9a162a56ec055087e1e9c0438f1b03620d02357c05115b90e665df8ba7239e2efc5d387070a520e6428f85170b5e3acc35790f2a39f2ecc8d9c6e10dda2edc8a78ba28ba71c1438185d3065e1b5a7e0d17702951c661378a2a841f1a3c18f857d0e32083a5dfc5a5227d1b7e38287030ba21b7a5c8cf051f82207a5c6cbbf17221bb45c651318e0e1c1489851998e0a1c0c8b4c5d30da9453e38287030ba212e436a514988622e525fccb7f17f23cd4588cbaf090e2c42357c7050e020c0c357513f8e0e1c148cc4bbf8de61bbc5df46df89721b7a888c385071a1c0438183f70ead443e5d1842d172943ce5db86e91715430e5de91d3112d241e0ce890713ce077449e4ef38ae23bca85dc4bb034e05ba72ec3b91cb907ce11881f2987b08c461e48e5a17623bc30488e4a177181c30288e6a1630edc0e8506b8a8a397a82ec3b5057a0ff2812ceef13253c9e1818f269f4f01440168fa69f6b0b941738cda9edf000c6be8f6b85d632da7b1cc0b030a2faa7acc37d06fe12dc40f833c9e97078c49f4f1d9976433a68dd1391a353a7e00b9168944b181c5124e5d8ea218f22a1c5430ad2392c2614bb187721d441fe478587b21d5222ac8451ec50dc626e86a10a7e1bf424785552122204440985ff1c02127c387870b06e211543c24bad8ede205a2a8c2a707cd12261dc874f08010d2e1a583e6884f0d4c40e41f78dfe08743eb8b3c808b3fe4353906a8013159c0fb8021008a00241fa867f0f121d62004c1f7084e159c0108759001212242a84b8581ce42ea55dc2dd236529f61ca80010bfa0e0c1324a7b8046000a451c5472161213e2ac905c8d9f0f0481246c980ae3142324c05f218519161e690f2891302a42a783bd0226038c78e442783ee0114004874f21160fac0898487022a47c405480b30226038c24480e517621a145d686450bc21ab421346458b8e3c54213448995b2259c213c3bd1cba2f2c189428787a229ea022c009008a0afc8f881f6848f250c0ef890c83ef091c26640458042159c0fb86710c92191436483bf0e9e01140fb86710d9219e432286490cea002421380df050e0454244806d8a9601b2364c1f70cf2091c00480210ace045408980e301be13343ac83bd0cf20fdc1c38e5d1eb1133647b848583be24aa213d1e103ed0dbe25d91f683ef091c00480210ace07dc160867f0d020ae43648427021a0dbc752819d088e02ec8884427820a38fc0ce436f877e0564086860b21f20674354836f221e446c87180a9027a05642b384fb1e3a213c213805f0daa0d0c24284cc8d93159c00481f7058200843ac46ab970a033a242c1eb11ed11c61e683cb079229f20fbc009022a044c07180df090207dc1df84710a9e3c72238c4710c3a1c548a480ce88e31a142e38471047e02dc7b54471877e033c90591490d563ed2205ce5d16b107de0fb80211edd07de00483b30e9e07dc07180df081617f40008481090a04541fb83871576453c89a85a7239e11c474f440b801207dc072874f0766102c12380210d0a175c2e386c92116228c7a585e1016e2cb47888fb51bf614c426e830d0d3e44fc8ff86cf1a16214442b8dff0eda1bec1a89063121947fe47f81df12651b2600486850b8e07dc06f80e30766228c2f08fb5022a1b248e7ce5d2415456e43c85e88d9f26fc4ee86cf121544fe47c899b133e1b3e1a886ce9e2713a447c48a38d0a1d3c1d983f7070e228a685c3af0e1d2e1600c81468d930ecc08a91cf07ed102e12392128717122c22880ce848f00240108567081619c432786490c8a19e41c5835f06b61d64364811301c6037c1f08b85222a04548ff82471fd91b2620586710ace0e2c010835f0eb2193c90882871e2647e22a8c115001112261df920b019e0e1c1df803700da00d488a85190b66456a1c5d21108161224241800901be038c33c86710ace1b241c58af323f10e2e1dd8af30e9e38c47868387071602f42a891ff227d1b2620586792422002406f80e30042159c36483b31c6204541c38abb1a163d62908c40b23c319e40fb4f4193aa2bfc4f641f78226002201fc1f7007d39b600a800f019d2cbe7d18984899b1b645288a3f148e292452286bf099907d609d81f48817159c010840b0d931d6487491f8881700241af82c1022a044c04880e3081647fc0dd440b87660024160811506be0fdc1c38abb0226038c1c480911bf6159c3648b2f081613bc8ff8f40881747fc20546c987660024160811506be0fdc1c38abb0d920504579914e8d930ecc00482c1022a0d7c1fb83871576044c07180910e9e033c364825b23fe0c2a364c6c90d0a21e47974d859312418c4cc46c98b0e47fc73640f78aae1554502400980121b2433c81591b0a159c07b8ea48d931ffc010856704521b2487487588d93484432786751b0a0024010835f1bf61674183888913121b2407c91e0a42b155c44e4c93984203d4649405d80ba3142908d2111b0a484e2b38ea4a42300240ac80f79c2a08a2079d14701ee03cc5e9484f96aa10944274de38b6e378a6c2c7ff1b0a06ec0a08228a3ef017c2145139802a)) (q (ReplayFast.packedGroup 6 0x17ee30688bf0c7e144428e8e51070217ea45fc37d0712394428a85fa917702bc05f801a81fb193439f40f3a28e03cc5ec80fd1865218605180a112b11fb63f68d830dc636423f6c6e50dd637823cdc8e5117622fc30188c08ec313748f041938ec22fb4675819319491d863b08be5030e32da3b0c17d02f6302238ccf0524bd1b7e00a800f01911b6e22d850909411b162028539094d109e1cf84268d1f0a6475446558d4a213a2cbc5970cbd194635284a28c771b34363858a8523088414882b1051638b43f6825e8c63157c3a583d90cbd17ce2b1868c8ba7157c2a3865f0b2e18fa2dec6a306a6115212cc6550ca2162a124c24904b20e6a2ddc07d00ee006a2dcc0910066381a2cbc5cb1d1639422c6c2211c6e0df413044998be62efa206c40d018211d2239c5450ae9113e0ae816115950e5e2b2844f0ca2122a175c6db12221b52174c0370082105c2d6857a84630ae4147404d809a0bac1cb8473131a0e641c2838d0e060e4c2c684b706de12ec19f857f21761264589830b04620ba45198a3d146e1b145db458d871a0e4c19e86df21e511ce0268473072d14a68c289548a3f123c022c53b008911ce2ea8393071a0dbc5c842139cc60d04109439785d601341cb8ba30de611cc1cc8393070a0c2c380863288e73ce40138b86872f01345c682eb974e2eec66e8ba7009a2eec1cc87050e020bac8bd91110cf60e5c0018b8b05ce2eca1cbc399072e0e14130847314290bae1c2839310f244fa174c39905d62d345b082e916410bae59882e705d62c9a105c9fd075e268a0aad271134d03ee219898c809b26340268ba701f62eec0aa8b7f07ea3bca0aac20b16fe05548e782310933452456a41558a52147c0aa848a84631c14380913a84172dfc1fa867917d503ee10580fb0062412c07d8055041603ec01885290a2e0e4c292886101b602140938411159611e207dc2971776013410580fb046211ce9248baa84630a5c1cc8ba700062b540118e830f36382c2398b6d226216b41184473808e2fe207dc29708e60e6438387050e0216a431d862b0c6219743388f2d174e000c56a8af5175e2db407e826f01f511ce1cc8397070a097c31d9240841701345d3820b0e0a1c048d98e9b176508c65d986e108e5083e0278ef68417082c1cc8b51172e08c41cb8297070a09844c1420b9756083c10585b90b7611ce5db85d316d9083e0268ba68417145c294847307320e5c14b838504c2082c887843115aa01540d8820f08ae2bd418fc02b010d083e14b92491439082e1cc80030cca165c01482311e1d01365dd87070e0a01342e4858b0bd62ba478a85a30cea1a045bf8b950e0a1c1c2c5858d0ba62eac5d98bb70d1e2ebc1cc80030be216f43b0879b041501365dd88310b8e01347b885eb15d23c54340820f17022dec24c8b82841f0e5c1c6828d0b8e14a47b8820f00aa42040698ba316222db413784e11455083e1cb838d051a0e641c28261172a2ebc1078ba3085e2b52107ca1b16ae08c438c8b70809b453c1c9838d04120d1c2e38399072e0e1466e8ae91e2a17a45e382610b1a2dfc18f8b5d16922d6c5b28b3516c209bc2df85f1009a083a18fc393071a0d1c5b68a1714260c7c5db4a13967e284c59d4a17944e285c137839916ba08c45e24a1384de08c45095277805a01440cf8082a41315fc36a48a788f2229c733485387620294429422f871e0e0418540fb845e03ea5f5c7010e061d5a565c0ad2411211e059884692272b2c5f1817917d5243e93a891306a6243a93ac35506ae28d24a3c131128d1fb62d587ec8f871f0c0034f0980263c22939cdb718aa115c6cc5271925a077c47c526f880a367a322c6bd0c891fbe3fd87eea4db1a8429d884e852308841588290a4d7487c59e52698abe1a32933c3dd0c7d49961d881caa0170a8c1e9900a9e670f54799526386b239d2930c5571679497e1eb82af1c6d497605c825ea4b7487c83152598e8a1c7a799c3591e65495e8318d679ace424284fd09f011507de1e981f6a4ab1f3c26990048a871a8c2a1525381ca0a3a928d0050e21465e1ea91971d01493e1eb82b707ed49361db8e80a49708d41178d56969f181c5a74b5787322d5c5a8849916c149261cc800304622dfa920c3972481491e05e8474a48b14ec2478131008939661ae87209b2f0d7c90c4d958e8a39626c7cd951b2e37bc3728d8e9b2f1b843778d969b2b36546f986e91bd9490e15d8fe7876a3f9a920c39904c148fe03f8112a47b1d547ee4ebb855e3aea91dc3b707ed2dae1d28b6aa45b0f7c9165239a122392c4aa523780423b3a91ac61d20fd48ce1ac83faa46314f4917c6a51c492c0e2a783c520fe100458145d98786187c2ec4b038c3e2c0a865c74f0c3e432a916c64d05212d4e30f8b5283b30f140ec52278766489a832cfe120c9437e2a690dea4571a84824c3a52091389e1d58e271ff148a622b8c5ea44f0b4c1ac830ea44b0b4c1ac83d50679488e278898ca4430c4c0d7830ca43f359c2b44e43855e390a90ec38907ed486e1af8ed69d770f5c75d52198582022a86bc54721ad082e118820aa0c30ed48305217845e318a909c5630a5948461608c809fa745bc7e9520b8aba14b2738c35b1ce147fe15a8dfaa3c31a842a147938f261fec2504bb987660ff2193c02b17710c8e193832298f315fc2c2862c928f) (ReplayFast.packedGroup 6 0x15a4283850508be425c5a3528f8d424a361a88fd2a51713a490f46a78d4e2222944c6a52377418c35f834d1fc11a9e77786a70ffe413c0a0835f03ea42dc057801b02c601540d946a783d23bbc2b386a711f646ec48590cb20363bb4944890ca37737dc0f4890311fa14cc3e7885b0f9221643ca81e90ace137484885070a0a155c022890d223a04a477690b1013646ea353ceef23c21a9c943ce3f015e4a1a944c5571acf359c9305287a1c604e4212801aa007400c43446a7932e37dc4c789870a623fe442d87c910ae1fec35384dd2122141424f84050f7d4a164e984dd0d4a1f3c5df88570a0a1fec24f8405131a13bc6dd52838a0a01123b4c365247515f63b4857ca5032ccc045855d035e15ca5d3c583174d3e0e1ea8e771f060fea93fc017001e052a7e0c02d1f8149f63a68b02a25b44b483d527b89c21a9437d5279802e10a21b6c7b306d949c63528131168d2af605186070475185631286150b152a6655586bf15312a7e55e86bf153d4496892872aa4c7078c49d4b5784422d5a8a9c3390d32454a92ec50721211cf62c1873c9f5f3ebc8b9525989e2416292bc6331ab5477e1e091de993b1a9c4e547f9993a1fe2925c55724ad2c4e3018b12a4931f248484e359c6a3fe2920c74921dd486e157921a96af19645ab925e92fb0f7c91b442b885625f2126c241049a0e6a8a4d149140948c60a081b694df180c3028a6ea3c304fc05f90b0818f031c5b34463855e193c34384630d1139de3828e76a3a70f3450251cf94d22ca2856d0ad082947363278b25087a1a228dfc0c3105d2d9e591904b1cd1118e15b85fd0002167c1da8b670442118c92f86110b9201642c58705064546ee301845ea36701343c151af8e9641aa8d1c44b232318d43f8518987ba45ee3a38ece9f23167c7c851799ea61d94419516d8806127a5a8c2b316a1453e2748b9f86aa2e52175cb9f05d5452635f89d8866f1a8c19b514786a6389a02ecf3300ba2d926cac3d91b29432e2a790caa2773f94898ce3520c542b60098496844b176430f90ad0d522d7c11285df0d0544be70586828d6b1d2c35a4bff8ea62ffa11cc09b047144461ee86d120f1443e2d6840e8bf7190c2fd50798aca41e203bc0771c7e030605880c1003543de2d0859f172143ce0a081f5216e211c0b180730369165e2a78596a1770f643a4900aa0f3197c39f864b0eb9386683e82991c31165e2b28596a0bf05740b088469ffb1af47fe50498aca0c22174c3c50a9e0ba40ec803b0b6e105c2d48b90a0730154534500b8582396a7fec3550ded3fee2ae85729fdf176c37a47ef8d42214a250c45b0fde12822b9c5470ea215ca7c8cffd0bc5383601b8e0c9efb151c7be4f8589c226327bec74d0ae53d963518299079641227abc411081e003c8974f3980aa020a79ac69f17213cb63d6883c8ba70f7c2e94f0f8a8e1d5a404c6bd101240a259cc2d306b62ce275cc6a11d710a4615882909de701fc08a4ee180fe0432754c6030f013a6e3a585769d1715242b84e3987ba174a27fc3b31da5129625284ff094d2e1e5c389309c5f187c3a0907e8c27184c2c54b97878202e45cb4e2d869e0d441a6891e9c17016c40d4c978a8e15ea38bcc970e2d364609c88469b07015422080da9a7700cc8d781468aa30e842a84d398a6a3fbc8314d298a923eb25a0c3c516810c261ec83b90a960c2265cc2270131329e1e081d696c70e1c7174835906a20dc6ff8e0116c530ce081903897f33e4431e4be78eda143a57ac54b2345166e57a859a97c70ef44134be18c5a2e425e4cda31b9210c46114bc581763d925dfc535200a3fe25ddc85710ba1e3c3f29078961b0d4c1d28b0d1d420dcc71c4bb789e23a6219bc35320910cce69c87151a75023e19b833307350036024808f00192ece38a8592974f16243164ba38a7a04d42514b97856638b25cac5350d4621143e74b91878a3e125c6c35d0db12e2e0178d80970f3fe44a04b838386414c53e4b818252072a5bdc92b23a6262a148c3db04420a2c108870107860a4482981c323210a461e1870107b6088453e8e7705211c5e9258c40839b073438b46cf95e61b3a124c399049110362a6840c90a715044294b75826a48c25a4c2bf16912dc60238f348bf71d042fd46af805a1aba5b3c3b522f103f61ef80fc96cb0f549314b618b4a46225aec3852481228e1dc88a296b7070c7be4b5787be417a2bccae30af108965af822482e30e440b8424f84a2093a386c3a70e190a0e140828296a70a9c8e6437987ba46ea1b6c36d06f10bc61cc82f08d3b158c2cbc3b907b20c2216dc2db0d390c263a2859724b1098e1e282630c4e03145e4830916cd10063a0840096a308845ba45d38e86174a5a6c3c30c4e3fea5a4c0bd1ead2cfe38091be96770f7c1cd4b3587824972590c3df16412cc62788576964f0d3c40e4b218cb20a3245fc3c3117d2c4e2ab900a962313ac74c4af5877e1aca519c55f146528f62af90f6946f14ec35084cf08a928ce3a38aee945713ac2bb427184ea09c46944a278aae1cb20ecc54f03b1286e3a9906a942f285c0c8819903362f8a50bca171816063c5f34a17832e063465c4a15942a285c0c0818d194d285e50a8be702f22fba50ac191033206145f04a13832e0604676495990b221743db87e522da0dd41f348e59dc23a6245fc2b316a5))) (q (q (ReplayFast.packedGroup 6 0x487c3944ac38c122b0a06dd0b1022a49fc06d44fb876e02e459a902121610c16583854f0ac2402c16084191a420f54045911b09f60c140a58ef90bee3e3a619c38915ad2e262a7869c96b7388c17e4abd8146483a53bc9090ee6242a52fc4e9121909c653c89b084df0ec452f426d84da09c463b826f18e9297e1d58930944b077c4a049e18c0628924acc4051369230e27488fa90c3218444380a5118509b66ac8d3704da3242492c6751a2d24861548abc8b23297c076859088673cdc21944638ea6118a48ec35f246113fe1ea84fe9237134492249158a922eda21dc43b122924460278c32901f0abc76b42f18e4208841eb82af14fa0ed417847f5874225623ddc177128d1e2e1e589b68eeb0f2c1e689c08e5b0f2c4de4669877e445431e45f58c06471a190c7010eb641fc58385a70c5a16242fa8f4e83f7181c334416783f607ac76f819d120623ec0b3890b064224342ab92388643242c2998567222223fc1a7872d11f20f0458c80b903a2137435084550d6e3a947af4167920614cc47d8e3f202e23e4190890d0aae0f2c2b385f311fe29ac0b345f3869e418c6fc868e864323ec19088ff202e23e414c821d074238fc04d89030be60d3c3a0868f12121f74303916a8d1f0e84347472d874a3862139c3af053a203a0fdc56704e63b7c0ce878b03f6444488687590f7626cc4f189eb13da13a41e987d90ad226844088813102e37fc70089e90e5a1a8415f86350eea3a9a3ddc5670eb244340fd8925125213743ec85691236204c1e080b90bfe38040e881290d423a9c91484a48f1709cc0ce8edf0ace38fc190910d09ba26cc4f189ed0a660f4c2b488111bfe059e2b0872b0d6e1094423816709263a942634321a02e38fc1e287010ac207041ee8f5d16b6388c48891c084e724844f685670f76240448381fb13aa26cc4f583cf06a213a437e87f50eba192c0108363138a24746bd8b890d460b441d58851203e1f443c5817904e60c823fac9e313d61fd44f48603102e18bc6e8481787821dca3fac725097236fa3ddc9211dbe159c48089070a9e38fc80b89b313c627b404d80a9134213a429985f30e8227a4303829d102e15a4283845f0fea1eec84183a714ee271240bc8170ede449c20c89e08be738fc05490170a9e41fc58385a70be618b47a28a77884a102a2f9c7250d8e17ca334c29d0cd12486490853313c524865a88a7712412d464ea8a7f89d229e62ab925a94ef155c8318a6b90d21f248474a6194ee180c53c4a5f94c229fc1548a5e94c30a8c14d8a6a8b230aac2c882a514c108165a88f3883b3081401c803503b12d460158b50893315847f84433990612620b9c957086605ca94ac001252a29f26edcb0b1bb548ce1ea9232a1ef43dc2f1417b984634040bd8cd0a53719946e84d8f9c26363a94cc6890d0e167c20c84230bd14a5e2d383129ed70f5473b42e785ce3daa374c6e90dde37528c6c2af04420ed48c652958bfa22d2178c2f104bd484e3819212a307167c8c14f3b8a223cea76cc38f024e3b62925c5631eb9378e7a48de28bdb160c2f646cb8446026216dc4910d960b6a543ca910d7e2a1a8c6ce4324960982778d18d04c938ae2bf8e2a8e33121c38c4d179906345a6e5cef1252a37043318dcaa52b19843328dc28f4b070c3d24fb39f66056a949d04b1ccd3d7e7af8f22a5234764902814a8b5709942d5825e8c8f106402645f38bf618ec2c586470be510ce1d583a912e510b6219842d182143be2b190eea50f43b441752859e1603422bcc40f0b5a15e2517c2ab053e28ba925c0351a91450e23f84b4a1db070c8a150bd806200ec0da44df89be2422716cf3f2096099a59dc70304422cea542c3c103a905a60b48a84923b27143e789ea82d338b448e400582d2001248ec35706a62472542ce2d12420d545424a8d8d4a1a8454650a786a228fa653c8bb194d3c8e2898f22a12f0b4c1a34fd38d42128a143c3cd07a60a1a5a8c02d03b1185630a8b9084c72d44131415f82c6057a7c0c6250d652f1e1e085130926329c0ea80bf02952d5e15e90a6894f129c11446a7855e39645ab45afa1da218a253c7ff0d4e159c2d784a7055e3f6c72c90bd1f0122fe44a889911361dce26e9096894f2f1c2d791df07821a9c1108df70382224c44a889909ba425c44d90e31c7e43a40948139013602bc447801b06a61a9445f889d07be129c59f8801059e1dcc1774bc78b5e1a9c5e38fdb1cb23f4c85ed1df250d3f4e15785671f032d5c3aa4bc783da16bc1e086a7044237dc0e089e913c6137484b89eb21c638fc87481290136271435288bf13da0f7c59f846d233e3e02253c4dd0a62129c2028421131922fe29885670e4e155c3ad909120fe204c2fe90bc8b5f16bc77790cb11361a9c777921b0b5e2f1c90a88bf11ae13745df48bf8d4e3bbc90d8e590b5e223c69c88908b5f1a9c5e385af0e42486c72c90cb069218cc29888bf13ba492c50848bf9bee22fc94289fe917f155c26e86a11fa62efc4e145af83da0f043538bc70442070429884dd221a27b42b49291102227ac6ff90e9117e187c8318b9113aa16bc1ed8e770d652f1e15982210ac60f7c32680fd1eba1b345e3529183da137429881c10aae2efc2b489c5102238546ff851720c61dec4ea415f82be006a84bc5330d42180c753885710b2216c3fd87950f92) (ReplayFast.packedGroup 6 0x1f52251c5331356267448b89a884830f64455884921760edc251824109d31d1455044a3934a212485d8a010c0e165c501907d10ae216c3fd84e90f9214cc2b487ad0a0a026c8588129193a128a535c153112125664ac88930d9a067480b89eb06e227924acc0db20c2133480d83b5132e1dcc4ca4917a00a46aa120ca010ee6280a117c241045d1d7e158870307be387411083bb245a40cc06e8b8320a61d7c8be48bf86aa23323eac6a52205036e0f580da8ed30e3c1c0830e86eb3be48d2814a81b71ffc4cc898b01b6155c299837509aa15a44088dff0ed10dd636685330fa9036e24288bf0d9a159c06d83b70aae14cc4ca899109aa15a44088813102a37fc3d9876d24c2261415a8fdd1bf61d5471f898301360dd23eaca7f13b10dd63038987074e1af481487d506aa44f41ba86630475036e1ea90170576036a45fc98b099a0edc3668567117e13ec8b8924f0692264426a89590db205bc27b89171422277435e81531a05245e53589df122e26b2535cc750d7a479a4acd171132e0b046fd83b709aa493c1a4895914bf1af44cc495989f62e7c8f3899c917f22fc4c849178d86479a45fc4d50ace22fc36c816f122e277c0a986c3123313dc68149178aaa135429988c3a43e1be657f86f8917f0b041ea8dfb15ae22fc508891b13a522fe1ea923b069237ec45f886310ca17fc3b688c313a2123c93848c38d7a41ca45fc8bf1f4626fa45fc4d50d7a3e8c5cf89ae9093077c49d48178d86277a3c4c1530d7a277a118c0e304611be67d189b08d9b00744c746c78c0e2ac200ec01d11ed1a762b391ac846301d408940db8eaa396a00ec23101b600742b181e91dbe21c492083b7171222fa30fc9a90c12283200ec231094e07a44458871242a3b7c44e853301b6007453f87d91122226c71f911b0196089c26f455387b63b4a118c1eb046112fe20289c6862b0e844ce4291857203948ab4231852208c44ea869d0a66036c2b384e906a20c544f48b5113da415c578846d0832268471f86b7131a181c04d85db0f5a212437c431581b608c434e8291062a27541a884e90a662d442b489ed0aa60f7c07e8f43246e1adc4f58b9513890c564ea81c10a6620444098dff0f1a380483189ed0ac60c544f4881713d6153c71f901701362684303845f089212fa18ac56301fa43bc36386cd0e821e2446189ea852307ac14842938f4a052a148c2930d3a08c406d856709d20c5430f8290862b14cc2b3861f0eba0c548868568852707ac409869d04620a4c32e8e0101b6159c40b829113d5205e83e881713410a4e11880db052627a2461d07d13410c8606e80e100350a461ed81c101ca467c14883208f1341a45cb469d8462067230fc0db05270ae4072811302221064212831e8463036c1eb82b5090a48ec118861f052638fc5c4809b09ba1a743c485fd0f5a21a46c24769a0c62622149c4850462187c06d82b507ae396c2b3875501ca3c14149469d81b61214118861f07ae0ad43b4461f81b60ad41eb8e5b1bf6187c88d90e324fe3da420c80868c3f036c2b3919f0ea908c606d83d7056a121491d80e50c9e056420c81130462014c69044fb856a088427d80b905e109ce072829082cf155c3ec40db931e059c06d827310e22e241db861f121644743b98a5e8c3f07a41db911d117d09ce06d816704e61a742a784cc88bb0eb405286070c3d09ce0b380db08ba09cc26647b9a24e2632334c6331add09ce85d891904e6245a22ec0db02ce077c22e869d0a9e24aa22ec45d132d187e3d687b9210511760b380db090a0edc3b990bb13290c161d7913a83f722540f4890281b7263c0fd89c103f6187c0fd88fb060a07ec4de81df125e036c80b899b0c0e38fc04d85570a66230c2b488130f1a117420c895881b707ec2ab89bf01b6266c46187d881b707ec0b381df125e0aec06d41fb83f619a44864a5f8ace237677688988cd3155c29988dd03f60c1448441fb860a07ec0f4889d0cd2059c5358305141e19a480b89ad053a181c71f809b14be1eb441e91270f7d1eb629987c90f5a4262535ca11141e09ce1db877283f7155c0f4830503f6129c44c8b4f111507ee13985570cd214cc80b8a6b24c218e443388690ede1f240fd8f130ad129ae182899489bf438c38083b703820f5427f87a5238109ce0f4830509be129c44c889b04e6222a26fc5570a6623741828a0d0aae059c33485670eaa137c53587d9135129ae15d8e5b07aa1a849468a408cd30c14334890d0aae14cc48488dd94d64982334c1df0a6624fc4a192610aae4a2a139c63904e5187e47d81e91119036e4618557137e02e4350928d13620f546fd80db24750c160b38b350e9e159c30f830510e22374581854f20fe2c1c71f80950c2e183424cc499084619a230fc167166a1d3c0f4830510e2227400e8b070d3e187c448835122de418a30fc74f10e241fc30b8e3f1606024c8718b0703820ee47c1430582ce2cd43a78567060a13322ecc2c10e9e0ee42ec861f04ca3c9c1304c758aae3c4c947899e966b2cd44cb89990aae260c26e87d8966b059c63a84cd166a243447f84dd1a2f155c8019062992323fc8988fe298eb059c2428b35094e02e485882bb18ea413c09e811502223ffc02780df1c2d31d625382bb09f60d941c4923a966b129c05c82bb076a0f546fd83f701b7106406d47298aae)) (q (ReplayFast.packedGroup 6 0x24ca0f8c1f1094d04ee1c38389027630cc1324c9190fa24b4405894096b724b44a1893f07a620e2589cb1311160a7444c4b13901626a458989ac8ed70ecc1ea81651f3a39c47998f8900110966089811100e62b2a059c1f5028242dc05480b3108e057c03981b283e30aec04541d78c1e190201ec45b130a075c0f8898f06be07d41d9825906be159c5ad803d0eaa1dac045403d87660d7c380803c96b70d7c1ec8b1f1c621dae14b82bb083226342cc8997132a260c11bc76b0e2107c6253835f07662d6c44a89a303c60a6c10e893921d2050485b89fd0416026c7f2829d10b227ec3db912b046e27fc0f8913b1cd6275a5adc47d045112ce7a5889888eb226c0f18940872301e47a142599b2e0b041fb8389001201e4039801b1596414201ec44b03ea152c12c80e301be2b2c00d8ed308ea01e401e81b303760c2c1c884b2944b16e40dc471f81360a720ebc45b130a075c38f84dd0d9a122484587f905820ecc7dc82471bf6289464888f0944b155c0ef928f12651fe6512890a8e3f1b3424483b3130a159c253852b1d26391c0e0854d03aa1c7c3f183d30ac2112c3f88635144e218c70091330ff11c7e1d9870307b21d242b1871f16b60fea0ebc1d70d9a393e84584cc83af21c425386cd0766159c2a68e4f03ae026c74988dd053a1fe647c81e911150a7610e829d0ff21c42749c90b03d2226a727cb890fc6155c7278d671131393e2ab85671ace3bb23f1c89d03d2243211ec85110b21f443db82cf1d2608f222dc16313210cc6619904e844b002411241639316466c4c281ed08b646841988567234e1b341de814103a21f8c0b180b9094d058e1de814103a2026c1e581f51c9e211c039816303660d24034922a9c9f08ac727888a8fc70ef40a081d103ea22544aa8af3108e21744d1807302c61f940d983490d1d116e8d0833107961b340fa89fd03ca07b44a0889b077a05040e890f315e6026c42384ef135601cc0b189f307420a640d9840506920f9c3ee87e30f1a1f2492e845aa34347e487486cc978b15345e280bb2525467e0f2893a904b02f415f8ef31049466e2b39173234d45fe48b8904a2e72f8c76f847d17790e5e0fa90b7084a211a12cc5610e02152c12c8396a2df45bc1508299135145be4f4829d134145b626d916490d31eb4434516b85a60ef40a090b720be18ea8b2c53524a144f61608e31070e0d7c1d99160a263385428b814103820d7c1d983d505a649341268e6aa223134c4c85103925e078c44650ef85a6059431d50c78426489285dc567216b2f8c4834a6589a629e234dc58722fd0b7e34d82de8143028404f8a6494cf0a8c14d8a6695331af454c4839853a20e246cc6c311b142661a890b4a11f46844084aa58d862a925a4c6bd211d28de1a78a368e53134c35e87289073155c31c86071071209605e8621104a2d22847c6390e5128de3618a36a11b1a7c8b645f5a00a17d271dc079035638ea39ec73d092d41c60ae91a4a0c74144758810c914f15344534c17885a305a06cc37f01b132f6009800f02e9303e607818d197910b6216891e82db017c0b6407580f601d400d4ad18b4e2b42827c2230035411e109833c96a32b8c5a85033839604a4810c1b7036601fc2794ec982c205748294c3383ea1094829413b87861c54764830d061e096c09d8223003601cc071810a8bb31d3c90c8c330bb1212e7af884b24f5407e15d8e809fe302f43138ff0a02b1d3c6cb500b8572193c9295003a1da2b2a11fc44b047d3fc62a586409eeb0d6416988790bca019c2e28b6497c30eb4863463ba2c606ca2c4c58917c10e5e22583968a4f2dd48238f5e872f43b47758433084a3fc212cc5630a961c042258f7521da0e5c2128acb08f22be412c863b0922149c9094fff87c6469a7f0c56501ca3f827f8cacb0c81229e05d844b0832229a036c62300d93f8632c8f7483b30f142a7908d03b13f4e35e8fe11f4512f60d984bd03751b3e15882210d9d3f3e072923e9f670f348e84f8f8e2a44d27c1c10502b13d7e1d4919a9c830ea47e786a51c813d767e7902f16e93cc66fc88429e5b449c7968f309e9f1fec5ba4f4380e6006a79cc2d322c93c9e3f283530aa13c4e153907095d70d4c5754ed38276050c00d4e498a9e385483f8f61160d088e111905096d30c4438a8b68895f156435e84af1c923f92402c5590d7a20142574ea796ea40bc7e84ea58a8e1d442ba4e7f891e3f4a294c3cd0a51388e53481589c3b192c39281590d12038c73f4b738c122dcc83e4e198c1241f40528b7396e6216270bc5391c4937e62ff8b74972f3cdc24b485fa052217c5cb4d85a04e2dea6acc6a3161a43843fa4d378d42389264ec5390ca931d6705848a958b1a1c562868896f32de457e4b9f877a2d6409e884703ad2e5e267901496a33d2413342f785ee45ca48fcd9b1b6a10bc60c48f391e604d448f4b358b8e111a56bcfb3071e4a5a558c8bb0e39266e3618b9492b3054c4eb491781b6263a397c7550b211aae01986aa8b230edc7ee44e982a62752251c3d30e5d06262c88188890b26f4153899a81b707ac06d424186b239aa06dc1e912b2262c06d86cd07b2090426a84a3090a13a41d98555223a245c53fc7d9132d245e4d587d58ee626a2251c0db090a165c36680db0482155426a911d094613542aa85330ad21f6440989d10bfe) (q (ReplayFast.packedGroup 6 0x17ce50889dd13d617cc83a898488c304dc22686a921d202cc4d089ab074a11821cbc4dd089a43a409b86a908fa0ef41cb80f704ee1dac2b4427784ee26aa3c3c78713d91e6635e88168f2f155c886878783ca250a3c2c93f03ca27a2226c0b323f10c6665e8e6d1cca033a148c9eb03ca250211fd19f13c905564f181ed112904de0598eee81bb037444381e511c103760f181ed12e902ce170823f01b60ecc18c91ff026e45c4148844d21161b34059891701b904de11f83b306321e143c381372116245c53b8902826f1e143c382e1047e036c18c856702aa1fe43cb81370aaa3f8448b84070fb2240a3cbc2e101b63f84366478585c208fc06d83b306323f742b38755089a439c3b3c91711ed113611f84cc86331ffc11fc23f063211340a090b10136421c89e847d130a0ecc13b829d1329113618c823f0e120ecc226912b05823a040e583b1097b262489d899888c330cc4d6444d932a08fc18c898305c2421c00e89850e220a7442b87fb1256072469b43198452050411f835f05c2159c18c801d09521e64226891d036610fc27943199c2a14440a090b108fa1c241af83b30ace0f5c9278ed708c2458479c838f04ee12f426e8318897b155432c915f13220a0474382951e2e12f218cc3190fb227ea18cc7112492216a13bc9a90ee6268a11fc23f21d2265a11fc98306be0ecc17085670452421c4c2801d043a12a42aa84dd047e40548959219058225045088e81037a0eb437f86bd07a63e8c36c89dd10c621943b3880721e2054418c87851b1206b4004423f847e1e1c4cb423f845213744c1899705c2421c00e848f0aaa12a44c2835f0766159c41c82d31f3a3e3c13b893f141e0eb47d1886310ca1e442ff880721e20544819823f15c909de41c82d307663e741af8f8f1e8e0a5c1709087003a123c2aa84a9130a087413b894316260eb43cb427787a62cf431c886510ce201c3de90f104ee054410392248f2f159c4ff854b0c8208fc04d844f10021e5c819483985c2421c00e848f1072283c35e86f910ca201c8f4483985c2421c4c2801d0aaa49ac4cc482b8c9600843928f83241a1a1a3eac8451a1519b633690908f3f02b412c80e11596419c00d479986be3ce2230c35f0766493c8438461213d08fe2a5857b211a08fa3c3c2e107b22c7c3a2835f1542036c7f988708cdb2eb4336478586be40823b5c811102637fc700875920fa275c4fb8aff13fd1d664ee8a1115fe280a2b2c0e50ac91c7e0398bcb22c51c4e5308a728d530d6c8b545cf889641d22b2c65902b114367f189348a172af43cf44618eb211843aa44df9cae2f4226ac56712fa2bc2230c3b3249d113685b847d20aa459c0ba44078d9a134c8bf40dd81ba243481d88fe85230adc7dc42278c9e0a4206ec903121641f447c40ad844e037422680ad01310f1e2e7811280db15fc2c0806c866329ac43742a58ac2112c943423d8d5245320f8c2a5144507be01791ec81b700744c288f703d2036c0f78331047a07c46fd4331922e036c727856703de036c1d9823d07aa0d641fd8755122e21c43f184df1c8e438c1e98e79025214c479a884e847b245c06d8e4f09521b640b784d503d2159c3f188910d7a054c48c41ef81b60ecc0f481ef1f7207c6160888883df036c0f489172092393c2b388dd10e23a4c6fb8e470e3e222a06dc1eb0ace3b7c85a80db13c506fe1d9923282771c0c2b28fc6826f212448240b3a11645fa00ec01d132100f63338f4d0de9007622d8985007a04ec229801d22560d7c1d98985026e40546cb82c11e8e0fdc1e3833108a600741af80b30766072c0f781bf1ce226aa0dfc6ff037a114c00e835f0a660ecc10e80a5075a07c40df907c83e3137468b89dc83df06f450889ad0dfa087405286a1047a04a442941cb925a250a09bc453003a44ac1af85330766261425381cb026e11d477686fd07a632440de81e30762222c415821d014a06fe41c885a826f072c2538453003a44ac299898503e204dc26e8a790ed6267a09bc98508a6007489584a7039607c41e986ff216e026c0a081c706be05dc29983b307c60874389907d1016182411e885710b207bc286850b037e1fec3ca86a10f3211845a38787080e04da389c453003a44ac25381f10a66137453c876b13b907c6508889d101626b20e5c453003a43a4114413b88a600741af83b30ace1f5409d81cb057607c43c283f6839704ec3ea8713039520e63b88b810479072e229801d06be02cc2b387550396022a389c453003a0d7c05983d91c62072e14b89830a66087449580a5107a1c4c506413b8faa114c00e835f0766072c15d81f102760fda0e5c453003a0d7c58f80b316b62c4c2ab81cb1ace26a20e5c453003a0d7c58f80b316b62c4c1e985570a660ecc41c80a5075a137468b89db02ca43bc79981290d6e44940e54b13941e26b441ec4dd08b91f56229801d06be129c3ea84b3107a2c7c23a8c911d52078c42c888b0f6e2f8241ec4b316b6078c90a888b169e22723eac4a708a6007429990e9216e026c73987d516262834508889b13c23fda3eac453003a42dc04d8e150a2a43a425383b307b238c414b883d0faa0a744058898907b129c50684dd13c21eb441e8b7716a908f683e83af0c1208f2776c94303c62272198c1f5001201e403983309ce30ec4619d13b133d24b64968941060a) (ReplayFast.packedGroup 6 0x204c41c89fc8843136c1998996861327441d78fe510b61f247468557223a274a11bc211046e0c22199d283177d09de298882a846f16644ca8997055208da108c7bf060a438c0948e3f013612841088489131d08463df830521c604a4010830909b614c413b82111332155c2b48813066617fc91789908667438c0948e3f013612844c790e3027238fc21280c08423438c0948e3f0136128409c84db0a62273c4e989c90552176c2ab84a514f203043368569130a270c2fe881504220d740b08b910eda0d0c34f86b71fdd0c2607b888884ef159c5c484f304ed0c1607b822884ef1d146df423384ee343c1198c3c84ef349490b8d6284df223c0f18930839728940dd416787020c2207bc4dd01ee1efc88e81670f7e072c84583b7042b26543b9898e8397059c010898721aa215c3fd86a3132a24ac8b285051745059e182899681ef1efc07b82c102ce4934182802104de085413b4167860a265c4cc85570ec224aa07bc3050f7e00842b380f721160edc39787551f3a059c0e58215874e12f20e5c9fd1422155c10a40f7860a03dc3df80210ace1d540e5835d02ca0f547ce8c8106fe0ad419e821300e60c1e65d81b2839700840e5826f075a12f413b416793a227240b389d2860b1efc076802107720c1424482c122e21d3c7dc8e8124323f2c21090e305d241fc58381af0356068434f85f71a0a0c1c1998dab1a4e309c6f380290b8110864c38421089a1a948dd8988884327fc94489d6861303947ec43058f7e03dc01083092116165c8718e3f0a620c14094809b0842263c25089f113ea155c22f430981ee1efc01084530ac60f6458f87450612197c1a48ff30d6e11744c786a50dee1e44421445d9262273c4e4845d1309114e29887bf07720084182850908a611342ab86a5237624cc4ed8135014a117a226c943089a277a284c53106ba42e44cc8985132a12962ab926a88a700843df8531060a2624352834d05a246ec4ff89430a9604d47af8e410f96026c3d884a50806399a182c3b9139e274c1828a7913850c162ab835d217249ac4c2427794224a244ee426f93a2274c18289c281ef03dc13b8a7f0aaa264210aca11141a2d3c4df40f784ee114c3df80ed00420ee407b82c122e21d3c7dc8e8124323f2c36c834904de438c174907f160e06bc0d581a10d3e444c6d58d271bce309c682821500521704199426f8042261c35288dd0d4a23844a18fd3125d03de3df8277004209bc71f809b21c604a42cb80f7130e265422fc5330c0e15a4409878d0bfe117c28486508f231e447e8892a8e2327f44ff8d3913ad09de38887bf04ee422c01089c913fa27dc401c555177d1c463df827721c604a42cb8711211614c44fb89ff0d4a213c8dd83d313ae26dc15a924c8e2300843df908b139109de3df8021108a09bc13b87110a62058c908874901ee264409a8b75091e04dc3fb8a1110061af42564711929e00843df884504de09dc2aa853124aa250213bc53112620eb44e5856713a21ef442b885b0ff61db43b88e7f039209dc4e1835d242240cc3a48151100a274a13bc6a1227646f44e983490e924862137c021108a1efc137892b132204d409b899682c704d413b8a0302c6276213bc13501fa04dc4ee426f8a62273c4e88931139609dc302871104de01fc42b88590ff61edc73f81c92106221a422c8450f7e0ee449588e906ba2c7c85c899116ea1fdc6ff8b2f13310f1e1eb82b501ca0f1a474c99111c303f44c448dd93b246ec5024887930a212615a8f6884ef272c4e889cf04ee271a41cc405226d11562998839138a279422a9090907b1a948e148398aaa2792363c6090d8d1efe4c18eef107a20e4424907d10b61f2442c87950c1211643df48499092265a22cc533080a3a342838458909347e441c883d1c7e438c210809b025212844c64421a1c638fc2108d90894314cc20284db0db6204c2b485070a0a128236dc78d0bfe1b6a422c021130d20f63d6898e90731eb44c784dd132220e42aa8a7e907314c48fc802121c604a44c3882b8aaa11542b443c987ba41e21a5c3c90695205e3028ab88fb348bc4e94401878a10023decfe513a11eb677791f90ed7209c1c090df0272472c05d905120c616ec5e246a99b82366c22b8c568c6f1f3c4ee45f3939e274c93089848a87139c2a145ef82ba006a28fc5370a6624e2242d16f090911f623e89c489ab05340e185ee88fb0794498446190c223a222dc3d30ca9115631b922e872f1a941cb420b89a6082a226c0a505a20d3472043bd8d7a1b0c4b44397869a46f2105c34d1335058e1a6904481fb0b4407e41378996147a07ec34d0a4d008629880b300423b7c0108767004202cc85d4021841604dc22684dd072e385428886a908fa43a4059802113c627f44eb834f0d42115435b86c301fa116a010c0b3089a43a423e813709ba0e5c1058567077a2634095840502c613cc0108daa82c713540b143bd8d5243a485b847d1c2a20ac27790f2841704dc22690b709ba1aa423e90e9041509de2aa916c841718bc04d83bd016609dc23089e313fa082c4eb89fb054e3f941a786050fe911862b3875d0136118483e86090f5a216a230ca0d0c0e37421cbc461072e113485b809b1c2a145428881370d5211f487480b30be60ebc3b589ff2276275a3b5c0b305c241f44288dff20ea261400e8b731e81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242c47c890910de0a74405809b1c8e07ea277c0770999139e845813288bb114c5b1442ba0ba0af41c4845c877b0ef421544a5856638da0e9c6b11f4a074a250c88d03da26ca24cc827120d11f609788f2879f1af43618a9a86f704d41bd43a9826a10141bdc7931fa10bc640f900a85db10144c6427182ba34520b1c2b92016039491f881e816709c40b18133001207ac0ef82ed0a6a02cc8458be3138902ce09980090ace241c49880b301b50bb6176908b21ce0a42176c5670ff21224483416382c6246c138429183d627aa143d0e70265058e0998009050e09c40f5813302c6439c4f54287a11612243fc40b3816602f41784271801223da11fc8fb12020d4c7b2416380120672099c0090ecd02e61438a81079e2a6a004c077026600241588fce801302e403b8009094a0aec1ec8e31130d02e60048133017214dc03b823f057612846ca8162847f04cc05c8271038e08fa138c4a905c202e40e381e5026a115409b837a847f106411f422581363d72004c999044a04cc20c8009003a272a004c077001212842ab80b90a6e134c4614225844a04cc20c8990844b01dc00484a10172089407e89de844b01dc00484a1044a0f4c1e889b0844b02e4814821f9bf2218a004c0090172071c2b3875b0266087c11f84ef09ba36fa10fc0b903ca14dc0e384d30f0e1e145a489b28013087c03b813300fe02e411284a104e200244e883b1138644ec4e9427180ee08942508133043e02e429b81638832058a112c0b9043e071c112898508fa1e1c00e8fa310c638042864225826602e40f2821f038e1e1c14889b308320f4c7149185047d087e099807700fe02e40e385d9043e089423e421f80ee04cc03f82bf022a026c2ec80b9038e10647ae823e82672634138807720ae09c4252807707b20aec718898709ce01dc15d83b507b20fdc1a48d9520c202e42a181330bb63f246ca8996826702e41d484e700ee0aec1da83d907ee0d246ca84a120c206f424c89db05a20f3c50686fd0d4638a45ca917510a2215c35d86c102661f443c7876d043e0bb437d8e830b2a15f22a1c4e7017226f42ed8fc9137d14ce3b68f50894b02e40f2898a84e326342a180b900ee09c429986370942486c50789df094a274a31bc6370a6701dc13885430ace14cc1da923d00ee08841588b4d243612842ab80b90a6e139c53c856913ae270c40985ff0d8914ce2ab8271017214dc273856910263804299850d838e079428682908a6702e429b8a7900ee02e40f2827313a909c61388998894b176c1a682ad85a2212a138c4a50a8601dc25082bb017214dc2b384e704e214cc3aa82ad01160d7c4e7453389ce02e429b807704e2276c2998ff113f5129631b85430172139c25246378172071c3c344a58a6e07944f484a51365150e4c680770ca21b3c03b88250a8601dc412898f00ee02e437b84a109ce14dc4cc89850aae14cc1e985690c6e270a37bc4e7130a14dc0e387970f0e11f42b483d30c6f423c00e454380ee02e42a184a10e2201dc25080b90a6e266427385570a6615a472586368a8707940e389eb0f2e150a367c0b903ca01dc29b81c7104a19442ec87971366278c3c384e70ad220444098dff0bfe3e8c00e86c508f9176615f85d88d8b04d435286c4817301dc05c82bf12562d2c8f8466d92f63fc44c040098012365a299c53309ce29e232fce971575194615f82210c9e039487f833387b6455a05cc33300ee0ed415d892b169602e40e891e1021604e4322c2231d610cce3d6807723f2405c1e0833308b327ac4f1877313d10cce8fc807701720f040e8813902522bcc8ef90170f5a11643228a0d09ba0cca322c077202e477c05c8af30d9e0f040e8813908b22c6429785670c8a1d74111801b01c63b844c685eb082216642028dac8c8b27f44db878b05420cda22cc0771392273c4e8860316d6216442d87950f92088c22c801b131a038c770461785621ea2306c4cf0c8917d629f85f48bef1c9c54c454b9ea62d42284c4cd1325141e1d98f7485ef0e3c17b45058a7639fa229d19908a50e7e3518b0c86970e7c1a544f38a7a42ba216c4c9085909361cc824c89b70e7c57544bd876e42e2250c3b5203d1266116807681b70b8406d401d85c2007216fc12505bd088e055822288bf05dc48b445d878646da229c38f22a511363828bf888430e7c5dd437b80ee47ec7f8829086131c5c00143058b76382400d42fb8fda373a156ca0f141a159c3aa8c811a72276a138c55724d609c2108c5e5088d059e0b390b880ef260c108841900ee00844c885550996265c5df83af0996155429890050f7903de265880280ef03dc3df80770e9e0ab48718e3f160604a404a81c1160e153c010907f0c2e18344c384dd04ee12644c842ad81ee084403b83050f7e1224066874f05f60ab45808b0509ba319c27783a70e9e0ee40f1926322e23e744978933043a0b441cb83cf0eda0dea17dc0f7042201dc18287bf091203343a7887d05f613746338f5d09de22aa182c02104dd01de4ca80210f7e084418289870b2e38fc04d90e3025214c426e8277132226642ab8a7908be13bc87181391312263c1ae816500ee06e211bc74523a908464c68021042218cc3df8305046e0c2435284210e92375a210c6a5084204a469090b10a9a026c22685070aae28447dd89fe889b136c2988569177e) (ReplayFast.packedGroup 6 0x2401081eb0539007603b8133001200840f583e3003a159c0598909120e24348b982871bee0f3447e890b16a623e203bc7ff001300840f6800900ee129c455801d113a0354294889a81ab008400481ed00ee0f8c2b390c3003a227425388ab0aaa43a430684528043035406e802081ab036c03b83b501ee0af4740802103c6002406a83b1003a227489d889081ef002403b80d50e1200840e3801d0ace430c07b91ad220503de01081c7001212cc01080d5003a078c004889d0b5e498206ac02101aa03760e384cc81ab008403b80d501ba078c0048077094e22ac29b81c7003a159c4c290c308ea09bc44e835f16ae12cc31c872881ab008403b80d501bb036c72c81e3001201dc25388ab0a6e007444e8a651121036e0108009038e2ef206ac02101aa002403b81c708ea440c0ec801d03c6002444e81c70966498443185ff00ee129c5ba88aa81ab01dc004802103c623140e3801d01ba129c455821f1f45008606a84cd01aa008427387fe8043035476f813317c6271486f81290042229c4f24021826e008206ac021027603540048077003a036c90d8e5904de250c69c893281b70024881801d128601dc1da84a7132214d42658b4909660af47408a791265035609d802101ee00243848077094e264426983b501b6493c1a480d5243637dc2aa8535003a15a440988151c021db47fc8371150e41ca07bc13b004201dc6fb8009094e26442aa8535003a05044ff84cb01ee15a44e48811226237fc37c414180ee00242538371132104ee00480210282002403b84a71322155429a801d02aa132c09d4155801201dc253899102aa155429a84a109960f4c07b8569138a204485b8e151bfe144428a9191144d05068848882827703dc2b4813b102237fc7a0402182820084076819d03ae11d40a08021033a075c493819d00ee077c0ecc74f03b1077e0108141033a44240ebc1e903ae242c0eb80ed00ee129c4f582bd249a14c48428a7913b9075e0f480ed1c7e026c0eb8215091245c43a781df20fe26442fe840703f623ec4348fa2842b03b476f81d7a1c604a4076807721d2432c2538777132209dc4e2419d804205040ce81e9121603b403b84a70a6226444f580db141a26fc8428b48833b00840a0819d03ae249c0768077094e12cc49d821522063964110921b055e24cc8dc851f14c908560768077094e24ec31c85310e51075e0ce802102820bcc8718e3f00ee04e445d81d707ae088439082af09ba42fc0d780e917b5075e87190e9025203b403b84a71322155c00e853109ba15a44088dff04ee17ca0cec02101da2ef40ce80ed1dbd0676871812901da01dc8748df700ee129c22a89e2804305040ce8021045205040ce802103ae12243a7845f026621b403b81d988560d7c5ab41d78282067410a80218042075c273889a83af075c010c6ff0ace0a1c12390cb091245c43a7802100ee076422f81df160e21d443b887313221a7c27b887b07a60e9c10e8fd31a4e2f047d182e30fad098e7fe8841108637fc3e390770e55091e14388928453221400487f8833b05040ce822910fd08fe0728561084a112c80181108453002426642158ace220c0048906833b067411484e71d26139c477855700ee085406d84a7240e23244c884cb24d508a60ce81d791be002411f419d850e22220a0c01d142200744a1814101da00740ce899103be08543f1419d828207a400e890d21c604a4874801d09ba09dc4e94155803a27b20a0c01d028206740aa8140833b2acc273898082ab002400e8287048d050600e889c8183070432780c0818b031413186271c8504ee11083c1038203544e2814106b639ac1cc855281b701dc00e869c81ab0abc92640c18ac23bac074854d0896191c87684230a5a030424881d6803b1c0c09d8155033a00841dd801d07be1d7c11080d5094e08a41cd401d833a036c09d856702aa00740598d2d2185001600284c682ab067409d856702aa002485a813282ab0674010813b0ace129c8618edf132237dc87484590aaa07b40aa889b1132132c2fa44598ace430c0108edf21d237dc1dd8458833b1174004819d091a07ac47e448d833a04ec4e2445d833a04ec4e2845383da223a1e4c82f08da196422e429d914e2412148c8a721bd08fe1488928842b37dc03b419d827608540048567033a241a10ac19d02762ef20cec19d050e06741e2854f03aa04a409d8edf09ba01dc25382771321082e08f814a83bf1b342538076833b077c0ce914f0d6e117c0bb813b0ace3b7c24c837d20f1077e0ce813b0521067609d81df041606746fb81331dbd067609d819c841704ec00481df094e08544c882e1075608fc0f691110a6a16f410586b70276159c1e48890847f002425389910aaa14d43bb8a8d200a1c3a114c3df0c9a1294229846c842b242c10a800903da226a10ac13b13d5077e03b890b03be04cc7f0813b0a6a01dc11f88f883bf01dc76f813b8276077c7f0813283bf077c0bb87fe83bf04ec47b86a700ed04ee09d856703be00242cb850883bf04ec2cb82288277077c10a845f0276422c49541df83be085209dc13b042a05dc06d81e9111d04ee10a829d09de117c2a681c121aa215c3fd813b091a49c2277c89b03d2085214ec21502ee21c210ac8f7053a13bc88e89971bee0ed410a44ef801208a214ec077223a13bc47d807709ce)) (q (ReplayFast.packedGroup 6 0x7409bc4a903820f0457b91df1676005c1e440f7869a1a942678559200103760048a20803b007406a90eb135e035400e80f701ba3f5c09490a921d607644e940dd803a035487589d101aa03dc854801d21d6274c06e906f01aa397458490eb02aa3d8206ec0d521d603dc3a88df72196037207bc0d521d6007407b8189026e1c240f183a503be0a7c4e98b271385077e06a90eb003a235c46581df069e22dc14c8fb283c7035400e81f6826f04dc0c4c0d50a9243ac00e90e50abe078c4e881f703d207ac84d9259059207b41be818881ef0354875801d01ee07940fb852913a5079607b813781aa00740f281f703f603542a490eb003a12a40e089d1133a274c38090e31c7e04e48378137139e45044e441fb81aa00742a483c103aa04a46fb83cb21d627244e9853910be245425f41f7a1d627120f2c0d521d6007444740f781aa43ac00e855f07ba078c0f280f703d207ac84d9259059207b614f855f133a273c4e386050bb6355c7c88d5483d72724405899c83d315241e0818983aa04a4267818912a903de0f281e301aa43ac872801d03d22a2484d8df714ce03da0f4d0eb03d2202c53141e98a7e43ac87285490782075454681291f5a389454587fb0c06215c38541e581aa43ac872801d13a1078e06a855f21d6439400e88d5119a0e940ef88b703c6234484d91cb24b2234c46786050bb62d9c14c809b21f61ecc41b91a30ccd078e06a90eb003a23541d281df116e14fc5b9907d0136215c41987fb02523b0c71241df81aa43ac00e88d50a920f046fb81d511a23b0c094853f0e1e075e26781899d6e141203bc009139900865d38496803b062400e807700421dd48a3829f03ad062603b801d0147067444e407780ee34a4051413b89ae3d42051c0770a920074010891506a61a8c0518955099e0f2c39688570a6626d2051c35307c601147138129150a062203bc009003a008470d89bb112e0a7c8a3401d814600747fa807681631af446c40a3803a01dc010889313661a8c051822b1342087458d89e3213627b41e98e352051028e010813b003b01dc00e800905c200840588709152a26ec44b89a70536087458d89f90a9a028c69040b180121c242549061057a2a54319924d0db202c46b8889701f203fc0808ca118de083c61740b180122a7203bc02101aa01dc05889b280ef035403b80b1004107661e9926c8163028c7eb407780ee035401083ab095227a409d89a103b227b42ac80b123ca278a0ecc21d0546157c3518b1b22a2278c04d91cb24b22d9a09dc54901970f040ea80a38252011203bc0d50042224c4468899215222742ac8e351679011624784cf0089008601089bf01960352010c0770042028c09d81d9053e109c6948a1083b3226c09dc0a3019741bc03b40a38012282403b802101b60a7c2138009141638bc2008741134e27e4583907f01461a7c2fe90fb0f6a1fec06590e280ef04ec03b89be8277008403b80b3141a0d4c26d87df0eda1a9426786fb0bb624544f94077804201dc09d90e503af06744e04077804201dc0cec5590c1901de01080d521c604e4094911b078a3e842a783e3038201dc14f819d160e41fc8e48353099e352c3f98d68833b1c0417084a90e86283c26d87dd0bfe1f6429c813713fd01de872889c8043008409980768277002451641339fea035206dc009115901de010807701b604ec0aa8a3100ee0f4c01080db027605542a68d210252391c04d8df70ab2226c5068133135505562a68d210272391c39384a903821c0409b413b8042036c03b8009027628b20a0c693092d04ee00483d30a9a34840948e47013637dc2ac8897140e269c099c2a3167a133c3528655074e218c7e9850306da07da06dc02101b604cc4df80770042036c0998fd702520f4c64e89fc82670b843a880dc81b7002403b8a5b001226ec00490e302520f4c64e89f8804301dc2548021016200744f5874d246902c68e5854d0e4e070400e891520d62d9c3ab804d21a204da010c2e10162036c0048aad1552245455391790041036e837801c816301dc170801d01622aa43938915154e45e420287570c662a346d940b1a1c604a44f189b30a72116a03bc077016204cc52e8e470a9a348409c84a903821c04244813701b504ce6fb83b702660f6424482368163002403b82e101622ab4559909b1bee062407bc2c9151a495a058c00900ee153425481c10e020f1407b8aaf1f42438c058813924fa00245578137889615742968b970fe103de00490e514950376871813922362c1c2a790090fe6228c599808a81ab00244c940cb8252385a03bc00900ee035406e80cb223a03da065c3b703821c0471f90e322361d3c0658b071f3a024c2ee839b07b23fd406d40dd80120374004813720de2aba09bcd290039035600480d520c2432c07bcff51581035600480d501bb2ab46948ab281ab00248038e2f155d01de03b80dd01ee0352099c0092152282207bc2e121c604a407b88a3001223b455f8ab5150629d429c83a7043a24843da87fb245d03de3a28e4881bb01dc164818905c203743178aa914da1b1c546866881bb27b400e87431c9101de03b80d521c6406c06d87512501036e0048a0a81ab02cc8548a5c8167002452d407793d600244f390e513d90086546863324dd00765258009804207940f5800911e201dc09990df003a) (ReplayFast.packedGroup 6 0xeb4849823a811f09e404743c59c061e021d4c545225a2c8a1cad13914d10c862bf914a859b151483d42c990c2027c4bd428d8e260a343038816851b2b0c55b41c593c2268c30289fc82d7187c4fd40098f362c2416682c90c0e0022078c15313b503861ca81c503860e0c0e083d701e20c840708409000e0fdc01988f715922cac0b583590f7503c61ca81c301e24a548df8a7c81e30e5414381c5072a00042fe8383038244e41468b09075203c400088af113e18144584395838a0ad41ca88f703b622221cac1c112550a360e0852a838b03540e283950a4214641eb83c5090e15d41fa828c878b07141ae8f0487531d4c84441c5870642e407483a9050e0a0415782b7038a127406a81c11a363a8c2908ea50c5e1002143c0070f860f120e2c0e9075214640e28007055e0adc06a900d07ba10a4143857f0b0a3a8c3168401a3fa263a0e2c1c50386006c01980d507bb146474c847b03650f161ca8383000217f41e243c989e203521e2c8b504c21f121d4c519074f2edc06a41f7888e07da1cbcfc30e150dce65a818d18010dc6602818119d10db66078197031e2fa201fc0b5007d0d4e5348e3c851708840728ebb05160f6c1b0434f809a43b21a6c49321a63b641bf826086970dfc7ea42f3834a38ea177cbcf1a390b8e322810c85c30e9481f42cf80fe01cc1c881f514d1002600488ea859b002447142c9801222f2156c00912dd0a860048a54853f22744a181e113d90a76048810323510a6e527829983ba2502002c6d100090a1e3b2803b16cd09be270826e84ef13ac2ad905884e7120c39f426f9b3209bc3b281c9198909be6cc8f5318a9091e38287070b1507ee2d285e483c70df478341df83c607ea0cec81f02c7120425a413b8a922d6201ec9911ffe06740b181df0abe00f41a9824704de4964872898d03ca3cc409d426f84de439475389fc84df0d4c153870d0c0a0e7c0e487f4848f06740b181df007a0d4c2af824724b2439449b8b8703ca09ba123c19d02c6077c01e82a70cba08b449c85390c0e133c13984f1126e20f4893876f0ff900f62af82a70742091c13b854524b243942b884c9138e27440f287bd0bb6181451b885710b200f44e14277854e197411689c9014a181c267827309e23cb44e34273962a18bc31981e51bc1091e2af82a7099e091c92c90e512c225942ed86050d4244cc51b885710b2257401ec76d0ede0f7401e42478cba08b44b18607048e13c44b09127106e380489990e512c9091e58a89650c5e18cc7de41df833a058c4c3835303be2dd4293880106e63c9a0efc2a7084e254a0b1c19d04e6058c0ef8277048e439450642778abe28f43a3903d1f5a426c7818b31099214bc13b898d13fa123c1d4427786a61f3c2de885d0d6e1b0c3f28afd0d1e26c20efc1df04ee43944bf42778abe3c0c4a041df84e625441a98a3d0e8e40f47d684c90a5e1f3c2de885d0d6e1b0c3f28afd0d1e256a0b1c19d04e609dc0ef816320de28420b1c427053241bc0b189be84ef067413982470a52250a139c27304ee43944e842779262273c51e909b135e38644e4427384e6274483789ce84e724c44e98709079a40a44318e0103ca130a0cec99104e606744cb4273930e091c495426f90ae135c29942479c523d3c42b4237801224f2112c545248d083e15f8236833b087c107819d044a08e44e94225833a272c00489930a8e273c5db8225056209cc072811322ae01cc5344225879a40a4433876f135e271c15086390cd506760ce8239141e281412389c112a6089430b42478012264c2a3870909b61f745db8e990bfe13245ba866d12ee14e441e4239801243944c94237a0a604520cec0091326151c0ce8237176e27ba11bc353033a28042ed823904e608da11cc5db06a626e493d902d09b508de49d82ad13b1083e107899c845300247c68992841f00244c9820f21ca26b2107c9a50ab2083a10fc00920de264a10ac61d15ea3cec7068f28841f18344d241f783d226320f6c1ed03ed07ee60180f518f507de6ed8b0b1b161bac6f541ed8d3e1f9c5858ddd0de236320f5c01d132243d481241e9982e10b423b891e83cb1a843528a3a83c7040407c8bdc83b319ec77841d38bb6293209bc0d501ef1524065c01d201a264200ec01d014743ac06a401d803a261a022c6bd152d0076051801d01aa032c7eb8129008a265a065cfd7027204fc1eb87511cba42543f985768147262c051801d01aa067451e8998814703dc065813703a6028c0aa82ab03bd074e520889103b2277a07bc13701960f3c4f680f713a905561cb902d0695032e065813703a625547e681548197035409b81d30e1218cc3ab8a8d0756152406589ed112627a44d086bd008a133c29d8fe5055218143ea812910b23ed441987b70471077e0ce8a0e83a7262c09b80d503a61cd4213899883a700741ed854903820f041108df703aa04a40e941d98556109a0e9c3530d4a055442187c70bfe0bbc91782cf0a722cfc4fe415594be1fa209bc1d303b2055406a801d026e26541a982ab130618146ac870c83a729340ec86a302aa03548728549003a18cc09b8a1905521c3442b876d059a074c02284cf1a220b946b286fb09e2176c52241d981aa0626872899682ab03540aa88a50312226444583530d461c3415386050fea4384210418981aa4394458415581aa))) (q (q (ReplayFast.packedGroup 6 0xd4435f90992142210c27e91188987132c6f684c31be5132e26586e10dda379a265cdef0dc6377a261c6e71bc912fe85280d48143028446344b38a16179a218cbe5198210c466344a7942a23da252c1dd10f90f7e1ef906c87070abc1da918f0cde167c1c1448d984204046ae448985a60f54863447da046078a120c3b3048111863a690d688bb2c44026444d8ea62cc21e5c6a514710f1e02d8ed31fd90f161598e60872f08840fe438380ce497a19dc78912450bce03982f2866f1af4552428b9b9e374c3308d5c85130ad41eb83fd070207f2142c987026a24aa0fec077078d04b60c08be881bb160c9044077856a035403b80dd0259059e34d8fb0825b20ec4ca4077856a01dc8ff832f05160d2406a80dd050a059c03b86b7025a25140fe86a3214613242bb8753135104b6144816703fa1a8c1ae80dd050a23dc19b8a57025a254219bc16703fa1a8c1a480d5050a01dc35b87530aee132485187d50a7e253206ec1fd01ba0a2606a807710921e9c77440dd856a01dc8ff80dd0e420cbc14540dd82ce1a8c14280dd1d42216c3b8892b131e3f444c1412d825a214a142c16707ae0ad403b86b7249a48ec47b834903fa0eac76041fd83fa035211bc4f11de601fc13c811280ef01dc06a4045808a2a4a03bc07703fb0f5c15a8bb1132d071e26483968217151c06a407780ee042c8ff87090c66071c1ae814911ee1a840978ccc821724ac06a810b0ea6265484584fb01ba059c35180d502161d4c384908b09f618bc8ff81c58c6637320b3d1ff130d042e2c8892a815b07f4358802f022901de15a8167056a022c15a8285066e0f6c91d90b906fe0e0c1c2833f06820a2403b80ad038a142422790710722042a0e2c1111596048c059c5450896482a03bc3db21720dfc19f8289076a0ee416480770ea602cc0b5c1c502d503763028603143902ce1ed82b523fe044c088802b15ba18cc17d4077856a42e41dc83b523fe0f6c91d80b301ba08dc03b90b305410cde1ed9030850b0a1403842c98ce218ba116c22d05921182185c5bf067504c623e813112bd0be631982f91d8635f217cc6331afa079c54642f58c7a39442268f8085df188c309425f84be464c0f142e38776056c56b825e85bb00fc71942bf8796261215dc5e5166a17aa137c36904dd0ac61ab90a684df243c4894251884a107427c424f8efe2b2201fc03f01a909363cc9148845f041c81c8158844b24fc0ee89e8842312d488b41f993c6077449c41e992b227da01fd027007e0aec5bd406b931a17ac0f4403f80d6035474c80d50a8a093410883bb044a01ac11782bf0446093c7bc8b35007e10740fc8e7b17963b4c189424f888e3d2420e8ed3037606d41ad8cbd17963b8c189424d81aa089481382bb08320f12108c419044907e67a481f90421089618580d5204e24ac035898d1dd23a642a3822513fa10141374225852e0aec035898d1dd23a644c5852f045e0afc15882250f1617ac0f483370af22722112c59905b901ae112823901aa13c418582250a8e0afc11782ef049a094487c8ff10af200fc2ed845d015601ac17a82f91796017c0d9406b81aa0894177824d049e0ac415d84f107c21c0415f85eb045e15e4171806b04a50b8e177824d01aa13c4128830b057e176c22e4251849a03542788225045e189c12b825115c600fc171871520250b8e1e1922105aa0b8a22ec5eb0af21aa44c7424f8562035411283c31c72093c3ba84ed133211744c8424d81aa13b4813824c878b00f44c5430b857e265216ec6030789089615d898b057e265417785db01aa0aec81384ed007a0eec15f84f105ba1d5c2b5822f044a3cfc2bc80bd021a121c02d830b0851089615f80d509e20bbc16e804d0ada17ac1178225131e10146cd430b9c2617447379220844b02f47518225021a148c3c142dd85ba0bbe91180d485bb08bc06a84f120d60afc2f584ed204e0b7401e857917910b7606a84f105760afc11782dd0bd613b481385790c6612740e98dec85bb13c42f58bc8845f03541778547201a2d2c117824d807a093a117c2ef05ba01fc03c8489049a06b4117424d8912035417783c321ca041c084807f00f201cc15f82b1057610ac24c851b0a421b2c1c88bcb23e634740ae830b07c20932244c0d5020e04240d8848909321b2a127c2bb131508be15f85eb078604241178b691c5a2b3c127898d131e166435442ef81aa041c0848b4b057e0aec24687570aee13b40d881ad034e128436584a507760bba252c633093a375a250c5151be9127601e8a8c8933145468944939e464032248c54522164162246c0d500fe042403c8b6705760afc248807f131a074c06a848d201a17ac084807900e6104452386a91c5610a2248c2bb01aa0afc246904d034e06b40d8900d169600f41dd822305df01e4039839117960bba246c07f020e0354246807900e615b441182230e6229a40af8f22891b157c03f80730aee15d42768e2285bb03542bb81a7035a041c0848547078615d4728863d0a361474312824501320e440938d1d05ba1aca244c07900e62f2c17981b108ef144c28d84758ae2035222fc57f110111762ac845b899e123c4044459a1d623da22ac4930295114e2ad84ed0ae510b62fb83cf155510ae2bb8f0f0ae110861fa8c0c880f176c529440197723ab21eec12f0fdd09e608181ca8477) (ReplayFast.packedGroup 6 0x11342a088f70aba3fd415e8f0307b9150611d82c10142036c2ae8753056e2bbc22585410ce61fc421b8e688a83151421b907a84770b0405080db0ea641ac15e82c10142036c7fa80cd0ea6227c43f88a9014a08ec5848c6d116108ee05082c11152036c7fa887f0a820af444f80a5056e228410e82970bfa19cc2c5823b025e23da2c5c2c10142036c2ae8753057a397c752857702b21ce427690fc87bb226c44a887d07ba222a2bec5b11c222b643e640a181aa286c15e813301422af406a87530582033462f44ef9d9a10fc57642a18a9215f2050c2a1014213ba2bec01d20222642277c2b7136d028615e82c11fea03343a9911d20de43642be81db11ee13b427789910c66162c1e98591013e02848c38a708b233d7454786a118e1162e1168f5d152115f67fa894c8ae31d4c86c82b70c9e2b122b4c4eb08c1159e30387b88ac71d5c23943ad875a43122abc03f130514ee2ae84f11d32159421544fb8b9a47da0ebc1d71fc9071e0d981b50692071a24fc3b1075e251221ac1b303760c64763847b0f0604321b5c2ed086a13ec3f5409d9b3602746ce42ad85da25cc350853b099212a424784f9093e1fdc3fd8dff10ae0dac4ba85570a761a84247849f0fee37fc3fd885706d625d415687470ac6180c4b8436ba0520dac3874557855a155c26484ed12da0bb429c848f0ace25cc2b185fd0c0625c472f864b225e05622b3d0e50559158e3509019093d155e2bb82ac85a33ae44aa40fd89da00f2054c1ab01aa02a47eb892b0aae0354054835d06922624168856308a603f44c84563a086265a2abc0a906be261a2aac55301aa02a42a6845306be06ac7eb834923c624ac4c389971c521a8c42b876d1f0a1bea2a9c5371329101e2038a588a9b02a429b85eb01aa0d740d889910a9a1d2c5c684a505e61e646ee454d8362150e2bb80d484bf0e2412f4537815203540d890d88a6b1d1c59841a5912a07844f140a981520694297c88909ef262c0f0892a844f0bb444a41a581aa06940d881ab00fe01cc113900f09ee0e4416dca690a5d089e11380d5034a0b6c1b086d108b50b6e29a807f01aa06ac03c8411044e06940d8900d0aee403c22d854709ee1de431983610eae0e4416d900b01be088c0ac8efd124a2d7c16485b2844f03540d281b1044e14dc0fa83910aee116c398852f81be208a132c3bb04c9089e1ad80d503620d2429b81f50722156c74c8223085614bc2a38227017201a44cb922b131514de039807f01aa06940d88e99201e34741c880df1c450c9625283248a6b03540d88ee889ef347468a836085e7478c4ca40a981aa07ac0d5854903aa0dfc41981b10152403c17942a3949a22941518a2888fb0e241be847c89af03746b04435886a2632217c42f1319129626b898c83b31a040ec437b8a820dea249c4cf09ed08b6430822c83a7074c6bb448986b2122222dc4ed092500262fe8008879b0f3422d40058ac60012098c13111e50c2e0f384a48097012c18541fb8b9207ea238c0ed03d503160ce80c4817311c405c45339e060352298d02b01a914ae01f8b828a4f042c87c45238e8e49a2290c179031e33aa28fc549106600b44064485835a06c438f42cba2de12144d942c5858a00fc16544e389c6263228ecc8d01ea306228dc62f02d637a2286c59b1ca1142611083b507ae0e6a282c1c301650196032898c89f714e436d44f7a4da1414350853b06d61fec80e44ef81aa41bc06a83b306be1d4c1fd838721d603b427b84ef096603b406a90eb019a15dc27d81ad22c513ee07a8bd289ef1d4c59883b306be0fec1c390d909da117c87e44ef81da03342858c34845b08b453944e7890e1a2226dc5c709b3058c21444a786ae22fa202cedd094a224a09ac94b026a28d21ffc1bb142e23da1e1c1b5094d0e3e0098017010d0aee15d81f685ef3fec06a41418f06058c0a0419d81aa00fc0ce80b5214a419c6c241e38f06058c88b419d807e0bdc0ce811083a735043318d7a833b035480981e30e2a0bdc01f811521ca042c74c864514fa4294813900707861c0427384ef176e40340d381b1131a17ac3d38783033a04941a1830f007a074c2168dc684271da48be41e381aa0bdc01f810b09b242947f890070786325c132838f131e00fc08a815b204e3a641ff84db0bd626340f180e501c610146bc8f1b04260cf470f44058d52101422b8d4d0cca2652202c40518a5136e7798b7a85ef136c17b84f709f5140e60e818d199513f65fe818d196113de08580d51d32401c01f843d09ed13ee17b84db01aa00fc80385eb09ef121c1a9cdcb13290bde27380d50786136c64b8223021600fc74c811309de2edc80684e10722069c17b8353024d139e06a810b214a139c813803f1d32044c0d68b7a89cf042c01f870101c619145c191f489b7035412d84db09cd13be06a84e7a14a361226dc03f0bfa000406a90a50446409c08583c30e02403426d901309c21c5400d91ef007a271449a81350d4a3332270c0731da910c64c6881b0861137680980d489b700fc74c81ad022647d432244d99fe21364312841689b30f0c06a8ff11dc6325a265d07f099504c60bb8130816302c445544d38aba173a266c6330f76079465f43d1916622c429488a485630ac447a426386aa136435e855904c50d461e883508997394c0a44395875219041ca8b2886a3)) (q (ReplayFast.packedGroup 6 0x43940b581e50c5e071211dc10d057a0e2a0aac5110db216bc06a88f709e204fc0c2829708b2093411d898b02aa261a11dc5eb080e371a0aac42702aa290a100c0d509e2061401f81b306de12dc2ae80e50b9a3a1c086823b0632438c3ab413f91ee035428885af09e200fc32e82b90b66182c2de87470cf219fc2b6874d009a1b6409f85c903660dbc39d847b0afe384c7638435040244043c185be8b9323dc28880d50b5e13c432e85b30b7a1d1c2b6874d009a04fc36c867f0cf215ac15c860b007e1354086848b08a2033c22c86330b7f07941268df11b9e34f40258ca089ab016c06f84811da6006c09c84d4827f1b640c28013001e32f488b84290366384c019813f0286043401e849d0f0610b45e645bd81aa00fc84e84dd1cbe0af434181590e7243f22d9c0d511ee16bc27885110d0219dc705823a8b63000c53d8029182116be28888f70b3706e41ff811b00be05d22cac1850b29144647b81850a22165616280d509da156c21585652019144606a84ed0aee19e434085110a2b0ffc0fb84190ec9144606a84ed0932156c56644db82361eaa1a8c6a106a104c60988149151a32fa154c2a9153d0e8e7958c48825b04b40c6817917e504b60968ca887430e8c1d08944832b01242a4814911ee06540c68cc4832b065421780fb19823a14663430b9b7e368c2178c228093130402488f7062e0c2c26d44f786fa39d226dc31701aa151402484c109b60f541d983591bf62e6c04483fb0ada134c0fb44db9dba224a269c0a10bd506fe1ac83b3062e012406a84c102160b4c79986d323d63a7c7bf81bf0ada1d4c0fb88790bc512a67a98f0102290c5e046804909822dea06bc18f032205e4676408d830a37ea024c0d502160c5c254817709da0d6c0fa81651672134c0dc83910aee023411180df00921d5c0c28f468093208c07685150a22437483a867900d2339463b804901ad134e06a84ed02ca0d6c0dc8ae100aa433a266d225096e2d92260c54901a912ae1ad82d30c760df482344718142022a1a8c4e506a1031e00c8013018d0e0e02d84da856f2e4c3e2429384420f6c3bd8292854715742a284d308c6457432782b70ea640248e680e901c20ea43448619227e136a115ce6715f23ad408a41018292133207fc0c305620d9c07f8101189224441c140c3818613042ca84f701da08ac15180d508e20874061829714661d1c88284ab0b6108ae06a82970b3632cc115459b89821654061459985ca33322cac4190db113de06a80c30982087459884190dba208a260c0c30832087427b84c10b5e02a46568c9e89ef03540618419132213dc3cc85951d7a02a46bf8cad0de6371a27bc46d09ee0a8a2cac0c3083226443cc821d1b79130607684710b2a441423684c08b2b035410e8ee88983030c0768419132211c410e8d49006e00cc3cc8da11b7a126c66744ab88823dca061c4ab0982040406183668b1b0bb44b5410182023022282c5ed0bd1130606182b083e3138c0f844ab81da030c044438381f231f2152c0f917b1030e10e80c301fe3e1462a425598aa2f4c07d8c5683e30bb460940c384aa03b406a81cb08e2030c88280cd1a9200dc01a8595043a07dc8c08577043a07dc0f8859f0cf60aea0f8c21d052e1634327806a818703b412a85950396035410e8545054a030c01b81f120f62c9433d81f6854b03b412a80d5043a016c2a2859501223bdc00d804d054a141424a8e0b085207dc2bf90ac84ab03b41c1802b04a90e0e07c821d17b2322c21780fb190e3dc464641cb839603e408080d5043a43641c1841917b202a4656859a870717ac2cc41cb81ee03fc06a821d01da436477481cb0bd60bcc62b91050e3203320e5c0d5043a3ba486c80f701da12ac14e8d49220a072c066832706be0e0a255c0d50aba0874598874b0ae603fc14b80ed194612ac05485b31dae106426045b38c66079475f44ab8832315461b86d9132212ac62e45b1852e328a2cdc0d5052e022c3a8874b01f208742cd45af81f204045ec459b990a451463040f781aa03b407b457198a6315c0138c548aaf384c0f6421d8792035407684ed043a007600e8990843b03fc07c821d052e155c0d8883b0bd613b407681b101161d4441d85710b2a16661798c8c8b2b00ac78f45719db6312462b804f0852384c3778c5a8aaf03e4080821d052e16543a9855709ce2f622abcbd90ae2155a2cbd05d076a0e247784595820217ac2c8c2f3183109d613a89e88aaf03b49028f671946441489485450c4241ea2a0cb790c86499a115c0ed03e228f411544f78e8e1c9210ec47109ed06960d2821d13c50f4e2ae8a691a3d0aae34c86d4854703b451782a285531b0c35e8aa283e307c415482ab143107c60f88a4c875f10b40f083bc84eb07844a8404b8be2012c2df82751f7d0eb63a680d48583060447b421d87c624e40f588f703ce22520c2c4bf007e0b041e9816b0b2215040c280d5052e155c2ca83af043a420c04d8e4512560eb44c745958f6e216483e898e87a700fc4c1803f0b22422c24f80d5235e15040c28297133218141e98639106a199c8f1827712561f4c4288dff1ef6264226fc0dd09bd164625f89968b1704bc0eb45418582265215ec5cd090e10a415ace6d021908ee0ac8e5e830b0ad44c240db81b6340c0c08c2481b706640c28bf6814308ec16080a101b6) (q (ReplayFast.packedGroup 6 0x1b6025818502ee2dea01fc10700da012c0c2803f0132293c49a849f0b15026603680991255041e286806d009600fc14b83570742207404c8239128502660ee804a80db01b44c380d50a1a01b414b803f00960d5c04c89990312246c0254099884e0c5440e406d81aa15245cf804b02ee0354128886a8097012c0868994809723dc025876b0cba012c0c2810700da061402580d50cba026409a856b0ac6061432e82c501aa026447b84f100961514806803f089603942be848b0cae09f43298a69002e003c03990630136050c0b0ca4912963d7451a4143877e05c488a922080db061402580d50cba23dc04c81350ad6158c2a2900d007e03f403683bf058a112c07281710afa122c11e9220826b0354835804a821b041402541079fc20b12082c44b01aa1574835867f0cf22c8c082848a81330354774804a80d7292409a81d6809723dc03580990096050c117803f020e04240fb8037019e00640868165206d043611781c6820f050c117810d020e07dc0b081c7807a061401f80d882c3059485e84190821043606a8577030a04341c582c4821b0ae4072810d00fe1654100414381aa15dc34084850bd504e64c58991132e14a44cc40d9929628d45248a191d4e291a025c8f7013201ac02580d901aa13b4168803d0352068c0b0814309e2061411d814301aa13c42078f5315c616b408682bd01aa15b42b584ed030a43942bd853301ba0dfc1be82c505020cfa025c8f700d6026402540d981aa427426e82bc8097035427882710a92012c66e8e5e8097035413882b50c6615240e084f109da3d5c40f8143030a04e40d7883303aa04141be8381070a03642e884290aba427400b90ab0a5a11fc14a82c50cba19fc0f2804a8273035413882b50c6600fc27884ed1eae207c0a181b3068604e42e88f5903ca42ac214855d213a3e8402d804d039e11fc0e3865d0cfe012e6e282bf063636c4698804b19110c6e45c8c1e857f04fc6d741c783ca18cc28d816b0c5e071a15ac0d509da13c440f803f21ca438c0d783430ba23ec406e86d520de1622138c0d509e213b47ab881f0286061401f803d056a10a42e88343035e08ee09a84308287035427684f10992061408481ad106600f418d894a813301ac06a88f7007e0b4c1ad814300fe01cc04c84ed034e06b417084aa813301cc084810701aa00fc807849901320e44769827081330d6c169809919720e241c09163033e448a0a1c8f700d60d6c06a8459057e06e40b0814310422cb4411414386b603540dc83ff0286059411d839d1e92105c2db90c11cea121429a80dc873b03542bb84470d02121215fc8f700d60d6c16980d508b200fc27884ed073a207c15f85bd056a1d3421485d108590afe278835b05a60afc1f385c5085b13dc22f43e786b60b4c8ad85e906fa45640d1833c873b0b4c0c282c505c30f6c40f864918fd08ee40f80d5007e0ad4214855d0476174406f85ef06850ad602d82b485a3068c82f8832838f367409fc8b9183502e635e90291fbe1bd2035c8f7027e01ac05c81c7073a03540d884ed09e2061401f8361057e0efc16882e1085a371c179874d0b790e7606a84ed007a26441df82e1007e0e841a48297103a2662170c0d50a8e06142e98fad05890b4606a8547007e1b648aa8b9d0e863eb43168e54857f33745638e54838f02e447b813f00d6035427684f1099200fc0e382bf131e265c3048a1f0a7e0bb424782d0857f061401f83e6838f06bc0d880d509da06a427883490a1a071c49d8941146e24ca0e3c9970a7a0a5c35081c705c20bcc15c82be857b03540c2803f01fa293c49a89e3134242cc4e240b9827e03540c2845906c101ae06a886b00d6106406a8f8d00d604fc47b80b901aa156c0c2842b201a159416240b9857a03542bb8349030a0ae429b903d0d0219fc05c81f7081e17b46e7839d14a21afc51f42bd81aa0d240c282bd057240f405c8185007e0e741f3ca4f148e182450c439d807e0a5c1d083e70fba38044c19133132d01ae09f88f7073a01aa203cf5703ed01ae0c280d50a9a15dc203841103ee1a04035439d827e23dc21a8581030a035403f8577080e12641a4803f052e157420e8e99223e145c2a38361090a0ae429a867901720f8424580df1f2645f41ce850d07ce1f6c3ee8dff1c0225543ac450d830a262a242c18501aa14ec1624435830a035403f8577080e239459a8f5b03ed101e008800f197a06d47698360857b00fc0b5422f90d60352100c0d5045e3a6209fc0d511ee144409f820120de080408380d5057a15dc1c5c67910450af615e820086f745641888e130bd10c6e0c2803f1342278c4e289e505da123c1bd42bd81aa04240d68833034e0ae45c7807300fe061401f8f19085229a4291857f1c263e2c188803d093a10b451f8d931a120c6c69e420180fe042410082bd035a3c0406a8833007e18bc2f582f307161aa449c438b830a387c62642bd80fe061406a822f2099080606a85471d3206b4084807f0bd606141628079007e0bcc10083bf170a1212100c0d521ca1b640848e3f030a00f4216894b18d6072466a41c58b0e15fc63c850c82ab09345e1413f830a04fc16288f70b5e14441008ae7030a04fc16288f701aa14442d784f1007e05542ae80e5213a08ea0aac8f70a2216bc09f8185058a0354278803f0ad6039411d845902aa) (ReplayFast.packedGroup 6 0xda408e819918a20f0482080bf07261c041c691990682086447b911307cd066e45d82fe83330354813813724fe066a08ec0d5078215240ea80d5204e04dc93f80d51562035405f82d9204e04dc1e081c10026005c8bb811d0236175410c83db220e0cbc14984eb03310a4e10c804d0525066606a9027026e066447b4331a06a0352062c1e709d102fe06a9027026e02fc16c836302d2031431982e983ca35f215cc63302de3b0c1988cee833703541e09034818b031406a9027026e45dc8e040c581aa152474c80d5018a13ac1e085d3017e167406a9027026e1c041e08549038207548e0811f11121e0c1268c92818b03548138137017e0b641b18169018a401c174819b21ee071a0cdc0d505d2409c09b836302d2171c0e340bf81aa0f042a480bf03a906660cd81990571066e0cd833c85ff1c7406a40bf81aa0bfc05f871c85ff035481381371df2035416c9027026e0da40e083db07820bfa19ec1991ec50bfe19e839305250b6606a83c1044207047eb8e45055e0f5c7ed80af017e0f647b582ff236a3aec7038483077e18041a382d9105d0bfe06a8bff07820abc1eb8bb11bee08841ec8faf1c8a02fc3909027026e23dc7eb81c11dca0c8c17f83e783ca2b6a1ecc0d50e42409c09b8364877f035481381370a9207042ad8bc708ba14b21d5c17919910c4e1d9831287470f546fe8e8086eb38ac35c4357807e044a152c3d90801096601f84e104b2037c1c882a4808700fc02142539036003c707414b807e00c41ab40f7829603dc47b80a1019603b412980890bd60bcc5f88c2b0306108215cc2b917dd094e076814b01aa3f5c93b8e450b7202842f582f30a39052e06a85491622052c121d09d01a9052e06a80f704a639141178375048623dc7eb81290a9242a41d083b703820fb41fa856b07560e8c0a543ab932209fc36c879919fd0e8e02e92250baa0baa1bacf6d1fad0ce606e8e8e84a703542a48e9903820edc07683a1019603547228fd72152152407b825306720dd41ac83f50c663f040f28c3086eb0f54050909f0ad6052c02e82d309bd0ce612980f702de0e844c880d511ee3f5c09490a9019608bc36c827f087e1e645fb427f82a6277c24989dc84a703542a48b1081970354076854904a6032c47b42538a92019458882530a9242a4031899104fe1b6419c879909190ce61fa8e5e84ff094c0bb816f0302065c675425380ca05dc7228fd70a9242a41d083b703820f5443584eb13220e8c1fd83f70ad6052c169805d01ba395c5b7830c829700cc0a583751df2047c08e833d23320ce4296827f04a617e471043a382520d64131c987132e26641d586a304c506660cc8a128743153c1ce839f9cbe03521cec75101a90d3e2a2844b0aba1094588834f15950e3e7a4815b0b521df21c5c35d0ead0c5e6e28d9f004e36ea13ad1e304ea22ba024c2ed0349006606a80190092403200cc0d509da00640b2831703722b8409b8f1c862f00641ae81d983d614ba00cc0d509da00fc8068ee902160c5c2548019015202b631981e5025500662b080d509da0594806845b0da2076401f831709c23a2c2bb81b915c201e40a68019023a02b20ecc49900ee41d421540ad82163ba4745904706fa0e241ea842b015a033c0ec82bd8c663bea056c37d021600fc77484a904be02b40c9867b00d20af46a9419383260c2450e83a307ca28621c2c23324e628720c9c0031aae0e146a7819318850e161c2819318810e163198d510de234fa1c0c35d05290d5e01b8114867f02841fe40a591ce221405288c0862b17ec0a742d1880a23da15fc03f0115005600a8084857b35340138d548573060c60542b589e223da153c03f022a044c0da805b1b210a9601f8acb02290a5e3a58f9a801300243178dce852b028441d4291903e1332140c88901aa43ac138c8f703ce262a128c369038d08f601f81148477011c3d78b70846b008c40c420199d623dc0c08521181232dc02a8f7e8327115c11a8a1c825704ac6cf418586fa3fa20a1d14309f104ae60f842f1b75042603282a517f90416281866109f9026667d81811835012e52480990cba012c2a4803f07c6041405d90df21ce04543ab904d094206b43e6844509f104164fb83e301321974025909d0eae041447b83570a922c644d283e301321974025803f213a1d5c87191d30aa21f843b786071c7e026c15381290ace08c40838f13139504168718e3f007e13846c84099813229647fa8a48813302641f1804b027102668378a588097012c8728a032152152458c809921be2f8c0948a49134a1814153839f1395026608280990a922c6469490e50c5e152458c8a6f007e1a843198d6f054e287a082d0a91491026608390eb0abe00fc745823109f1012e6948a58807f00fc025899080db27940ee893a8097012c06a855b1d1601b2025c09905220414095804b030a0892082c1050133026408480d5009605dc0c2806d02860da2084c0d509d6012c0848f010eca12ec0c941c79ae6302445c8d7682130354275804b1ae6071c176804b030a04240fc41c79812060425d8cea831312ec0c08cf8828710940834109809605dc06a8109071e147a09ace3f16f504ae06a84eb23c6026406a865d09d617ac0258177030a35dc5bd836917c604ac4c7810d85da366a04ec2ed0139041e2a48b9e813306144c583570095))))) (q (q (q (ReplayFast.packedGroup 6 0xfd447b826d02122282041c08307f606fc2f58ae303ee0b9c04441bf81060fec1ce8e2b0bd63eac31783e715c60e5c219840508b211e40fb82e701c6040c5d98317037e07dc01f80871f4e00bc17181e4837f07dc1a28477098e1b5c0df81e48107020c2f5808305920c740f584c115c607dc10284aa863b0c7416482d0863b020c57182e783ee030c02a8429045238aa041c2c915c610041928083002207ac4c88f190639020e02a80831f6e004c28f82d0859f08bc5bd42c995c60b3c05588f7045e0b22167c2cf05cd0c9633d82e6863b07d40d2832505da36a2173cae303ed0b2616481f885bb0df412f401f8ae236d46a98c8b003e34ca167c67b0bd50b2617684e31b310a3601f8cad1c16044a0fac6bd053d02c61d780b083271af41464085a3c63e141b54069834a0bb43198f8503ca369a008c419002210842bb80a9085a01a4018c52f052a0bca008c421006200440428da508323e12042c193005e02120c9c42100aa00c406180a9085a01a42208e9d0b8e433c0158192802310640084085833e462a008c42100aa126401880c30afa10b42bb80a900d200640088085219e3c148d4802f036e13141648d771a6a331c3d181f4859315dc2108499018615f42168069002246a405485c703250af61738598832710b423a810b093215f42a185eb06f617a414a86812306064a0fac949063a126c6ee4031885a1084034803100aa3aba00ac15b070900460088014835735cc6bb80271ae9067e20c812b8b8e17a4210842d025602a402a915900d2433a095c5eb084216842d1812b08c207d2061c4210a86143408583c105b6143406182790842150c0fb81ab033e116c0bf84211df5030e28683c1021610842a182db0592169c16782bd015214341e0810b01863aac4b340c3859210842a182bd01522b8428683c1085a01a4567817f17660fec6a280c311110b2615e80a9084206dc28683c10216150c16d82c8859f108428683c10a86042c16782db8cf60dd2167c50d021618cc15e80a9084206dc164c4c503d90af628683c1057a106457142bd8842150c28683c1021607dc33d859f1c5610642f1427980762c5a101cef30122044a0fac6a1132d057e65e841081571014034c07f00d202ac01f811108ea042c054807302be037c1c881f5057907f62e8855682bf3c642ab8428815700fc034811108ee01fc03c8cad0b8e037c00c815f0bd6131c26e850480d3150c03f82031062080c03482cf015211d408582bc80d3150c10182790cea01cc03f8a6900323c1480580ab015207f401f82c900d23512164c279015201fc039820314d2006426e85430cea17348ce8efa84f311d4085854d040602ac049807f00e629a400c8f05007e07f413c8b21085509e62a182c902d601a46ab4203815209e423c41fd8a9a02a403f807900e600fc14a854f01160f9c23b81fd071a18bc21482dd072e088c0af84330722347423c810308f907f624c803f0152022c1f3829500f207f478682dd072e09e405581850916320c167820283fb00fc2a6807f0aea02a423f854f052a01e4039858704f2033c16d8093003211e401f808b07ce07f479b8c831f3e1ab40f64587807e12a408884871b96295c7c29272839307242c640d59efa03521c0c38101a90b3616680d4832b065406a4297852e035214ac29501a9012e02580d4820f041c06a42b5856a035207ec0fd01a90a8615080d48a83150406a444d889a0352151c2a301a915a62b480d4818f031c06a44ef89de03521e9c3d301a9160686e80d485b70b6c06a427784ee035228fc51f01a90e561ca80d48afb384406a45238a4603522bdd1af01a915de87a80d488c3118406a40b38166035211bc23701a90ea61d480d488b7116c06a445388a603522bace8b01a9124624880d48ae728ac06a44a18942035224cc49901a910ae21580d4827704ec06a456fa31203522b6ce9b01a915ae59880d48acf45e406a45659d4a03522b1d0a901a9158692180d48abf245406a446388c603522aed17b01a9156e35a80d48aa3436406a454f8ae603522a6d05901a9152658880d48a8f28f406a45458c62035229fd06b01a911ce23980d48a773f9c06a45379fae035229ace5d01a9148659480d48a372bb406a4511964a0352286d00d01a9140e86680d48a03436c06a44fd9612035227bcf9501a913c67d680d489db401c06a44eb9f420352274ce4501a9137e84d80d489bb40f406a44aba09a0352246c8a301a9121681380d488ff213406a44799046035222fc83301a9117679e80d488b33a6406a44578e460352222c50101a910d673480d4885b156c06a44278ad60352210c4ed01a9105e27580d4880b157406a44018e8e03521ffc55f01a90fee3a980d487cf1d2c06a43df8aea03521edc56f01a90f662b680d48783151406a43bf836e02a40da438d98f2067471541d3921e0da40e9434f9abe4a6c6e4434187be035219eceb30cbd0cbe02a82d885270354225834f05250b6606a843b1cd2040c8e7423f81aa01342a2803f01ca08fc8e7429381aa151458887cd08f2052c825421981aa00fc05d811521be151473388a70875082e77480d483ab368461088b91b8d066659180d4801302c4004411d841614b205fc0d50a920f040ea80d5023a06641e08221017e0f6c3d28ab0817f066472680be823b0354813813705b2) (ReplayFast.packedGroup 6 0xad407a8417079200fc089823d023213f41fd85810c661a2c25083650b2e15f41ea833f1cb607943dd8695199904661b4890f02321b240c08cea823306340cb8cb681eb03d427e863303ca307a07ac0f50792243c60440f587920da204cc3c901ea10fc01f8113056a105c364809881eb0ad421f823d027e04640a780f5087e2ea41e4803f02260db4096809106c6477402b801b0652048c0c183d90eae109c5f582730a59060e616818d19b1046621f8118829f10fc01f814f07f614dc250868b0226110c2cb80910afa033a0a7c43f07920da41b6413f887e105c1e48f09025903d621f841707920ad407a812d1e1200fc21f8113056a03d4096805721c608f4048819d0e022ea400d80cf024602ca07ac03f079210fc11e82b501ea044c0ce84fd0216132c1d680e5059503d6600818106e603d4673411989fa18cc1e488f7047a306c0f2818d0302335c68380f580663be2068c0f501a204fc6e040f581ea306a069c0d305da0d5c45440f581a22eac07a842f1b6e0f646e840f598362ea422c8383073e03446478403059a17ac07a86810226089a068c0d10232066416680371ece370208ccd9d01a23a146e040d1983636740a781191eae2ea40684119823212ec04c414f81f636da08cc0fb1b6e2ea40308bab023212c4059411997520184068cbab010d02b62108087833202cc01b84150b0615fc93c849680c323dc2108f5680a718bc47b8149075633ea014c3c9036d009e47b81831949007e1b4909706cd0036202800d007e1534254400d815a17ac00681f70156138c47b400d83ee0034056803f1aa6322c6da8103090e150c2488db900c6198c029400d801a081c0a7802900aa009c05580d3063e007a029d27314ad00a60698356804f034c01f8113029e009c05588f70322014a013c0ab005a348a006c0d3001a00a403080ab11ee34bc0138d35045e021c657802d1b060344695818b19c1021e0c888f680c334bc2178bfa805300a41ab40539982009c6634029815600fc9008d80801b034c01f8d33022602b42f58d9901562e2c00180290baa018440f80ed032a014c7bb8cc5010e3b1467b802b04d604640068570832b06ac0ca8cf7098a327a0cac0ab1c09053e05685ea803f00fc00f40ad815a07dc0d380ab11ed02b611784990a8619ec2be80ad11ee0fec271814f051a11640fc81f105da06340c0819519864a1467a40ad8a6202ac146812b0159069e22c854303ee01540bb803f0782018c34284872405053e24c85430cea15f401f80550b8e3c84840822f053a0052036c10b029d012e025806c8313243c128414b829610420b4c24f11ed020e2f5803f06a6018e07e8063010605a41ce8e2b06dd05a607e8063010605a4210818913222b8c0d3842106de082425b8e2b03aa08e40bf418981fa018c041838d06dd05a6031820d010504360c78be4810b020c04284f881fb020c031820d010b17f433f8001075a100433d83fb00c6020c1ec804d0186068c0d38ae306de1cec25b87391d8e07545428783022607d44c840638106018c1fd8401075a19fc08688f7018603f44c88085016205a20bfc01d03e905a60d681b1103e1e9c59b834306220f4412681e5043a35c209dcedb0f4102c67098344810b018c041810d11ee030c07e8991003a2b8c33f83ad080219ec1fd813b036602140bf863303aa0d6c058413b803a0f4465186df006635241e94085818619ec4c8801d0bfa19fc00083ad08020fec1ec84c9009a06cc042813b06b61b6405881d482770d240618991003a0eb420083fb03ca07d414f855920c902160d9813b06b62a34042413b8db20f3c0ea408582d204ec042416983be224a09dc01d0ba207d40ea40fd8106043447b8063018617f433f8001075a10041fd842707b2013440f82f109c210a439c8e130ba21214111813b047a044c107809b016a097412d84d523de03f40b0413b890a06c40d6807906860f8409d80fd131504ee1dd8212821b018c33f808307b2043409d85fd000201340b18423037d04ee7aa8082821b020c0bb84f900c60fec0bb82d10cf62b8c041804d07b217f433f8001075a043409d84b5084a1144205863303ca050c0c08cfc828730a418d8c14827701547d4410d82ee0b440bb813b08be2a1456891c5015f0794666809d831a05e45fa406380c60e342118e2b0b8e17444c8839d010608e427c81eb013a07d46e3409d873a07ac13a40638106109c1ec85fd009a018c317839d0e360b9c317809d05a207045a08ba1028630ea04ec5fd03d62b8c0d282750139018e2f5818900c602bc0f58ae3034a09d408640af80c6062404183d9009a23dc11281c105fe02bc0428257028608143ab8169103e0d14084826c82d31094925840b06c605a4100420585fe095c1ec8715040a1854084826d103e018425c8abb194d09b6147826d11410896031818905a1021602d84d880c70624041842707b217f4026803f090a088c0ce80010eae0b240888113013600ac0318055068a00443d3801b228623dc39f838721a604a40fc80850449062604183d90bfa01340c482e7807e000416481bf837e044a164c0e309b106fe01f8055068a00440438163240106260c48345002202220c4c5eb010606fc21088f705e6062460c41bf873a3eac1f385eb1322207c21486d5001e016c42a8ebb03aa10cc3cc83430716)) (q (ReplayFast.packedGroup 6 0xae407f8d4a818710040858314810b040447b40458172137420b8045010a1004767837d070e15bc325911d00ae0ffc2a3800306ce128411c848b1cae10f4902830d11b61a2205cc40109ba00fc70e84f080af100402b803f20b5015e20083ff017217842a0800300ae4474158405788020ffc05c85e10a82000c062816f00ae030c1b38cea818710041ff80b90bc2150400180c2818b10042b94057880215cc20083ff017217842a08003018a015c200847080af264405c840107fe17842a0800300ae23da062c3670187028415240b988022e6200cc2fd0291000e00183c909ba14c42268019027100ae01e8160802b056c05c40038006005400c865d0186154c01540c38a86382c41884788057006400181f704163d5a00ac003018600ac00c840501aa2644252801503ee07f41a24015886a32b42e3830b0bd2018c34085a50029030e001820b00323d5a058c1f71e32327a034c3fb033100ae0018019001a0074105800d0dbe10a440d857f082607dc14e802b07a5006621684210a9a01a420c856700d2106488784211d0a0064200800d0822151c90284c30aba1cdc28d4019883201a4207910f1d0a006421085ed098607b41fd80b10af20d82058c419003201a420785ed0842003425980690832443c742842109860fec1d68f531e02003405887a1034a2af412a40b98466227a058cbd718ca03ec6344069884201a400881f680d310842a880c3059a118420c800d025601a2043c19f06c1021606e856f173901162008724800702c4202808509420f242108c750cee01147058003003a021c40d86df01e62222058c4210792021425080b9073e05dc0438061008a02c41c0812c81731014392864b0ba23bfa058c1770792018421080031322011400e84c902fe07542e8842900b60a7c0ac848f0ab20f3431a864f095a201c43284a3136502160bb83c9010e01842108003043e26440268405008a007426483fb08020f64042817f01a202c40ea85d10daa10a434b86df034a0a7c890848f0a721bfc2ac83cd0a5a12b41568449100e06f428740b188020fec10f8991080a13242eb881b1c161a0441886df0276122c0d2829f01721bd4224848f0a721bfc2ac837717cd021e2108003003a14fc1fd852e808b0114200821f0842000c0d8829513220f243d38345195a384c0bf8d7f0dd2371a03cc17f132101ae3508336808b087c0d883c908421e9c1a28cad1b1d000e1e4842100d604641e4803f00d606c414a8073035a10841d6840100f218cc0b98b610162000c0e38045010e1a846be40878dca356c0438ccc81632d8426b80031afe3574667808787ca064203cc06b00f20f241d681b100e606b4210808702e60c440c18f9705aa414a043c3c9084202c203cc087079203f41d6806b03620a5403c8073035a108406280b1007e0c443b482651e2205ca062c45f079200fc25484210c6600f424e8d9f199a072462d4087823a01ae1e4808700d60eb410a853280d700fc08a8087016e0f241e08113009a10842438e0b080a14fc12c844b0d0a13541fd81c308de14b4091806b0365021e1e4818a80af0314535400f8782021c235904b00ae004c007821081e303c4500402791ee063c01341c7857a3dba0dfc04d096906a62cf83fb071a17920aec4bb008713ec0218b0f0e763d5c23d85211d8e0f048d9405788ca2b8a01bc04309ea08f401b84150b063b1c7a9803f0226013402b911f0165010e13484bb037e1cec763881f096e163c0ae803f09f206a4089804d00861e0c17983d91b9106fe134873b1d8e12ec40f84b70b1e07540ae803f080a13ec089804d0f0609341ec868c82bb35b425d883f0976207c202805f23ee06fc2b2815d02da05d400e84cd1c2600c4082415d897612dc0df8545038e075402f811b0862063c47b815d049906fe25d89910e7612dc8fb85850afe07540f58379037e05fc0b641eb897605bc00e852e837f12ec0ae84f883570b1412b8682834f2fb467c88b919e506660508688822300fc089811100aa0c7a08cc055023106560ee81e5232a24c20c1c30f06220eec7cb4173807e0cbc5348173023104b636c812c80870f24021842707b200fc089823d009a060c05b844f09aa06ca0c8c2e51469062e210828d030700fc0898043090e05ce0318684829f00fc1e484a9022610842f5805b090e10a4222838d0ba202ec15481d4827f0fec29f412d849a0752035c4df036208f405e81af21be0f0401f811307920134210805b0f062bec0ea824d06b600f40b9806b149d04761e48421065d046601f8cad14d21a22086c4c107bd02ee05d803f021a1ccc6e540bb81762ea404c803f021a372c02a8a69069e0f640269142821b197404c85ea81eb0a4c27c40bb813202ec3198829009a03d4332810583ca371207ac03f1b962df402a8a69069e0f648a140bb813213f407a84210cba00fc2f580ba81eb197404c803f09f201cc2f58a691b9502ee1b4890f1a8219946bb4099887e0f2407a8099082e00fc11e8113021a04140a48485017623dc08c84fd02d5041607a8995007e044c1e488f70132121c082410d879223dc08e810d0a6e1eec5f2410d86d2043208ec03f022608f41e480f50132052401981c10982265401f8bfd15aa1984611811d183904360868c08823b109c241811c81eb10dc07a4023804607cc3ce823481eb) (ReplayFast.packedGroup 6 0xb1c01c810b08ae13f412282f505e6005201cc35f0012000c01b83f507920bcc31981e50bd637b201bc03700120f242aa835d06be00a400e801100062e348aa8b9d08ae13dc29d862b03fe0f040668038806f0d740088545049a00241e4804d000617ac2aa801102ee0754179806117861014007402980120f240088003007e0134014835f06ba15540a785eb022a15ec05b8b8d049a04b45da904b015900a601482bf07ce00fc00483c90022000c2f58037009e119c36c824d0bd60bcc6e3404f8366002c8eb8f89232d00a600580090792004400181ad034617ac30582bf084e0f9c01f85b5009a119c096800f0ec900760048011000600740518537076e00fc84581ad1d02053a005c0090022002c00e8537035e12f2005c3d70006002c1ce8fdb219214fc24640158db20552005c04f00120f24026801500160f041eb8011000614fc0148e3100be0fc40338395059a088479f826080cf17f400080b305be1424063873c80bf0f0439085b5018e0e5439e80b28053002c29f8015078200bc00483c90022000c15783f500860e54190876300520d141838428809f002c1e084f7002a00bc00483c90022000c1ae8e590086013c7408f9d084e0a0c1ca8c7f06860c84155404f80120f24008835d06fe0b82017c0090792030a014c3c107ae002400883b306be43244079135084e112c0b84015801600241e4803f0f3e005c11f400b80120f240088003001601dc144908707ce018c31986d901760aa41e58dd48017000c2ad800b019a017a005c00300120f2400883b50e423964110854b0aaa17ac096400988b21464105800b0a860fcc1f682f70ada004400480ab003a02a400a829d2352024c23c8cad0b9a00ba00ac20b0016150c1f982f70ada004400480a9005211e46568015193d00a622c85190a2e002c2a183f307da004400480a9009e2e1413d839b087632b401480b0809f002c004804f08b2004405580a905ee3b2c2b68cad0a860fb41f9851901d6025c20d802f993e0bac01740298b761e940908028802b000c00580150c5e172c008806707ae09f436c86d51cee05ac5d440678022000c19540158022000c157832a80170024055888904160054005405f8c5e12cc0b58c58805f327c0b38efa802b004400480ab0152022c1f3801d019a0ed474086d9039632b46a2400b8022002405580a901160074005807d005e00b4031815b036e12cc00880090152022c4c8807107aa3a041bf86488017004400480a9011626441ce8003002a018c786800b094a05ac631400b8022002405580a9011626441f3839d003a027c116849f0926002c257403b876a0b741fb401580120044054808b07ce005402f80670db2072c01d4067801202a4045839d000637ec3198c4b1f32019c1d14071873a000c31783e700221b640e58c470326311202fc011001202ac054808b13220f9c1ce801d0006017c1da8f0d1d020b6c5d986d903d9017e04f822d093e124c257812902a200a200ac009002202ac054808b07ce007406e8015039600ec25983b5243a16aa01dcc4718861bac61f401580220024054808b07ce03742bf83d520e20e8c1828b851d890026038803b00120d746fd924d0376136c0dc40098012082c03880110db22e741f3856b081d0026038820b00be06d485e80150076023c1af85450022000c22c8f57098209e4004814c80bf023c0d0853700be01c400a803b0a8a082c008800302ea32f40af8459162e002600484871b960aa407e4009880a15ac2a7820b00e200ec0088003247e11e48d8838f0011023e008859a80e300540fb403b802200fc00e8015041601c422c856b0a2e14640fb83f5083a06ec0dc811b007605340ba8de309fd01c6008820b080e005623b80148073328c184889e802b004400180c30872157c2b6801501ba0aea00ac5c700061ae400881010372017c0dd811b02ea150c00a83f3020206e402f84590a32145c202820b0376046c17b84990006141c31981cf029a00e4047807104ce000c0b582fa811f023c73e4015802204040dc805f0376046c079899100060464740850707460ed40e681fb1946133c00a4119802205d2080c545018612642a184390b8e0044001835d07ea2ba4782857d0202121c2e1923f1d760022080c5450022000c12680fd85162652004c009019a328a061c0030bd5004600180c3002203f444480ff8842106400640fd88a603f41af835d0396040408c8d6b000603fa08cc0fd06be114c0f2410181fa0fd4210854281ff106417940fd8842082c210851481e700fc11b800c814b047c7f58ed1006610d2004c39d07f61514004409f814a03cc55e809f12f103ce0528abd14e103be20580be81ab0a04168402397ee373c66f802306e1034627c800c818b026427c40c3883217aa05ccbf7031a32aa042c10716f5015e00181350172030c02b804b0006243c01f8115010a10fc31981e509a2361a061c00311ee030c25381e706aa2712061c00305a238fc04282f88173000c2a484c1029215a43198057010a243c0ca8130810b000c1b44057800623da022c003008a447402b856f06c5015e3258003008a447448780b900ae10041ff85470c7e499c1be80c30cfa0b0c0d584ed018a264415c84ef01de021494881d0818710041ff863f06fa499c2918003008a447448780b90d12177c06280c31322))) (q (q (ReplayFast.packedGroup 6 0x1b64011801c8087001c002814901320f0a011c8f7077a452403591490a7a04bc2798337205e499200ec03f0226121c145401590920e740158005002223dc003803f046203b400e8e130c662ecc7d8808d01e20054154821b19c6065c0238cf10606008a015c011000e00fc1188405098212142ba8b9f0c5e026200ec00511ee007404680f1141e24fc50088051419005e01f811301be0454002801111ee001c1188dcb0c5e164c12d825d090a02d400e8bcb002e0c3200ec149015d00460038405007e08c400283c1003a153423982190456010c05e8acb00ae10dc20d907b00b2183c177876300be0294091812500960044015404b807e0864003840500be153402b8473008608c41e0822b1596048c21b907b017a106c00e80590c1e1d8c1778277005e0036006804b053602740eb405f800e106c202854d086e00fc118801d00ae044c24380e501660e6400380ed042e017c56a85b1175e08ec5b6405f807e2dfa02cc705092a02ca02bc43f000d00863178701004214b2027c27f132101260028b7a80870ad4003403d807e044c003843f08f100360f281070079001e026800d008617ac0148049000a00fc2e381111e5e016c243859f01be120434383d921da0e0c00d8007081200cc0b44043801a010c00583d9009a00a40028111096210243c14043801a05740218005034e013c47b81810b21013e01f8113090e0454006802909ce1a141ec85fd00c6000423481be8087010c0a54049800a10b40684043801a001407a404180ae2652005c543087e002c00284bb01a1002e0058005001e003447b80551a0205e47e28cd0807b1a8414d400b801e002c044800f984600f4680800f058100f6185803d1b7e372407d8c22807b00f421683db07823a1201ec51104a500e600488f6806f1a4422e4035874a00d401b893a806b00d40ee82b5005100d62988551006a262a01bc6bd095e124c0be8ec0806b08bc00180350532242a01ac0370aa200340018529083200d201bc00d008a00dc1178942806f0034022800303ba243201ac04b120900c652789350b16012a017c49f12ae293a014c00f09f100760e1800715960a1a00cc1e50f76333200bc01701c614ac1da802507d63c9405a9053053a212401f83e707f6002447b84050aca00642c986331686384c73d834d011a196c7448dcb055203c405c4019804a0fac00b80e30a5602d4829829d07ce002447b801d02923fac04680190052003420c86d9049a036a014c03f16ba038c29583d90f0500660048149011a0fac1f388f70496010403181a90032111c20c859d049a2b7c0c08b44803b0ed400481270786434c18985251a32031200bc3b5053a00941fd800911ee10142b2809101921b7c8828e95006600d4390918d090e38ac92f8017003a0cb41c985a7005500961cf84c1005200941bf838707fa00fc0668fdb220900a615f808b019a0abc8824025873e130414e85430012024401283b3076a1a5473680cf0026029c20285650c66002405788f6804b0e7c260829d0012024401280cd019e1aac01f802907f900ae18980ae805300241ea8f0b02f623da012c39f09820a747ed9105007e038c82983fd071200940208f4904c1009601f83fd07aa15841cf85130a86002447b84050aca0d94243859d158a00940938b43060206141ba8029049a376200ac0f1002900a62b981d5034e06040a186e11855009625d816e802f038411083b5002d00760708247002f0c8c02c40158db20aa45fb4011859a2b6421a4005801e02ac01f800d1de60044193822f0136080c23b85430012000c00a84ab0eae0f0400b801d000a00aa00ec00f0006002400a84ab0782005c1b080f2802f003c006803f1de602ac089801103ee0c9c1178203019e3b8c7a48041078d005600782288023003c055803f001a080c0898011077e005402d8ed2802b03fc00780ab001a0044153803d007e3bcc04d800902c1004600780f3001200440b280868023000c00885c71cf50046007800d0022003c079801506b6028c006803f1de602ac08985b90012000c25583c106ea0c647f685a50f810056007803f01e60034779800906c2417c2278ec9007a0362007c00f0792000c2f5815c801f0f2400185eb0792000c17983c9009a00542108177174a306467c881f1a6a005c6e3801d0052101400785c1004a366a014c01d078205dc21083c9002a002402680171b8e2e94076851d132205fc02d81e308da476200ec177079200240308d9b003a03b4024401d87920054210817700c2366c00e84871b86306401280030012013400b8dc7103e34d40378d55058a00fc1a08078803b14740698c8c802f2e942e88017085202cc02d80610a3a32340698d9a802f2bec00b90aa802b005400481d8802b002c00180ab00fe01cc21082d914d2020a008c10b074d002e005807f000617ac1798dc880170024150852e801300bc00a800300120ffc1f38501052e18cc0f283b507be0f04317816b1b9900260088015001600241e48003003a00a42f580430c160d0a014c02f0012004406e8e570792000c2f5801d05e60a44082401d80120074014803707920054018403780120f2400185eb00221b641268dc6805f0054014801d00120f2401780310022115c281824d0db20e746f740158052002c00483c90022000c1af835d0bd600dc1fa83e907de) (ReplayFast.packedGroup 6 0x14d400180071f620022011c001008e01240118c3917aa061c6274013803e24aa002c419009e00040098c2b23c60162000c01d006a009400080050a8a009c9138036804f007401a8535000a15140008537004a00b420b803f1321001600e8035000214dc29a8027000a07944c8803b07ce00fe3dd826280770a1466d40058002009c0bb8005006a264400e8537244e001c1f3800a805b007429b84e5006a14d40bb802c804f0074000853709ca00d429a802502ee105c013802d83ca251c6694027804a105c00e856d003a000401a92270766009401381ef05ae107c36b402782ee0154013400182ee00ec00e8025008600fc01681470002158c91280378832001a01ac0250832007402f803707aa1a4402e83b3006a48941ac916907ce111468683f8806b007402f805d006e05dc0288b1d006a090202ed11300b9017e0bb805f000a00742a2805f000e3ccc25f863280bf1064012c177004901763198f4507720e740364007849a001a02cc1770051007600e898a80af005472d40118196004200ac0f70021000e001801480a70424008404f80ca0042025c1df00210126001816a8003000477240478a160042022c0012521010e0008fc08083000469d403f80021aba01ecbdb002100ee0009176806b00048ed403180024762017c001174100ae0008ef48053000c7738010804f0004040402580020222011c0030c5d0086202852c803f076c008401d83ce004200dc1e10021006607c8010802f152402681c1089612d4105401582160712004c00900b9004e00185ea801f000409b400d86623e1c275400b800234040a98a6b03b624ca003c007000200e40bc899102a629ac0ed8933074209fa003c00902de1b6467f4005800231ca001c005080a001c001915d0896002c07380e9001e003400a81c1018200a420684370836006c00982cc802b00041d4867f0a7d003e09982a2801b0004001800b056e0014202915d01d2039c22583c1000e003c014800d081a10f420d801b02ae004e02c860e801f191c0b14003800a193c00a82b300060ccc1e240038002001400a84630006039c07482d1000a1304077400b800a0acc3278e910c423dc41664005800a000c0098d430a7e0fec5bd4005800a121c00783fb0142002c64a801180022222007c001000a000c47b821f05a20a0412183690cf2045c00840058002000c005800f002e106422c8479098248148ec81470009005e0008017001e0114001821f082e264413883d0802f003c034843d0aa1003e000800f0032005c00984050a8617a434080630b4a056c24c87f0801f000400c860b002e000c47b8013043e002c78a80290bd2169430d8209097200740078681030a007c569927505f1007605083fb2531006600080690026002c0018019003a03540c4401d82ba01a400188f70eca15e41374019801607dc2088001240a11e200bc00b0836171c2118029080d004e009813f002b002c10f8013000204cc066800311ee028465183dc8027000c000827111110046319927503ca351a006c00100060b42005c0010006022421f80078aa2000c167400582da0f0a000c019001a130420280010a66001447b8007003a00342608405000214cc002801111ee00fc0058113022a00940094007800e01141f18014801b001c20280010a66011400288f7007e08c42a483df08ea0fec006867b0132041c009801583ba00ac14d4013949e00c41d88934801b101423a801700020f7c1fd80070a9214cc002801111ee00fc1188015002601ec784820f022a00844238685005e259c0064017800e00fc06f843f02250056000840507be0fec23a8007000a00fc1188017007a19c400a4017802e009c0818022805700d44a140238002101400383df07f6197401f823100460102013c03f0902044a00bc007007e08c400d8001080a0f7c1fd84750a66001400888f7002e1a1421f841b022a009c0678967173e49d41b482e8804f070c834861b0c220cf200bc4050002001c01f823107be0fec23a8671002d008e0838048804300fc399401d89820fec02440018022006400082390042002c01f81150226009400e4021803200041f38239003b00ac02440198832001a000c03f0002002c0898011022a0094202810d0091000601f80190226039406f811500021d5c0ce810b0e0210142158005002223dc0038231003a041c35580cf00263c2456480210282149a010c011000a001c202803f022a067411881070d5623dc08980df019e3c24564801302161204010401d8eae0674003809918f23264002803f021e074c4ca40198002101402b842a802f001400ac085013100061ce8005000205bc04680070c6600fc1188c510056006447b4001873a00ac0028011000e005400080170292026423b801d06ca345403a822302d6014a00ec633029223dc06b81e5004e32fa00bc08d0db2001400888f7002e00740f480231b9e05e4301827f1405008e002833b2291007636c824d19fd005e36c80f1055233fa000c007002a0e74008803f0bfa18bc2c98e2b1f560dd4000839704463b1436a862900ea00f40818017011a0b5400e824907d610fc0f6401d802200fc1718129000a23dc126804f19fd005e1da8005007e097c01d919306ca0d2c1a34015873a00ac008803f0226005400e84870352005a00ec03f022a026c0028043011a)) (q (ReplayFast.packedGroup 3 0x14272801d00060f9c00a8dfb000e0004005803d082e014a005c00b003a00140a2813d09d200ac02d819a8017001400e800307ce00546fd80070982005a002c01d02ee002c00284c103820edc274803308aa00440268021012a003400b802e80231064005400d803a0ed4001839d000205dc31981e50292003400a80bf0062012a005c003132200741ce83e70252098a002c1770291000e0bb80030292000c000801d02ee004400a8057180e0f5c00c804517bd000e12180050006264400e835902ee3a7c64d800a800714fc0bb801d000a3a7c6288003101e12240058990800700140bb8041003a3a7c628802308ae) (q (ReplayFast.packedGroup 2 0x14000801d02ee00a400191e31bf6134c60c400380160074001839d07ce04a400f899912820d4449940078832007400183e7073a001400680071bf6007400183e7000a001c00480dd05a60d6400583b3073a05dc74f8e5718a20c34912882d066a398a006c3b30726145c1cc8549000e0d6419c80088017) (ReplayFast.packedGroup 1 0xc4c58001000a003c47b4005803624aa001c03900030074000853700250006003804f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31218 : (runProg 6 (evenMask 217) (s31218,get4 s31218 0) p31218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h40 h60 h64 h79 h80 h84 h99 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u42 := (R (R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84) u106 106)
  have good : Claims4 f s31218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5299 u15 15) u79 79),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1658 u80 80),Z6824,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2744⟩,⟨⟨(R Z188 u84 84),Z4753,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1180,Z5541,Z1180,Z1180⟩,⟨(R u103 (R u99 Z2016 99) 103),Z7122,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z2884⟩,⟨⟨(R u16 Z370 16),(R (R Z4926 u15 15) u79 79),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1347,(R Z6097 u64 64),Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 Z570 16),Z5192,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1486 93),Z6468,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),Z7712,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1800 99),(R (R Z6861 u40 40) u104 104),(R u99 Z1800 99),(R u99 Z1800 99)⟩,Z2776⟩,⟨⟨Z262,(R (R Z4785 u20 20) u84 84),Z262,Z262⟩,⟨Z1210,Z5701,Z1210,Z1210⟩,⟨(R u42 Z2158 42),Z7170,(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R u60 (R u42 Z2958 42) 60)⟩,⟨⟨(R u65 Z446 65),Z4991,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z6180,Z1381,Z1381⟩,⟨(R u109 Z2321 109),(R (R Z7544 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3207⟩,⟨⟨Z594,(R (R Z5211 u15 15) u79 79),Z594,Z594⟩,⟨(R u29 Z1502 29),(R (R Z6602 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2550 113),(R (R Z7746 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z1122,(R (R Z5359 u20 20) u84 84),Z1122,Z1122⟩,⟨(R u99 Z1854 99),(R (R Z6974 u40 40) u104 104),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R Z2813 u39 39)⟩,⟨⟨Z291,Z4811,Z291,Z291⟩,⟨Z1247,Z5868,Z1247,Z1247⟩,⟨(R u99 Z2230 99),(R (R Z7249 u40 40) u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u60 Z3008 60)⟩,⟨⟨Z497,(R (R Z5071 u15 15) u79 79),Z497,Z497⟩,⟨Z1409,Z6282,Z1409,Z1409⟩,⟨(R u45 Z2338 45),(R (R Z7635 u40 40) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3292⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5234 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R Z6649 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2590 49),(R (R Z7803 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3881,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1143,Z5427,Z1143,Z1143⟩,⟨Z1949,Z7016,Z1949,Z1949⟩,Z2844⟩,⟨⟨Z332,Z4858,Z332,Z332⟩,⟨Z1307,(R Z6026 u64 64),Z1307,Z1307⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R Z7324 u40 40) u104 104),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,(R u60 Z3054 60)⟩,⟨⟨Z546,Z5117,Z546,Z546⟩,⟨(R (R Z1461 u84 84) u124 124),Z6392,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7667,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3318⟩,⟨⟨(R u16 Z791 16),(R (R Z5258 u15 15) u79 79),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1604 u79 79),Z6748,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2666,Z7824,Z2666,Z2666⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5305 u15 15) u79 79),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),(R (R Z6831 u40 40) u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2754⟩,⟨⟨(R Z192 u84 84),(R (R (R (R Z4768 u15 15) u20 20) u79 79) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1193,Z5599,Z1193,Z1193⟩,⟨(R u103 Z2023 103),Z7134,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z2891 u104 104)⟩,⟨⟨Z391,(R (R Z4933 u15 15) u79 79),Z391,Z391⟩,⟨Z1353,Z6118,Z1353,Z1353⟩,⟨(R u45 Z2306 45),Z7395,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3158⟩,⟨⟨Z574,(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),Z574,Z574⟩,⟨(R u93 Z1490 93),(R (R Z6501 u40 40) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),Z7716,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6871,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2781⟩,⟨⟨Z275,(R (R Z4790 u20 20) u84 84),Z275,Z275⟩,⟨Z1217,Z5723,Z1217,Z1217⟩,⟨Z2189,Z7183,Z2189,Z2189⟩,Z2979⟩,⟨⟨Z459,Z5010,Z459,Z459⟩,⟨Z1392,Z6194,Z1392,Z1392⟩,⟨(R u109 Z2325 109),(R (R Z7570 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z601,(R (R Z5218 u15 15) u79 79),Z601,Z601⟩,⟨(R u29 Z1506 29),(R (R Z6610 u40 40) u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2554 113),Z7752,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3863,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,(R (R Z5367 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1871,(R (R Z6984 u40 40) u104 104),Z1871,Z1871⟩,(R u103 Z2819 103)⟩,⟨⟨Z295,Z4824,Z295,Z295⟩,⟨Z1251,Z5962,Z1251,Z1251⟩,⟨Z2242,(R (R Z7267 u40 40) u104 104),Z2242,Z2242⟩,Z3038⟩,⟨⟨(R Z508 u106 106),(R (R Z5076 u20 20) u84 84),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1413,Z6352,Z1413,Z1413⟩,⟨(R u109 Z2359 109),Z7641,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3299⟩,⟨⟨(R u16 Z682 16),(R (R Z5238 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1554 29),Z6694,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2605 113),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3566⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,⟨Z1147,Z5441,Z1147,Z1147⟩,⟨Z1960,Z7024,Z1960,Z1960⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u103 Z345 103),Z4875,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1323,Z6046,Z1323,Z1323⟩,⟨(R u60 Z2261 60),Z7341,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u60 Z3061 60)⟩,⟨⟨Z558,Z5137,Z558,Z558⟩,⟨(R (R Z1465 u84 84) u124 124),Z6410,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7672 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3328⟩,⟨⟨(R u16 Z795 16),(R (R Z5264 u15 15) u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1637,Z6759,Z1637,Z1637⟩,⟨(R (R Z2678 u84 84) u124 124),Z7834,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R (R Z5312 u15 15) u79 79),Z979,Z979⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z6840 u40 40) u104 104),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,Z2764⟩,⟨⟨(R u65 Z221 65),(R (R Z4772 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1198,Z5624,Z1198,Z1198⟩,⟨(R u109 Z2121 109),(R (R Z7148 u40 40) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4940 u20 20) u84 84),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1357,(R (R Z6140 u40 40) u104 104),Z1357,Z1357⟩,⟨(R u109 Z2313 109),Z7509,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 Z578 16),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1494 93),Z6524,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2524 49),Z7724,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5338 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1834,(R Z6882 u64 64),Z1834,Z1834⟩,Z2785⟩,⟨⟨Z282,(R (R Z4797 u20 20) u84 84),Z282,Z282⟩,⟨Z1230,Z5748,Z1230,Z1230⟩,⟨(R u99 Z2217 99),(R (R Z7230 u40 40) u104 104),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R u42 Z475 42),(R (R Z5060 u15 15) u79 79),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1396,Z6224,Z1396,Z1396⟩,⟨(R u45 (R u42 Z2330 42) 45),Z7594,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3242⟩,⟨⟨Z611,(R (R Z5223 u15 15) u79 79),Z611,Z611⟩,⟨(R u29 Z1510 29),(R (R Z6618 u40 40) u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2558 113),Z7763,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,(R (R Z5372 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6989,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2827 103)⟩,⟨⟨Z299,Z4829,Z299,Z299⟩,⟨(R u29 Z1255 29),Z5990,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u42 Z2246 42),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3044⟩,⟨⟨Z512,(R (R Z5084 u20 20) u84 84),Z512,Z512⟩,⟨(R u60 Z1423 60),Z6364,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2381 u106 106),Z7649,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3306⟩,⟨⟨(R Z718 u80 80),(R (R Z5245 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),(R Z6710 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3589⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4735 u20 20) u84 84),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1158,Z5479,Z1158,Z1158⟩,⟨Z1970,(R Z7035 u64 64),Z1970,Z1970⟩,Z2868⟩,⟨⟨(R u16 Z355 16),(R (R Z4904 u15 15) u79 79),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1335,Z6062,Z1335,Z1335⟩,⟨Z2286,Z7351,Z2286,Z2286⟩,(R u60 Z3068 60)⟩,⟨⟨Z562,Z5144,Z562,Z562⟩,⟨(R u29 Z1471 29),Z6432,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7685,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3337⟩,⟨⟨Z883,(R (R Z5273 u15 15) u79 79),Z883,Z883⟩,⟨Z1645,Z6773,Z1645,Z1645⟩,⟨(R u49 Z2682 49),Z7849,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5316 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z6857 u40 40) u104 104),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,Z2772⟩,⟨⟨Z244,(R (R Z4780 u15 15) u79 79),Z244,Z244⟩,⟨Z1203,Z5657,Z1203,Z1203⟩,⟨(R u42 Z2150 42),Z7155,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4950 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1363,Z6158,Z1363,Z1363⟩,⟨(R u109 Z2317 109),(R (R Z7540 u40 40) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3197⟩,⟨⟨(R u16 Z583 16),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1498 93),Z6554,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2529 49),(R (R Z7741 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R (R Z5348 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u99 Z1847 99),Z6927,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2796⟩,⟨⟨Z287,Z4802,Z287,Z287⟩,⟨Z1237,Z5816,Z1237,Z1237⟩,⟨(R u99 Z2223 99),Z7241,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u60 Z3000 60)⟩,⟨⟨Z486,(R (R Z5064 u15 15) u79 79),Z486,Z486⟩,⟨Z1404,(R (R Z6262 u40 40) u104 104),Z1404,Z1404⟩,⟨(R u45 (R u42 Z2334 42) 45),Z7615,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3258⟩,⟨⟨(R Z616 u80 80),(R (R Z5229 u15 15) u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2577 49),(R (R Z7799 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,(R (R Z5404 u20 20) u84 84),Z1139,Z1139⟩,⟨(R Z1945 u40 40),(R (R Z7011 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u103 Z2833 103)⟩,⟨⟨(R Z323 u39 39),Z4848,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),Z6018,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2252 60),(R Z7286 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R Z3048 u124 124)⟩,⟨⟨Z536,Z5101,Z536,Z536⟩,⟨Z1440,Z6382,Z1440,Z1440⟩,⟨(R u45 Z2394 45),(R (R Z7663 u40 40) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3313 u124 124)⟩,⟨⟨Z722,(R (R Z5252 u15 15) u79 79),Z722,Z722⟩,⟨(R u93 Z1583 93),(R (R Z6740 u40 40) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u60 Z2636 60),(R (R (R Z7817 u40 40) u64 64) u104 104),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3613⟩⟩,⟨⟨⟨Z178,Z4740,Z178,Z178⟩,⟨Z1175,Z5508,Z1175,Z1175⟩,⟨(R Z1974 u104 104),Z7111,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2875⟩,⟨⟨(R u16 Z361 16),(R (R Z4922 u15 15) u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1343,Z6082,Z1343,Z1343⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7371 u40 40) u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u16 Z566 16),Z5163,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1477 29),Z6454,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7707 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3355⟩,⟨⟨Z927,(R (R Z5280 u15 15) u79 79),Z927,Z927⟩,⟨Z1654,(R (R Z6798 u40 40) u104 104),Z1654,Z1654⟩,(R u113 Z2726 113),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5301 u15 15) u79 79),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1712,Z6826,Z1712,Z1712⟩,Z2748⟩,⟨⟨Z189,Z4757,Z189,Z189⟩,⟨Z1181,Z5580,Z1181,Z1181⟩,⟨(R u103 Z2019 103),Z7125,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2887 u104 104)⟩,⟨⟨Z380,(R (R Z4928 u15 15) u79 79),Z380,Z380⟩,⟨Z1348,(R Z6098 u64 64),Z1348,Z1348⟩,⟨(R u45 Z2301 45),Z7381,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z571 16),(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1487 93),Z6484,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),Z7713,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,Z2777⟩,⟨⟨Z263,(R (R Z4787 u20 20) u84 84),Z263,Z263⟩,⟨Z1211,Z5704,Z1211,Z1211⟩,⟨(R u42 Z2159 42),Z7177,(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z447 65),Z5001,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z6182,Z1388,Z1388⟩,⟨(R u109 Z2322 109),(R (R (R Z7545 u40 40) u64 64) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3208⟩,⟨⟨Z595,(R (R Z5213 u15 15) u79 79),Z595,Z595⟩,⟨(R u29 Z1503 29),(R (R Z6604 u40 40) u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1124,(R (R Z5362 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1858,Z6975,Z1858,Z1858⟩,Z2815⟩,⟨⟨Z292,Z4812,Z292,Z292⟩,⟨(R Z1248 u84 84),Z5871,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u99 Z2232 99),Z7250,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u60 Z3009 60)⟩,⟨⟨Z499,(R (R Z5072 u15 15) u79 79),Z499,Z499⟩,⟨Z1410,Z6284,Z1410,Z1410⟩,⟨(R u45 Z2339 45),Z7636,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3293⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5235 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z6666,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2602 113),(R (R Z7804 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3547⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1144,Z5432,Z1144,Z1144⟩,⟨(R Z1950 u40 40),Z7017,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2847⟩,⟨⟨(R u103 Z333 103),Z4871,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1309,Z6030,Z1309,Z1309⟩,⟨(R u42 Z2257 42),Z7330,(R u42 Z2257 42),(R u42 Z2257 42)⟩,(R u60 Z3055 60)⟩,⟨⟨Z547,Z5118,Z547,Z547⟩,⟨(R Z1462 u124 124),Z6394,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2420 109),Z7668,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3319⟩,⟨⟨(R u16 Z792 16),(R (R Z5259 u15 15) u79 79),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1606,Z6753,Z1606,Z1606⟩,⟨(R Z2675 u124 124),Z7830,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5306 u15 15) u79 79),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1750,Z6832,Z1750,Z1750⟩,Z2757⟩,⟨⟨(R Z193 u84 84),(R (R Z4769 u15 15) u79 79),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1195,Z5604,Z1195,Z1195⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7145 u40 40) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z2892 u104 104)⟩,⟨⟨(R Z400 u80 80),(R (R Z4935 u15 15) u79 79),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1354,Z6122,Z1354,Z1354⟩,⟨(R u45 Z2308 45),(R (R Z7493 u40 40) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z575,(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),Z575,Z575⟩,⟨(R u93 Z1491 93),(R (R Z6504 u40 40) u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7720,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1091 u81 81),(R (R Z5330 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1818,(R Z6873 u64 64),Z1818,Z1818⟩,Z2782⟩,⟨⟨Z276,(R (R Z4793 u20 20) u84 84),Z276,Z276⟩,⟨Z1221,Z5742,Z1221,Z1221⟩,⟨Z2199,Z7186,Z2199,Z2199⟩,Z2990⟩,⟨⟨Z460,(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84),Z460,Z460⟩,⟨Z1393,(R (R Z6202 u40 40) u104 104),Z1393,Z1393⟩,⟨(R u109 Z2326 109),(R (R Z7580 u40 40) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z605,(R (R Z5220 u15 15) u79 79),Z605,Z605⟩,⟨(R u29 Z1507 29),(R (R Z6612 u40 40) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),(R Z7753 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R (R Z5368 u20 20) u84 84),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6985,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2821 103)⟩,⟨⟨Z296,Z4826,Z296,Z296⟩,⟨(R Z1252 u84 84),Z5966,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u42 Z2243 42),(R (R Z7268 u40 40) u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3041⟩,⟨⟨(R Z509 u106 106),(R (R Z5077 u20 20) u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1414,Z6358,Z1414,Z1414⟩,⟨(R u109 Z2363 109),(R Z7642 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3300⟩,⟨⟨Z696,(R (R Z5241 u15 15) u79 79),Z696,Z696⟩,⟨(R u29 Z1555 29),(R Z6698 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2612 113),(R (R Z7808 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3569⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1148,Z5460,Z1148,Z1148⟩,⟨Z1967,Z7025,Z1967,Z1967⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R Z347 u79 79),Z4894,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1327,Z6050,Z1327,Z1327⟩,⟨Z2273,(R (R Z7345 u40 40) u104 104),Z2273,Z2273⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z559 u79 79),Z5139,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1468 29),(R (R Z6418 u40 40) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2467,Z7675,Z2467,Z2467⟩,Z3331⟩,⟨⟨(R u16 Z796 16),(R (R Z5266 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1639,Z6768,Z1639,Z1639⟩,⟨(R (R Z2679 u84 84) u124 124),Z7840,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5313 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),Z6841,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2768⟩,⟨⟨(R u65 Z226 65),(R (R Z4773 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1199,Z5641,Z1199,Z1199⟩,⟨(R u109 Z2122 109),(R (R Z7150 u40 40) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4941 u20 20) u84 84),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1358,Z6142,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R (R Z7514 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3183⟩,⟨⟨Z579,(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),Z579,Z579⟩,⟨(R u93 Z1495 93),(R (R Z6538 u40 40) u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),Z7730,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,(R (R Z5340 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1838,(R (R Z6893 u40 40) u104 104),Z1838,Z1838⟩,Z2786⟩,⟨⟨Z284,(R (R Z4798 u20 20) u84 84),Z284,Z284⟩,⟨Z1231,Z5752,Z1231,Z1231⟩,⟨Z2219,Z7231,Z2219,Z2219⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z476,(R (R Z5061 u15 15) u79 79),Z476,Z476⟩,⟨Z1400,Z6238,Z1400,Z1400⟩,⟨(R u45 Z2331 45),(R (R Z7605 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3243⟩,⟨⟨(R Z612 u80 80),(R (R Z5224 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6620 u40 40) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2574,(R Z7767 u64 64),Z2574,Z2574⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,(R (R Z5376 u20 20) u84 84),Z1135,Z1135⟩,⟨Z1924,(R (R Z6993 u40 40) u104 104),Z1924,Z1924⟩,(R u103 Z2829 103)⟩,⟨⟨Z300,Z4834,Z300,Z300⟩,⟨(R u93 Z1281 93),(R (R Z5998 u40 40) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2248 60),Z7275,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3045⟩,⟨⟨Z522,(R (R Z5087 u20 20) u84 84),Z522,Z522⟩,⟨(R u60 Z1426 60),(R (R Z6370 u40 40) u104 104),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2382,(R (R Z7660 u40 40) u104 104),Z2382,Z2382⟩,Z3310⟩,⟨⟨(R Z719 u80 80),(R (R Z5246 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z6723 u40 40) u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2616 113),(R (R Z7813 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩⟩,⟨⟨⟨Z172,Z4736,Z172,Z172⟩,⟨Z1161,Z5480,Z1161,Z1161⟩,⟨(R Z1971 u104 104),(R (R Z7087 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2870⟩,⟨⟨Z356,Z4910,Z356,Z356⟩,⟨Z1336,(R (R Z6070 u40 40) u104 104),Z1336,Z1336⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7354 u40 40) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z563 u79 79),Z5146,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1473 29),Z6434,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2484 u80 80),(R (R Z7689 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3339⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5275 u15 15) u79 79),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1647,Z6774,Z1647,Z1647⟩,⟨(R u113 Z2708 113),(R Z7852 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3763,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z988 u81 81),(R (R Z5317 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z6858 u40 40) u104 104),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,Z2773⟩,⟨⟨Z247,(R (R Z4782 u15 15) u79 79),Z247,Z247⟩,⟨Z1204,Z5662,Z1204,Z1204⟩,⟨(R u42 Z2151 42),Z7156,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z434 65),Z4955,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z6162,Z1368,Z1368⟩,⟨(R u109 Z2318 109),(R (R Z7541 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3199⟩,⟨⟨(R u16 Z584 16),(R (R Z5208 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1499 93),Z6558,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2530 49),(R (R Z7742 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R (R Z5350 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u99 Z1848 99),(R (R Z6951 u40 40) u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2809⟩,⟨⟨Z288,Z4804,Z288,Z288⟩,⟨Z1241,Z5856,Z1241,Z1241⟩,⟨(R u99 Z2224 99),Z7242,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u60 Z3003 60)⟩,⟨⟨Z488,(R (R Z5067 u15 15) u79 79),Z488,Z488⟩,⟨Z1406,Z6276,Z1406,Z1406⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z7617 u64 64),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3260⟩,⟨⟨(R Z617 u80 80),(R (R Z5230 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),(R (R Z7800 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3534⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3878,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1140,(R (R Z5410 u20 20) u84 84),Z1140,Z1140⟩,⟨(R Z1946 u40 40),(R (R Z7013 u40 40) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2835⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4854,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u93 Z1293 93),Z6020,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u42 Z2253 42),(R Z7291 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z537 u15 15),Z5103,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1442,Z6384,Z1442,Z1442⟩,⟨(R u109 Z2409 109),(R (R Z7664 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u16 Z788 16),(R (R Z5254 u15 15) u79 79),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1590 93),Z6741,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z2645 60),Z7820,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3614⟩⟩,⟨⟨⟨Z180,Z4745,Z180,Z180⟩,⟨Z1177,Z5521,Z1177,Z1177⟩,⟨Z1975,Z7115,Z1975,Z1975⟩,Z2877⟩,⟨⟨(R u16 Z364 16),(R (R Z4923 u15 15) u79 79),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1344,Z6086,Z1344,Z1344⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7372 u40 40) u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z567,Z5164,Z567,Z567⟩,⟨(R u29 Z1483 29),Z6456,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2491 49),(R (R Z7708 u40 40) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3357⟩,⟨⟨Z929,(R (R Z5281 u15 15) u79 79),Z929,Z929⟩,⟨(R Z1655 u80 80),(R (R Z6810 u40 40) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2731,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z934 u81 81),(R (R Z5302 u15 15) u79 79),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u42 Z1723 42),Z6827,(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2749⟩,⟨⟨(R Z190 u84 84),Z4766,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1187,Z5587,Z1187,Z1187⟩,⟨(R u103 (R u99 Z2021 99) 103),Z7126,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R Z2889 u104 104)⟩,⟨⟨Z382,(R (R Z4931 u15 15) u79 79),Z382,Z382⟩,⟨Z1349,(R Z6099 u64 64),Z1349,Z1349⟩,⟨(R u45 Z2302 45),(R Z7382 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z572 16),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1488 93),Z6494,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),Z7714,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6867,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,Z2778⟩,⟨⟨Z267,(R (R Z4788 u20 20) u84 84),Z267,Z267⟩,⟨Z1215,Z5707,Z1215,Z1215⟩,⟨(R u42 Z2160 42),(R (R Z7180 u40 40) u104 104),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u60 (R u42 Z2962 42) 60)⟩,⟨⟨(R u65 Z452 65),Z5003,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,Z6190,Z1390,Z1390⟩,⟨(R u109 Z2323 109),Z7547,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3209⟩,⟨⟨Z599,(R (R Z5216 u15 15) u79 79),Z599,Z599⟩,⟨(R u29 Z1504 29),(R (R Z6606 u40 40) u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2552 113),Z7748,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1125,(R (R Z5363 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1859,Z6977,Z1859,Z1859⟩,(R u103 Z2816 103)⟩,⟨⟨Z293,Z4815,Z293,Z293⟩,⟨(R Z1249 u84 84),Z5954,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u99 Z2235 99),(R (R Z7265 u40 40) u104 104),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3018⟩,⟨⟨Z502,(R (R Z5073 u20 20) u84 84),Z502,Z502⟩,⟨Z1411,Z6288,Z1411,Z1411⟩,⟨(R u109 Z2357 109),Z7637,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3294⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5236 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z6676,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2603 113),(R (R Z7805 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3550⟩⟩,⟨⟨⟨Z159,Z3883,Z159,Z159⟩,⟨Z1145,Z5434,Z1145,Z1145⟩,⟨Z1956,Z7019,Z1956,Z1956⟩,Z2853⟩,⟨⟨(R u103 Z336 103),Z4872,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1321,Z6034,Z1321,Z1321⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z7335 u40 40) u104 104),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,(R u60 Z3056 60)⟩,⟨⟨Z548,Z5125,Z548,Z548⟩,⟨(R (R Z1463 u84 84) u124 124),Z6396,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7670,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3320⟩,⟨⟨(R u16 Z793 16),(R (R Z5262 u15 15) u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1623 16),(R (R Z6756 u40 40) u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7831 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3737,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5308 u15 15) u79 79),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1751,Z6833,Z1751,Z1751⟩,Z2762⟩,⟨⟨Z194,(R (R Z4770 u15 15) u79 79),Z194,Z194⟩,⟨Z1196,Z5606,Z1196,Z1196⟩,⟨Z2083,(R (R Z7146 u40 40) u104 104),Z2083,Z2083⟩,Z2893⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4936 u15 15) u79 79),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1355,Z6130,Z1355,Z1355⟩,⟨(R u45 Z2310 45),(R (R Z7504 u40 40) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z576 16),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1492 93),Z6508,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,Z7721,Z2522,Z2522⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z5335 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1832,(R Z6877 u64 64),Z1832,Z1832⟩,Z2783⟩,⟨⟨Z277,(R (R Z4794 u20 20) u84 84),Z277,Z277⟩,⟨(R Z1224 u20 20),Z5745,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2210 u35 35),(R (R Z7207 u40 40) u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z471,(R (R Z5058 u15 15) u79 79),Z471,Z471⟩,⟨Z1394,Z6206,Z1394,Z1394⟩,⟨(R u109 Z2328 109),Z7581,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z606,(R (R Z5221 u15 15) u79 79),Z606,Z606⟩,⟨(R u29 Z1508 29),(R (R Z6614 u40 40) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2556 113),(R Z7758 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1132,(R (R Z5369 u20 20) u84 84),Z1132,Z1132⟩,⟨(R u109 Z1906 109),Z6986,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2822⟩,⟨⟨Z297,Z4827,Z297,Z297⟩,⟨(R Z1253 u84 84),Z5974,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u42 Z2244 42),(R (R Z7269 u40 40) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3042⟩,⟨⟨(R Z510 u106 106),(R (R Z5079 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1417 60),Z6360,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2364 109),(R (R Z7644 u40 40) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3304⟩,⟨⟨Z714,(R (R Z5242 u15 15) u79 79),Z714,Z714⟩,⟨(R u29 Z1557 29),Z6702,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z7809 u40 40) u104 104),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3570⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4733,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1154,Z5462,Z1154,Z1154⟩,⟨Z1968,(R Z7030 u64 64),Z1968,Z1968⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨Z353,Z4897,Z353,Z353⟩,⟨Z1329,Z6054,Z1329,Z1329⟩,⟨Z2275,Z7346,Z2275,Z2275⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z560 u79 79),Z5142,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1469 29),(R (R Z6420 u40 40) u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2473,Z7676,Z2473,Z2473⟩,Z3333⟩,⟨⟨(R u16 Z797 16),(R (R Z5267 u15 15) u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1641,(R (R Z6771 u40 40) u104 104),Z1641,Z1641⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7841 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5314 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6845,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2769⟩,⟨⟨(R u65 Z227 65),(R (R Z4775 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z5645,Z1200,Z1200⟩,⟨(R u109 Z2128 109),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4942 u20 20) u84 84),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1359,Z6154,Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R (R Z7523 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3195⟩,⟨⟨Z580,(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84),Z580,Z580⟩,⟨(R u93 Z1496 93),(R (R Z6540 u40 40) u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2526 49),(R Z7731 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5341 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z1844 u40 40),(R Z6900 u64 64),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2787⟩,⟨⟨Z285,Z4799,Z285,Z285⟩,⟨Z1235,Z5810,Z1235,Z1235⟩,⟨(R u99 Z2220 99),Z7233,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u42 Z478 42),(R (R Z5062 u15 15) u79 79),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1401,Z6240,Z1401,Z1401⟩,⟨(R u45 Z2332 45),(R (R Z7606 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3244⟩,⟨⟨(R Z613 u80 80),(R (R Z5225 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6622 u40 40) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,(R (R Z7797 u40 40) u104 104),Z2575,Z2575⟩,Z3530⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3875,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1136,(R (R Z5385 u20 20) u84 84),Z1136,Z1136⟩,⟨Z1930,(R (R Z7009 u40 40) u104 104),Z1930,Z1930⟩,(R u103 Z2830 103)⟩,⟨⟨(R Z321 u15 15),Z4836,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1286 93),(R (R Z6000 u40 40) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2249,Z7281,Z2249,Z2249⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z533 u15 15),Z5093,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u60 Z1429 60),(R (R Z6372 u40 40) u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2383 45),(R (R Z7661 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z5247 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),Z6726,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z7815 u40 40) u104 104),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3593⟩⟩,⟨⟨⟨Z174,Z4737,Z174,Z174⟩,⟨Z1167,Z5502,Z1167,Z1167⟩,⟨(R Z1972 u104 104),(R (R Z7099 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2871⟩,⟨⟨(R u16 Z358 16),Z4916,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1337,(R (R Z6072 u40 40) u104 104),Z1337,Z1337⟩,⟨(R Z2290 u106 106),Z7355,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z564 u79 79),Z5147,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1474 29),Z6438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7705 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3351⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5276 u15 15) u79 79),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1650,Z6776,Z1650,Z1650⟩,(R u113 Z2714 113),Z3679⟩⟩⟩,⟨⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u29 Z1044 29),(R (R Z5318 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z6859 u40 40) u104 104),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,Z2774⟩,⟨⟨Z256,(R (R Z4783 u15 15) u79 79),Z256,Z256⟩,⟨Z1205,Z5693,Z1205,Z1205⟩,⟨(R u42 Z2156 42),Z7160,(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z2942⟩,⟨⟨(R u65 Z440 65),Z4979,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z6166 u64 64),Z1369,Z1369⟩,⟨(R u109 Z2319 109),(R (R Z7542 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3205⟩,⟨⟨Z585,(R (R Z5209 u15 15) u79 79),Z585,Z585⟩,⟨Z1500,Z6562,Z1500,Z1500⟩,⟨(R u49 Z2532 49),(R (R Z7743 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1120,(R (R Z5351 u20 20) u84 84),Z1120,Z1120⟩,⟨(R u99 Z1852 99),Z6952,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R Z2810 u39 39)⟩,⟨⟨Z289,Z4808,Z289,Z289⟩,⟨Z1242,Z5859,Z1242,Z1242⟩,⟨Z2225,Z7243,Z2225,Z2225⟩,(R u60 Z3005 60)⟩,⟨⟨Z491,(R (R Z5068 u15 15) u79 79),Z491,Z491⟩,⟨Z1407,Z6278,Z1407,Z1407⟩,⟨(R u45 (R u42 Z2336 42) 45),Z7630,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3261⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5231 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6638,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2586 49),(R (R Z7801 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R (R Z5417 u20 20) u84 84),Z1141,Z1141⟩,⟨(R Z1947 u40 40),(R (R Z7014 u40 40) u104 104),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2840⟩,⟨⟨Z329,Z4855,Z329,Z329⟩,⟨(R u93 Z1299 93),Z6022,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z7312 u40 40) u104 104),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,(R Z3050 u124 124)⟩,⟨⟨Z541,Z5115,Z541,Z541⟩,⟨Z1445,Z6388,Z1445,Z1445⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7665 u40 40) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u16 Z789 16),(R (R Z5256 u15 15) u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1592 93),Z6745,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2651 u20 20),Z7821,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3615⟩⟩,⟨⟨⟨Z182,(R (R Z4751 u15 15) u79 79),Z182,Z182⟩,⟨Z1178,Z5531,Z1178,Z1178⟩,⟨(R Z1976 u104 104),(R (R Z7120 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2879⟩,⟨⟨Z365,(R (R Z4924 u15 15) u79 79),Z365,Z365⟩,⟨Z1345,Z6090,Z1345,Z1345⟩,⟨(R u45 Z2297 45),(R (R Z7374 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z568,Z5182,Z568,Z568⟩,⟨(R u93 Z1484 93),(R (R Z6462 u40 40) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7709 u40 40) u104 104),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3359⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5283 u15 15) u79 79),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1656 u80 80),(R (R Z6821 u40 40) u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2734,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R (R Z5303 u15 15) u79 79),Z936,Z936⟩,⟨(R u42 Z1730 42),(R Z6828 u64 64),(R u42 Z1730 42),(R u42 Z1730 42)⟩,Z2750⟩,⟨⟨(R Z191 u84 84),Z4767,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1190,Z5589,Z1190,Z1190⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z7129 u40 40) u104 104),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R Z2890 u104 104)⟩,⟨⟨Z385,(R (R Z4932 u15 15) u79 79),Z385,Z385⟩,⟨Z1352,Z6106,Z1352,Z1352⟩,⟨(R u45 Z2303 45),Z7389,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z573,(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),Z573,Z573⟩,⟨(R u93 Z1489 93),Z6496,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),Z7715,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z6868 u64 64),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,Z2780⟩,⟨⟨Z270,(R (R Z4789 u20 20) u84 84),Z270,Z270⟩,⟨Z1216,Z5715,Z1216,Z1216⟩,⟨(R u42 Z2162 42),Z7181,(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R u42 Z2965 42)⟩,⟨⟨Z455,Z5007,Z455,Z455⟩,⟨Z1391,Z6192,Z1391,Z1391⟩,⟨(R u109 Z2324 109),(R Z7551 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩,⟨⟨Z600,(R (R Z5217 u15 15) u79 79),Z600,Z600⟩,⟨(R u29 Z1505 29),(R (R Z6608 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),Z7751,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R (R Z5364 u20 20) u84 84),Z1127,Z1127⟩,⟨(R Z1870 u104 104),Z6980,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2818⟩,⟨⟨Z294,Z4822,Z294,Z294⟩,⟨(R Z1250 u84 84),Z5958,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2238,(R (R Z7266 u40 40) u104 104),Z2238,Z2238⟩,Z3037⟩,⟨⟨(R Z507 u106 106),(R (R Z5075 u20 20) u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1412,Z6350,Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z7640,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3298⟩,⟨⟨Z671,(R (R Z5237 u15 15) u79 79),Z671,Z671⟩,⟨Z1553,Z6690,Z1553,Z1553⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z7806 u40 40) u104 104),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3564⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3884,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1146,Z5439,Z1146,Z1146⟩,⟨Z1957,(R Z7021 u64 64),Z1957,Z1957⟩,(R Z2862 u64 64)⟩,⟨⟨(R u103 Z342 103),Z4874,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,Z6038,Z1322,Z1322⟩,⟨(R u60 Z2259 60),Z7338,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3060 60)⟩,⟨⟨Z554,Z5132,Z554,Z554⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6398 u64 64),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2435,Z7671,Z2435,Z2435⟩,Z3321⟩,⟨⟨(R u16 Z794 16),(R (R Z5263 u15 15) u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1628 u64 64),Z6757,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2677 u84 84),(R Z7832 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z962 u17 17),(R (R Z5309 u15 15) u79 79),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6834,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2763⟩,⟨⟨(R u1 Z195 1),(R (R Z4771 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1197,Z5623,Z1197,Z1197⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7147 u40 40) u104 104),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z402 u104 104),(R (R Z4939 u20 20) u84 84),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1356,(R (R Z6138 u40 40) u104 104),Z1356,Z1356⟩,⟨(R u45 Z2312 45),Z7505,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z577 16),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1493 93),Z6522,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),(R Z7722 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R (R Z5336 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1833,Z6881,Z1833,Z1833⟩,Z2784⟩,⟨⟨Z281,(R (R Z4795 u20 20) u84 84),Z281,Z281⟩,⟨Z1229,Z5746,Z1229,Z1229⟩,⟨Z2212,(R (R Z7219 u40 40) u104 104),Z2212,Z2212⟩,(R Z2994 u124 124)⟩,⟨⟨(R u42 Z472 42),(R (R Z5059 u15 15) u79 79),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1395,Z6218,Z1395,Z1395⟩,⟨Z2329,(R (R Z7589 u40 40) u104 104),Z2329,Z2329⟩,Z3237⟩,⟨⟨Z607,(R (R Z5222 u15 15) u79 79),Z607,Z607⟩,⟨(R u29 Z1509 29),(R (R Z6616 u40 40) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),Z7760,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,(R (R Z5371 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6987,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2823 103)⟩,⟨⟨Z298,Z4828,Z298,Z298⟩,⟨Z1254,Z5982,Z1254,Z1254⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z7270 u40 40) u104 104),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3043⟩,⟨⟨(R Z511 u106 106),(R (R Z5082 u20 20) u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1420 60),Z6362,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2365 109),Z7645,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3305⟩,⟨⟨Z715,(R (R Z5243 u15 15) u79 79),Z715,Z715⟩,⟨(R u29 Z1564 29),(R Z6706 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2614 113),(R (R Z7810 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3572⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4734 u15 15) u79 79),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1155,Z5475,Z1155,Z1155⟩,⟨Z1969,Z7034,Z1969,Z1969⟩,Z2867⟩,⟨⟨Z354,Z4899,Z354,Z354⟩,⟨Z1330,Z6058,Z1330,Z1330⟩,⟨Z2277,Z7350,Z2277,Z2277⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z561 u79 79),Z5143,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1470 29),Z6426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2482 u104 104),Z7679,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3335⟩,⟨⟨(R u16 (R Z798 u15 15) 16),(R (R Z5271 u15 15) u79 79),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨Z1643,Z6772,Z1643,Z1643⟩,⟨Z2681,(R Z7842 u64 64),Z2681,Z2681⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5315 u20 20) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z6856 u40 40) u104 104),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2771⟩,⟨⟨(R u65 Z232 65),(R (R Z4779 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,Z5652,Z1201,Z1201⟩,⟨(R (R Z2133 u97 97) u106 106),Z7152,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u113 Z2933 113)⟩,⟨⟨Z406,(R (R Z4948 u20 20) u84 84),Z406,Z406⟩,⟨Z1360,Z6156,Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R (R Z7539 u40 40) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3196⟩,⟨⟨(R u16 Z582 16),(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1497 93),Z6552,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2528 49),(R Z7732 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,(R (R Z5346 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u99 Z1846 99),(R (R Z6924 u40 40) u104 104),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2791⟩,⟨⟨Z286,Z4800,Z286,Z286⟩,⟨Z1236,Z5813,Z1236,Z1236⟩,⟨Z2222,(R (R Z7240 u40 40) u104 104),Z2222,Z2222⟩,Z2999⟩,⟨⟨Z480,(R (R Z5063 u15 15) u79 79),Z480,Z480⟩,⟨Z1403,Z6254,Z1403,Z1403⟩,⟨(R u45 Z2333 45),(R (R Z7608 u40 40) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3255⟩,⟨⟨(R Z614 u80 80),(R (R Z5226 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z6624 u40 40) u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2576 49),(R (R Z7798 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,(R (R Z5386 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1943,(R (R Z7010 u40 40) u104 104),Z1943,Z1943⟩,(R u103 Z2832 103)⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4837,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u93 Z1287 93),Z6014,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2250 60),Z7284,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z534 u15 15),Z5100,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u60 Z1432 60),Z6376,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2385 45),(R (R Z7662 u40 40) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z721 u80 80),(R (R Z5249 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),Z6728,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,(R (R (R Z7816 u40 40) u64 64) u104 104),Z2628,Z2628⟩,Z3596⟩⟩,⟨⟨⟨Z176,Z4738,Z176,Z176⟩,⟨Z1170,Z5505,Z1170,Z1170⟩,⟨(R Z1973 u104 104),(R (R Z7110 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2873⟩,⟨⟨Z359,(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84),Z359,Z359⟩,⟨Z1342,Z6074,Z1342,Z1342⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7370 u40 40) u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z565,Z5156,Z565,Z565⟩,⟨(R u29 Z1475 29),(R Z6446 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7706 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3352⟩,⟨⟨Z926,(R (R Z5279 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1653 u80 80),Z6777,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2720 113),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),(R (R Z5321 u20 20) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u99 Z1799 99),(R (R Z6860 u40 40) u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2775⟩,⟨⟨Z261,(R (R Z4784 u20 20) u84 84),Z261,Z261⟩,⟨Z1209,Z5694,Z1209,Z1209⟩,⟨(R u42 Z2157 42),Z7161,(R u42 Z2157 42),(R u42 Z2157 42)⟩,Z2946⟩,⟨⟨(R u65 Z441 65),Z4980,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,Z6170,Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R (R Z7543 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3206⟩,⟨⟨Z593,(R (R Z5210 u15 15) u79 79),Z593,Z593⟩,⟨(R u29 Z1501 29),(R Z6566 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2549 113),(R (R Z7745 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨Z1121,(R (R Z5352 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u99 Z1853 99),Z6971,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R Z2812 u39 39)⟩,⟨⟨Z290,Z4809,Z290,Z290⟩,⟨Z1243,Z5865,Z1243,Z1243⟩,⟨(R u99 Z2229 99),Z7245,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u60 Z3006 60)⟩,⟨⟨Z496,(R (R Z5069 u15 15) u79 79),Z496,Z496⟩,⟨Z1408,Z6280,Z1408,Z1408⟩,⟨(R u45 Z2337 45),Z7633,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3263⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5233 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),Z6644,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3880,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1142,Z5420,Z1142,Z1142⟩,⟨(R Z1948 u40 40),(R (R (R Z7015 u40 40) u64 64) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2841⟩,⟨⟨(R u103 Z330 103),Z4857,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1304 u81 81),Z6024,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u42 Z2255 42),Z7318,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3051⟩,⟨⟨Z542,Z5116,Z542,Z542⟩,⟨Z1451,Z6390,Z1451,Z1451⟩,⟨(R u109 Z2411 109),(R (R (R Z7666 u40 40) u64 64) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3317⟩,⟨⟨(R u16 Z790 16),(R (R Z5257 u15 15) u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1594 93),(R Z6747 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2660,(R Z7822 u64 64),Z2660,Z2660⟩,Z3616⟩⟩,⟨⟨⟨Z185,(R (R Z4752 u20 20) u84 84),Z185,Z185⟩,⟨Z1179,Z5538,Z1179,Z1179⟩,⟨(R u103 (R u99 Z2015 99) 103),Z7121,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z2881⟩,⟨⟨(R u16 Z367 16),(R (R Z4925 u15 15) u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1346,Z6094,Z1346,Z1346⟩,⟨(R u45 Z2298 45),(R (R Z7375 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z569,Z5188,Z569,Z569⟩,⟨(R u93 Z1485 93),(R (R Z6464 u40 40) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),(R (R Z7710 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3373⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5284 u15 15) u79 79),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1657 u80 80),Z6822,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2737,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31218 ok31218)
