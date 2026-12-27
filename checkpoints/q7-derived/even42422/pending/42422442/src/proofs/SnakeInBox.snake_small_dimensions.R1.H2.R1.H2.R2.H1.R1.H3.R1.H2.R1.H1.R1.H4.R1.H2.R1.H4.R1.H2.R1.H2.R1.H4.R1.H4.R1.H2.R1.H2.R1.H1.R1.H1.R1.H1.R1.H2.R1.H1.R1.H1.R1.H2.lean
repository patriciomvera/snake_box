import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33159 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 131952938975276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 140750441906360) (lf 135250333057072) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798663) (lf 91270471270436) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499207) (lf 7084324422609508073488) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709974640019669132) (lf 1130494775062216712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 1130538762373087342) (lf 1925323) (lf 1925323)) (node (lf 925807) (lf 134156391448686) (lf 925807) (lf 925807))) (node (node (lf 9346855575561) (lf 105564793733166) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 1044920335231418382) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 1153022668803866632) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928128694) (lf 972885277557686320) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 237595) (lf 8855220868584682405918) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 16846225512) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 17181032462) (lf 1843421) (lf 1843421)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3277175) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 131953073193006) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504451858438) (lf 140754334187576) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731139051561) (lf 127554489745446) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 13624254603) (lf 105562780467216) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 1130537656016338952) (lf 131403384971407) (lf 131403384971407)) (node (lf 909383) (lf 9002677715489687502856) (lf 909383) (lf 909383)) (node (lf 7584211049) (lf 891802890870849572) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731932296) (lf 138551887888456) (lf 9731932296) (lf 9731932296)) (node (lf 9002857885867424759956) (lf 137998641790996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 8781695088973470040072) (lf 122609976533143) (lf 122609976533143)) (node (lf 9335178535360133824700) (lf 1099008059235991600) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282651873420) (lf 6715398561528040243240) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 882795697320525860) (lf 1548349) (lf 1548349)) (node (lf 141302345474265) (lf 7969885230639977381902) (lf 141302345474265) (lf 141302345474265)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 828755251310133384) (lf 131953610063926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7047028807) (lf 1130522267014070342) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461608) (lf 127555697705016) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 86321394720901) (lf 1277980) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189333009) (lf 1130504670935449612) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430150867) (lf 738665108900970504) (lf 14430150867) (lf 14430150867)) (node (lf 7986896979) (lf 8781541981979301953572) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 1130493676490096662) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509781) (lf 135249326424076) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 1153049060304551992) (lf 3195139) (lf 3195139))) (node (node (lf 10773348923201055662084) (lf 105564391079976) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12685058205) (lf 1130504672680280102) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 9002749779680795328532) (lf 1990887) (lf 1990887)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 138548129792016) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 138553498501216) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 1130537661385048152) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148749317144620) (lf 130855172161606) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3154370575) (lf 116559507521576) (lf 3154370575) (lf 3154370575)) (node (lf 91882494582086001678942224) (lf 1130485979371716622) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 9002758780282980319240) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 9076626837863919976486) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 138548935098396) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 1130538756467507222) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056415) (lf 9002677718788222386190) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 1153051260267364422) (lf 3195149) (lf 3195149))) (node (node (lf 10847144912193109426215) (lf 7895990184446622285868) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12953575599) (lf 140748629696550) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 127553416003606) (lf 15638241477) (lf 15638241477)) (lf 3424597)))) (node (node (node (node (lf 1161938600137375748) (lf 3457387) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 22542605918217) (lf 7379517380278345973806) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459221259681832964) (lf 1130511270958104632) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16577798375) (lf 108862657576996) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111941) (lf 94567664025616) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026184060971) (lf 1130504670667014152) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906463885) (lf 8559919828922833928200) (lf 15906463885) (lf 15906463885)) (node (lf 132507192090799) (lf 17181868148) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140973577) (lf 1474612) (lf 1140973577) (lf 1140973577)) (node (lf 134702322573477) (lf 1130534357884059662) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419557713690646) (lf 8707745983091911983112) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2072827) (lf 972886377069330480) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 100066161770526) (lf 1286299) (lf 1286299)) (node (lf 2056381) (lf 16846323828) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 8781388847497343172622) (lf 16980353237) (lf 16980353237)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 7896107282434980642868) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023044231) (lf 1130522266879852612) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807456308923179341512744) (lf 12348489776) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 117657408552976) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 698136016963354636) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449665551) (lf 90169080578056) (lf 7449665551) (lf 7449665551)) (node (lf 62129722695729) (lf 1071946878650023972) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 1753174) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1130511268542185492) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 9003074032256896827400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652350) (lf 7305793459875714990136) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10551816850382935736334) (lf 8855220874082240544808) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 1130522264732368932) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 8781623034677966864398) (lf 140752589668572) (lf 140752589668572)) (lf 3178809))) (node (node (node (lf 2617319431) (lf 86871082516496) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 131954281152576) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 1071965573368102982) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 17181376568) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537279629) (lf 95668115193886) (lf 10537279629) (lf 10537279629)) (node (lf 62125695688721) (lf 1130512367516958732) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 8560027915313891016712) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 8707908128071660404772) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 95667980976156) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1130504671606538262) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687700) (lf 7969732107153134878732) (lf 123159866687700) (lf 123159866687700)) (node (lf 3350935) (lf 1153030369411907652) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063557) (lf 9298059825442386935848) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091037) (lf 1130512369261789222) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 9002839851673342902292) (lf 7315726437) (lf 7315726437)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 6420178585559972954128) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 1130480481410842632) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1071984265065775208) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 129756868477016) (lf 15906726061) (lf 15906726061))) (node (node (lf 87420906365063) (lf 1376296) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 1130493675953225742) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 972852292208689160) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980596) (lf 8781541983078813581350) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145171) (lf 7084306415907579953182) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 16845684774) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 9076473702282449567758) (lf 1728667) (lf 1728667)) (node (lf 3195157) (lf 8707908156658962727000) (lf 3195157) (lf 3195157))) (node (node (lf 100617059377319) (lf 7084360466799689891884) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 138001863180336) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 738672805482364950) (lf 15906676901) (lf 15906676901)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 105564793733166) (lf 57727649128487) (lf 57727649128487)) (node (lf 15369576645) (lf 1044936279022436408) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 130852890460196) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454313395251101828) (lf 7379481334988652527632) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 25841409253391) (lf 1130512367248523272) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906611341) (lf 78074452492296) (lf 15906611341) (lf 15906611341)) (node (lf 1080995317913796782) (lf 7305658340891777351716) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473613) (lf 109964048269376) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1130485979774369812) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 8560181037701221892104) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585663037532) (lf 1044953867785797680) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1286173) (lf 138549069316126) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 2097307) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 8781397854696597929998) (lf 16980353181) (lf 16980353181)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 131953475846196) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575462789254) (lf 1071964473856475204) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404873) (lf 15570108464) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887652990688889487364) (lf 138548129792016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 10403020812) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 598033) (lf 107761266884616) (lf 598033) (lf 598033)) (node (lf 141303419363565) (lf 7231952429390097743908) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 1044920335634071572) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 1153056753664835592) (lf 1777753) (lf 1777753)) (node (lf 141303419248833) (lf 8560181064089500958776) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999886538786652302) (lf 7379508369780556333096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094009373) (lf 1071946881670430756) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 1153049057485979662) (lf 876647) (lf 876647)) (lf 3473723))) (node (node (node (lf 4764852231) (lf 98965710602256) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 138551887888456) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 1107994370387132486) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 129755526299716) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611119757) (lf 117658348077086) (lf 11611119757) (lf 11611119757)) (node (lf 35737416605713) (lf 1130531059214909452) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135158293) (lf 1153011673687425032) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415221) (lf 891803990382477350) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954848892909928580) (lf 105563585773596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 1130512368188047382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558296054108602394) (lf 140746883989516) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3547567) (lf 1153052359644790852) (lf 3547567) (lf 3547567))) (node (node (lf 810742502202318980) (lf 117659019165736) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 532543) (lf 1130531060959739942) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1153049057888632852) (lf 7852630117) (lf 7852630117)) (lf 3293511))) (node (node (node (lf 40134926016521) (lf 6420223621556246741008) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125925) (lf 1130484879457419272) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 1108013062084804712) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091565) (lf 129757942218856) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911367) (lf 105564659515436) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308920467) (lf 137998239137806) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 1098953083654111240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041811574325428) (lf 1153049059096592422) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782145159) (lf 92369580261406) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992488) (lf 16845832248) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 101164599672846) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 8781713156148537688168) (lf 3326231) (lf 3326231))) (node (node (lf 127004935774343) (lf 7822320301741961707564) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702576) (lf 138003205521456) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 7969822184643240591382) (lf 1892455) (lf 1892455)) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3342709) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 8855401021365870575662) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295801989) (lf 1130534360702631992) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 101166210285606) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 1130533257969762312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 129757137682572) (lf 6789041405042750504968) (lf 129757137682572) (lf 129757137682572)) (node (lf 1974385) (lf 9002758795676143108132) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 1572928) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859460757) (lf 1130493676355878932) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 8707836055084459556872) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719085) (lf 1071984262045827120) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386137229) (lf 7895981175048344272936) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 90170355744804) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1044913185855242254) (lf 1843297) (lf 1843297)) (lf 3457325))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 8855401025763917086774) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 1107993270875504708) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388457) (lf 2097200) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940491) (lf 100066027552796) (lf 9731940491) (lf 9731940491)) (node (lf 35737416622125) (lf 747682759690207244) (lf 35737416622125) (lf 35737416622125)) (node (lf 7584096273) (lf 129751499767816) (lf 7584096273) (lf 7584096273)) (node (lf 140753663541484) (lf 1153029267752779812) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46731190509587) (lf 6420223628153316507676) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 1130537656821645332) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 101164465455116) (lf 53332287332425) (lf 53332287332425)) (node (lf 1157563658807279808) (lf 9076770962947600744504) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1351717) (lf 8855256902879259574312) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 1130538757407031332) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 135249863294996) (lf 1892581) (lf 1892581)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 138552693194836) (lf 15772016811) (lf 15772016811)) (node (lf 5973286921) (lf 1130531064315183192) (lf 5973286921) (lf 5973286921)) (node (lf 1941613) (lf 17181474884) (lf 1941613) (lf 1941613))) (node (node (lf 2080514063) (lf 95668786282536) (lf 2080514063) (lf 2080514063)) (node (lf 62126769446953) (lf 1130537656284774412) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 7969741112153366380552) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 1071947978161651750) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087519248516) (lf 9298113862040845713436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651826838) (lf 1130533258909286422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 1153030365653811212) (lf 2056413) (lf 2056413)) (node (lf 3260681) (lf 1153040265150922822) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682631049348) (lf 9298239969427482083368) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4228243487) (lf 1098969578946330662) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 91269531746326) (lf 7852564517) (lf 7852564517)) (lf 3260753))) (node (node (node (lf 9740205152082650513412) (lf 8264898028930557345808) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 16845438984) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262138234951729288) (lf 1130537662727225452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 17181769832) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206245908618) (lf 131952938975276) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412501) (lf 891797947900542990) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 7305739390291907379208) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 1062950674377408560) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870385950048390) (lf 7379472335485979164702) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532881064) (lf 16845946950) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369941) (lf 127552879132686) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 1153056760107286632) (lf 3359007) (lf 3359007))) (node (node (lf 819750800968704134) (lf 116559775957036) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 106115624304824) (lf 130852286480432) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 1153030366324899862) (lf 7047274535) (lf 7047274535)) (lf 3539297))))) (node (node (node (node (node (lf 90119) (lf 3260777) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 138005219033136) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 11006246948) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261111943) (lf 7379472327789397770256) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877763625100) (lf 85221278351368) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663115) (lf 1130538762775740532) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 135255903092846) (lf 7584210991) (lf 7584210991))) (node (node (lf 26939175854093) (lf 131953073193006) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740197) (lf 1130531059349127182) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003847) (lf 7305793433487435923464) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 1044942872669356080) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 95668115193886) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 15838961772) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 6125057700878335901710) (lf 16980386013) (lf 16980386013)) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3342711) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 7379517383576880857140) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 891820488761327684) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129453998121) (lf 130853024677926) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 7896107262643771342864) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 1107970729612066824) (lf 105015105872015) (lf 105015105872015)) (node (lf 581647) (lf 82472499068936) (lf 581647) (lf 581647)) (node (lf 62129856913457) (lf 972867685371478052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 828747553519894548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 9076842994153359736840) (lf 135804116066455) (lf 135804116066455)) (node (lf 25636552814) (lf 140753326932016) (lf 25636552814) (lf 25636552814))) (node (node (lf 8117414155484147122316) (lf 7084333443002902364200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 891802896575283236) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 8781541969884674048014) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244337))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468516) (lf 109964048269376) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 4899528713) (lf 1044943975603830854) (lf 4899528713) (lf 4899528713)) (node (lf 1049465172316979368) (lf 130854232637496) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95117487743109) (lf 138548935098396) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688745) (lf 882790748511567884) (lf 62125695688745) (lf 62125695688745)) (node (lf 16309199059) (lf 7231862342004387381256) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 1153030367264423972) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 7379472334386467536924) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 747682760361295894) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764553) (lf 17181016076) (lf 119311441764553) (lf 119311441764553)) (node (lf 3219847) (lf 8781713129760258621496) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927599102173188) (lf 7896107275837910876200) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 16980091061) (lf 882796796832153638) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 1044916484390125588) (lf 1990891) (lf 1990891)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 8855139796094808195088) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 138554572243056) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 1130538760896692312) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 135253218738246) (lf 16175177963) (lf 16175177963))) (node (node (lf 81604190059559036492267526) (lf 117659019165736) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91882494649641645491159056) (lf 10403037198) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 134704738771141) (lf 1153012773199069192) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 7305793449980110340134) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238822162438) (lf 6346436652957855711262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558569) (lf 11007123492) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 6789077437138304417806) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 1153052359779008582) (lf 3244301) (lf 3244301))) (node (node (lf 10847144907794660253702) (lf 8855220876281263800364) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953575583) (lf 101165472088112) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 130851950936086) (lf 15638241445) (lf 15638241445)) (lf 3473751)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 8855256906177794457646) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910847266820) (lf 1130512370469748792) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638257863) (lf 118758262374436) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261177481) (lf 9297933711458680799248) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189316623) (lf 882790748243132424) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611397) (lf 8707493781512778776584) (lf 15906611397) (lf 15906611397)) (node (lf 132507192058031) (lf 17181884534) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473615) (lf 116560447045686) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447589) (lf 1098963530759962638) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 8781532959386884407304) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056435) (lf 1044943972181000240) (lf 2056435) (lf 2056435))) (node (node (lf 1302683) (lf 105563719991326) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 16509747227) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 747675606690611214) (lf 14832803997) (lf 14832803997)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 109963242962996) (lf 57728185999369) (lf 57728185999369)) (node (lf 126458200129735) (lf 1044942876092203076) (lf 126458200129735) (lf 126458200129735)) (node (lf 13282128667113555558440) (lf 13153894448) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957888523) (lf 8855446040869469945872) (lf 24740957888523) (lf 24740957888523)) (node (lf 855780147877691534) (lf 698139315498287116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1504262753647902734) (lf 91268592222216) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7584194609) (lf 1098968476816900132) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 891797948303196180) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 1153051256106614792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224686305) (lf 8560172056890246201400) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 105014031999119) (lf 95668786282536) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074925) (lf 1044925283906158628) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668568) (lf 9076770939857856561166) (lf 140752589668568) (lf 140752589668568)) (lf 3211577))) (node (node (node (lf 4764803079) (lf 92368640737296) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962452104) (lf 138551351017536) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5973286981) (lf 1130534361642156102) (lf 5973286981) (lf 5973286981)) (node (lf 13355938164705535279146) (lf 108864805060676) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11611021453) (lf 100066161770526) (lf 11611021453) (lf 11611021453)) (node (lf 35737416605737) (lf 972862741059141644) (lf 35737416605737) (lf 35737416605737)) (node (lf 16309182611) (lf 8707601867903835865096) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1153049058962374692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 882790749182656534) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311374647496) (lf 8560036924712169029644) (lf 119311374647496) (lf 119311374647496)) (node (lf 3416479) (lf 8560262135479863541828) (lf 3416479) (lf 3416479))) (node (node (lf 125906229469349) (lf 8855392010868080934952) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 972868789379727398) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1153029266679037972) (lf 7852597349) (lf 7852597349)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 7084261372214724771856) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 698136016694919176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906181) (lf 1130534363923857512) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175177957) (lf 130856380121176) (lf 16175177957) (lf 16175177957))) (node (node (lf 96216999387271) (lf 138549740404776) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 747682759824424974) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 1044909887320358920) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 1153030367398641702) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985488007) (lf 7379454321087469649950) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 1269808) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 90169483231246) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 9076843038133824847960) (lf 3277077) (lf 3277077))) (node (node (lf 96218610196615) (lf 98967589650476) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 108862053597232) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 828744798566744086) (lf 16443547845) (lf 16443547845)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 7896107279136445759534) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495621) (lf 1130531062167699512) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 135250937036836) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 7895990169053459496976) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637770711055) (lf 1130522262853320712) (lf 34637770711055) (lf 34637770711055)) (node (lf 129757137682628) (lf 6051171642093026263048) (lf 129757137682628) (lf 129757137682628)) (node (lf 131957436268718) (lf 7969741127546529169444) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 3288473609) (lf 116561118134336) (lf 3288473609) (lf 3288473609)) (node (lf 134702591025317) (lf 10403086356) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 8707754990291166740488) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436585663037500) (lf 1062968266563715120) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10478164980977407000588) (lf 6420241649148895789096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 2097403) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1153012773601722382) (lf 15101321431) (lf 15101321431)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335497) (lf 138550545711156) (lf 101716168335497) (lf 101716168335497)) (node (lf 126458200121478) (lf 1130534361507938372) (lf 126458200121478) (lf 126458200121478)) (node (lf 132506789404841) (lf 15838576688) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887652997285959254020) (lf 86871887822876) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 16845471756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 925793) (lf 108860778528776) (lf 925793) (lf 925793)) (node (lf 141303419363561) (lf 8560118002699601379364) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 2064508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 1130533258775068692) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 78074720927756) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304157569248) (lf 9076689898154307928120) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 999903581552459926) (lf 98967321215016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107757) (lf 1130534359360454692) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 1153052356020912142) (lf 942183) (lf 942183)) (lf 3506491))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 8855401042256591503444) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 1130538759688732742) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 130855037943876) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 1294366) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 1071941932861472780) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327403610181) (lf 747672308155727880) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 972868784883105830) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087519248530) (lf 109961632350236) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925158) (lf 1130522263792844822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 8707691942095406694412) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 1153056757691367492) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631073957) (lf 8855446054063609479208) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4228309039) (lf 1130533259983028262) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 9003074038853966594068) (lf 7315693637) (lf 7315693637)) (lf 3342663))) (node (node (node (lf 9740061023700435124228) (lf 6715371526736136437776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915460010125) (lf 698140414741495816) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296258756) (lf 1130538761970434152) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175177901) (lf 130857453863016) (lf 16175177901) (lf 16175177901))) (node (node (lf 6420178585566483398790) (lf 109962706092076) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1089971177462849682) (lf 1130504671069667342) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9002984002601856041108) (lf 1107960283043069960) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1153052357631524902) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 9297915704756752678942) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565532897460) (lf 13154607172) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321749) (lf 107761669537806) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 1153051262549065832) (lf 3375389) (lf 3375389))) (node (node (lf 100617059360903) (lf 7896107278036934131756) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047669808) (lf 127553751547952) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449944167) (lf 9076626829067826954262) (lf 7449944167) (lf 7449944167)) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3162487) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 117659421818926) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276696404100) (lf 1098979474550980664) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870068535266164902) (lf 107763280150566) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 98965710602256) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 1071941932593037320) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970471896088716) (lf 7969633025762309292040) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856946281) (lf 1153012775078117412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 138551351017536) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322458773) (lf 747682760227078164) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 8781623031379431981064) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 1099005860212703280) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 846763051944411276) (lf 8855211866882985787432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056363) (lf 137999715532836) (lf 2056363) (lf 2056363)) (node (lf 6510321753) (lf 1071934784022118414) (lf 6510321753) (lf 6510321753)) (lf 3408175))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160357) (lf 117659958689846) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 1130538759554515012) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474212521) (lf 107764488110136) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049483) (lf 105563585773596) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189365777) (lf 1130494775330652172) (lf 26941189365777) (lf 26941189365777)) (node (lf 1513271053890682896) (lf 130851011411976) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 140753663541480) (lf 7969885242734605287460) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 29139004465157) (lf 7379454319987958022172) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 1130538756333289492) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565960) (lf 108861046964236) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303352131776) (lf 8707908139066776682552) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 29140078370853) (lf 100066832859176) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 140748495478820) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 17181081620) (lf 1925349) (lf 1925349)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981860438154) (lf 123159664394326) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7047028745) (lf 1130533263338471512) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930605) (lf 118760544075846) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 98967321215016) (lf 3154255887) (lf 3154255887)) (node (lf 62125695639569) (lf 1107970729880502284) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762974726248130400632852) (lf 8560036922513145774088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 1098969576328527910) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 9298122869240100470812) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1071941933532561430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 8707836057283482812428) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 8707908146763358076998) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 138549740404776) (lf 1368103) (lf 1368103)) (node (lf 516143) (lf 1130537658029604902) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 10066722838) (lf 6778560549) (lf 6778560549)) (lf 3293521))) (node (node (node (lf 9740205152083120300038) (lf 8855193839290336739344) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877763674276) (lf 738675560167014408) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258696) (lf 1099009161364930670) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980484269) (lf 130857722298476) (lf 16980484269) (lf 16980484269))) (node (node (lf 783713206245908614) (lf 1409068) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638464533) (lf 1130512367651176462) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 8560117987306438590472) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805189939383) (lf 1071957873766367280) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963870386419851398) (lf 94568603549726) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516157) (lf 14496235547) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 130851414065166) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 1035927981531660455) (lf 117659287601196) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1153027620231151800) (lf 138004682096688) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 8560262110191096102934) (lf 7986864231) (lf 7986864231)) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 98967723868206) (lf 26940786663461) (lf 26940786663461)) (node (lf 1459221260487163973) (lf 17181138992) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 6912794663) (lf 101166076067876) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 8264916043329066860560) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 137997836484616) (lf 1433647) (lf 1433647)) (node (lf 15906463941) (lf 76974940848136) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 17181818990) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973581) (lf 1425454) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 1130533258372415502) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003799) (lf 7969876220142187741192) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805122822326) (lf 1071964470836232240) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 221203) (lf 98966650126366) (lf 221203) (lf 221203)) (node (lf 1548459) (lf 15973179502) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 738668407435853838) (lf 15101304989) (lf 15101304989)) (lf 3260709))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 7896026217641687826484) (lf 31339370061833) (lf 31339370061833)) (node (lf 118210990497927) (lf 1130512371275055172) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 135251071254566) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 8855337954478412857360) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 1130538755527983112) (lf 131404458746023) (lf 131404458746023)) (node (lf 909327) (lf 8559964864919107715080) (lf 909327) (lf 909327)) (node (lf 7584210993) (lf 1044925280483147812) (lf 7584210993) (lf 7584210993))) (node (node (lf 1543675923) (lf 1736788) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1130504671472320532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1153049057083326472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25636552766) (lf 1099009158747635760) (lf 25636552766) (lf 25636552766))) (node (node (lf 1288063580369010710) (lf 7379481348182792060968) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362575917) (lf 1130512369127571492) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095064) (lf 9076689875064563744782) (lf 123709958095064) (lf 123709958095064)) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 116561118134336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745223) (lf 1130531063107223622) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110232232) (lf 134152767569976) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731940485) (lf 92369580261406) (lf 9731940485) (lf 9731940485)) (node (lf 35737416622097) (lf 1130511268005314572) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 7305649318299359805448) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 8560262117887677497380) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 94568469331996) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505339063) (lf 1130494776001740822) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 6789140486433576091660) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260675) (lf 7969885260326791331908) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 8855337967672552390696) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 1130511269750145062) (lf 12684992669) (lf 12684992669)) (node (lf 133056612319460) (lf 1098959680723877908) (lf 133056612319460) (lf 133056612319460)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 137997836312584) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906183) (lf 140754334449752) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057873069) (lf 17181491270) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365067) (lf 123156577386536) (lf 87420906365067) (lf 87420906365067)) (node (lf 3691421747) (lf 16845488142) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 882780298319101960) (lf 119311307415701) (lf 119311307415701)) (node (lf 134705544077493) (lf 8560172046994641551398) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 6420223629252828135454) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 16845668388) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 7305586271203111387150) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 1153055658313941062) (lf 3162383) (lf 3162383))) (node (node (lf 10847144912192706764806) (lf 95669054717996) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12819292335) (lf 138001057775664) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 135249997512726) (lf 16443613413) (lf 16443613413)) (lf 3178841)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 100067235512366) (lf 31339370061863) (lf 31339370061863)) (node (lf 1459221260487139332) (lf 972878684984377400) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831))) (node (node (lf 756683911430455428) (lf 6715398548333900709904) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026184060967) (lf 1130511267736879112) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832672909) (lf 9076428662987640897544) (lf 14832672909) (lf 14832672909)) (node (lf 131957436268774) (lf 747687701318516772) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 26939175837705) (lf 1490998) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916265447573) (lf 1107970730014720014) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415315) (lf 1153029265873731592) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056427) (lf 1062958370958917680) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 117658348077086) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 16510050422) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 7305658328797149446158) (lf 2072797) (lf 2072797)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335525) (lf 116560312827956) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661167575174) (lf 1130531062973005892) (lf 117661167575174) (lf 117661167575174)) (node (lf 13282160193960348811304) (lf 13288128560) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 1130484879725854732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794697) (lf 9127198728) (lf 794697) (lf 794697)) (node (lf 7584161841) (lf 1107975676205858852) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1130512368053829652) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 1153052355618258952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224686273) (lf 1153029269094957112) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 122606218043535) (lf 9297942731852075089960) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094074909) (lf 1130531060825522212) (lf 4094074909) (lf 4094074909)) (node (lf 140752589652184) (lf 1153040261392826382) (lf 140752589652184) (lf 140752589652184)) (lf 3359035))) (node (node (node (lf 1543626759) (lf 94567664025616) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 1098987171132375110) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 118760409858116) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 105563719991326) (lf 10537246853) (lf 10537246853)) (node (lf 26941055115281) (lf 1130522263121756172) (lf 26941055115281) (lf 26941055115281)) (node (lf 1089988771796639890) (lf 8781388844198808289288) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2007157) (lf 828753594659766310) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 1130511268676403222) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 891789696731316236) (lf 123159866687688) (lf 123159866687688)) (node (lf 3482023) (lf 8781695121958818873412) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 116559507521576) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 1130522264866586662) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1153030366190682132) (lf 7047258181) (lf 7047258181)) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 7379409277394614468624) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421238059478307651596) (lf 1130481580922486792) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502109321) (lf 1099005862830047336) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057823917) (lf 135254426697816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938927759) (lf 95669054717996) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 1130494775464869902) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 1062924286098276360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 8560262118987189125158) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532423) (lf 7895963155152276619294) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719529) (lf 2056240) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 91268994875406) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 1153049062452035672) (lf 3162391) (lf 3162391))) (node (node (lf 127005338443943) (lf 8855301941074556616748) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738222010417) (lf 138001997414448) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547813) (lf 972859988790083606) (lf 16443547813) (lf 16443547813)) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 8855337970971087274030) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 1130533261190987832) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 17181212708) (lf 16577781959) (lf 16577781959))) (node (node (lf 900812294115631238) (lf 8264925050528321617936) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 61026049777679) (lf 1044920334828765192) (lf 61026049777679) (lf 61026049777679)) (node (lf 120959836651660) (lf 6124958618387998687240) (lf 120959836651660) (lf 120959836651660)) (node (lf 131957436235950) (lf 8560036937906308562980) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 79724190736521) (lf 117660629778496) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 16845537300) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 1153030365385375752) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585662906428) (lf 1108004263508508720) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10478164998020038606868) (lf 7084324435803647606824) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 747687708499165220) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 828740400520232974) (lf 15101321375) (lf 15101321375)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160359) (lf 105565330604086) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 1098986071620747332) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 15972810800) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86321394720907) (lf 92369446043676) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 738675560435449868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794641) (lf 118756383326216) (lf 794641) (lf 794641)) (node (lf 141303419347177) (lf 8707691955289546227748) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 6198817663272125448220) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 1071941933398343700) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106603593) (lf 90169349013516) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304157569216) (lf 1153030368606601272) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 999903581552459918) (lf 7379517376979811090472) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107741) (lf 1130537657895387172) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 9932505108) (lf 942187) (lf 942187)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 105562780467216) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 123159530176596) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 140750777180230) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 134153572876356) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 1130534357749841932) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 7231871349203642138632) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798452) (lf 1044926379994775590) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 954862087049461892) (lf 8855392004271011168284) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 1044920335768289302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 9076626823570268815372) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 8560262136579375169606) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284316102788) (lf 123156577386536) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4228309023) (lf 1071947981182058534) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 9076897043945958047764) (lf 7315693605) (lf 7315693605)) (lf 3457359))) (node (node (node (lf 9740205138888510980100) (lf 7084306408210998558736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 1130485978969063432) (lf 130304812884133) (lf 130304812884133)) (node (lf 972888033719779464) (lf 140753058881640) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484325) (lf 134155988795496) (lf 16980484325) (lf 16980484325))) (node (node (lf 711647915559436422) (lf 116559775957036) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482805) (lf 882790748645785614) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 140746615554056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 891813885987192880) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191810515078) (lf 6420241643651337650206) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717040857256) (lf 16845930564) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389402717) (lf 108861181181966) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 1153052362060709992) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 8855337969871575646252) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187618913452080) (lf 138004279394352) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7986815079) (lf 1153022669743390742) (lf 7986815079) (lf 7986815079)) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3211639) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 8855446057362144362542) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 1130537659237564472) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841))) (node (node (lf 80396297311661228071944203) (lf 100065222246416) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 1130534357481406472) (lf 96218744414351) (lf 96218744414351)) (node (lf 129757137633420) (lf 8559928836122088685576) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584211053) (lf 828752495148138532) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731948684) (lf 131954818023496) (lf 9731948684) (lf 9731948684)) (node (lf 6936804533563976614036) (lf 1130494775867523092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1153040260990173192) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 140753058463792) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990878240020267148) (lf 94569274638376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056347) (lf 828752501791981604) (lf 2056347) (lf 2056347)) (node (lf 193520556802136) (lf 140747018207246) (lf 193520556802136) (lf 193520556802136)) (lf 3457327))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 9298122883533751631926) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 140750642962500) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 108863999754296) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10537246859) (lf 117658213859356) (lf 10537246859) (lf 10537246859)) (node (lf 62125695688749) (lf 85221546786828) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 135249057988616) (lf 5839167571) (lf 5839167571)) (node (lf 140753663525096) (lf 8560181053094384680996) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 46732801187861) (lf 8264898035527627112476) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 16845553686) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549287205854937160) (lf 118756651761676) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1157563658807279808) (lf 8781695115361749106744) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10773132750418941878276) (lf 7896071247040891846696) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16980123837) (lf 91269867372582) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 738671705970737172) (lf 1990885) (lf 1990885)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 1071975468972752984) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792429613) (lf 127556637229126) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080497675) (lf 105564391079976) (lf 2080497675) (lf 2080497675)) (node (lf 62126769446929) (lf 1130538755796418572) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400518164) (lf 8707610875103090622472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706483601589) (lf 140748628820006) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650327059) (lf 123155772080156) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 1130534358420930582) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 8707908114877520871436) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 9076843028238220197958) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 7084333445201925619756) (lf 30239724216359) (lf 30239724216359)) (node (lf 516127) (lf 1107976778201088038) (lf 516127) (lf 516127)) (node (lf 15906709733) (lf 108861718052886) (lf 15906709733) (lf 15906709733)) (lf 3162451))) (node (node (node (lf 9740205152083120300036) (lf 92368640737296) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1062944631225090188) (lf 1130493675550572552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296242312) (lf 1130537662861443182) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007368016167084) (lf 135255768875116) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 783713206178758790) (lf 138550008840236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 972862741193359374) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 8707691939896383438856) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259798) (lf 1107986671322202160) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7896026205551422750854) (lf 7084333437505344225310) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 16846094424) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 134149948997646) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 1035923583082487942) (lf 8855446056262632734764) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 140750441922748) (lf 134150821412912) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 8707908120375079010326) (lf 7449927751) (lf 7449927751)) (lf 3178857))))) (node (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 7084369475098456277038) (lf 31338833174565) (lf 31338833174565)) (node (lf 1459212463588810756) (lf 882806692436803640) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16040927463) (lf 107763145932836) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499205) (lf 8855211853688846254096) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189349415) (lf 828747552714588168) (lf 26941189349415) (lf 26941189349415)) (node (lf 13624713357) (lf 6124949611188743929864) (lf 13624713357) (lf 13624713357)) (node (lf 909359) (lf 135256305746036) (lf 909359) (lf 909359))) (node (node (lf 26939175854089) (lf 105565196386356) (lf 26939175854089) (lf 26939175854089)) (node (lf 99517816152213) (lf 1071941932995690510) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 8560172030501967134728) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 140750642249776) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 221195) (lf 9297969747952281223198) (lf 221195) (lf 221195)) (node (lf 1548443) (lf 16846274670) (lf 1548443) (lf 1548443)) (node (lf 1810645) (lf 7305649321597894688782) (lf 1810645) (lf 1810645)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 105565196386356) (lf 57728186064937) (lf 57728186064937)) (node (lf 127007083520135) (lf 972885282054144068) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282160193960349040680) (lf 17181229094) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7453250302387237781643) (lf 116557896908816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 140747891343368) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698319) (lf 8707538817509052563464) (lf 7449698319) (lf 7449698319)) (node (lf 7584194665) (lf 1062939679261065252) (lf 7584194665) (lf 7584194665))) (node (node (lf 82814444134824463330082835) (lf 138552693194836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424645268) (lf 882790749048438804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 8781713103371979554824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25636487230) (lf 140753461166128) (lf 25636487230) (lf 25636487230))) (node (node (lf 1288063580369010702) (lf 7895990182247599030312) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4362575901) (lf 972867689868099620) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 1153030365788028942) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 85771570872336) (lf 1543577607) (lf 1543577607)) (node (lf 8560118005452542083208) (lf 117660629778496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 1130533262130511942) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992018976014504) (lf 135252279214136) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 95118293082253) (lf 94568603549726) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446959) (lf 891797947766325260) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 7969732104954111623176) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 8707836070477622345764) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 9297933718055750565916) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 85222217875478) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 7305649320498383061004) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326211) (lf 8560181070686570725444) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552453) (lf 109962437656616) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091053) (lf 891803996086911014) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 8707691946493453205524) (lf 1876069) (lf 1876069)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 6198817656675055681552) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 698134917183275016) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125705) (lf 1130533264412213352) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980484331) (lf 127557845188696) (lf 16980484331) (lf 16980484331))) (node (node (lf 96216999387275) (lf 131952670539816) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 738675560569667598) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 891787497708060680) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 1153029267886997542) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118208171532435) (lf 6715371534432717832222) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405154423445291048) (lf 11141341222) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2056403) (lf 7969669057857863204878) (lf 2056403) (lf 2056403)) (node (lf 3490067) (lf 1153056757825585222) (lf 3490067) (lf 3490067))) (node (node (lf 10847144912193109417990) (lf 9297942734051098345516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12819292319) (lf 107762541953072) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 17181098006) (lf 15906676933) (lf 15906676933)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 8855301942174068244526) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295834821) (lf 1130522266074546232) (lf 14295834821) (lf 14295834821)) (node (lf 16577847527) (lf 129753378816036) (lf 16577847527) (lf 16577847527))) (node (node (lf 900799099506311300) (lf 7084333429808762830864) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026184060943) (lf 891797947497889800) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906414733) (lf 1152998479547695112) (lf 15906414733) (lf 15906414733)) (node (lf 1080995317913796782) (lf 6789149506826970382372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140957193) (lf 138550679928886) (lf 1140957193) (lf 1140957193)) (node (lf 134702859493557) (lf 1130538755930636302) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 7969885227341442498568) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 140750776483888) (lf 2072701) (lf 2072701))) (node (node (lf 1269899) (lf 131951999451166) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 16846340214) (lf 1564827) (lf 1564827)) (node (lf 1810589) (lf 8560036925811680657422) (lf 1810589) (lf 1810589)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 123157382692916) (lf 92919941079177) (lf 92919941079177)) (node (lf 126457260597382) (lf 1130533261996294212) (lf 126457260597382) (lf 126457260597382)) (node (lf 13282160193960214593576) (lf 14496235568) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9887580933094851559428) (lf 131951059927056) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071952929991475342) (lf 698140415009931276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 925769) (lf 101164197019656) (lf 925769) (lf 925769)) (node (lf 132507192107241) (lf 140748494602276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 1966192) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1130522263658627092) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1153055654153191432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224555201) (lf 7969885253729721565240) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 855771350710796430) (lf 6715425583125804515368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107765) (lf 1130533259848810532) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 8707908115977032499214) (lf 843877) (lf 843877)) (lf 3391803))) (node (node (node (lf 2617368583) (lf 95667175669776) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 9298122893429356281928) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 1130537660177088582) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 127556503011396) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988677) (lf 109961766567966) (lf 11610988677) (lf 11610988677)) (node (lf 62125695672361) (lf 1044920335097200652) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 9002749773083725561864) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 882796790993518630) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733704834072708) (lf 9297978754052024352796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 891797948437413910) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671304) (lf 972854491231944716) (lf 123159866671304) (lf 123159866671304)) (node (lf 3514795) (lf 1153049061109858372) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 8855401018067335692328) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 1044926383417786406) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 8707908119275567382548) (lf 7047258149) (lf 7047258149)) (lf 3260743))) (node (node (node (lf 1122313) (lf 6346436645261274316816) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 698139315229851656) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 1130537662458789992) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980517101) (lf 17181638744) (lf 16980517101) (lf 16980517101))) (node (node (lf 96217938911371) (lf 100067101294636) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 85221681004558) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 1071931485487235080) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298262528114529304756) (lf 8707908129171172032550) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 8855193846986918133790) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703145) (lf 12349300792) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956932425629850) (lf 9529851918) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 1153055659521900632) (lf 3277079) (lf 3277079))) (node (node (lf 127005875314855) (lf 105564659515436) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702584) (lf 118757658394672) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 7305739397988488773654) (lf 15369543845) (lf 15369543845)) (lf 3318163)))) (node (node (node (node (lf 80273610948740) (lf 3277173) (lf 80273610948740) (lf 80273610948740)) (node (lf 57727112241161) (lf 8855392014166615818286) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369674949) (lf 1071957876786708536) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 11140464678) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812294115631236) (lf 8855220860888101011472) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 91277957943850287122169894) (lf 1130531058946473992) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 129755929673868) (lf 639585917098639368) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407344877742) (lf 8707610890496253411364) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 131954281152576) (lf 79724123619464) (lf 79724123619464)) (node (lf 103915996881045) (lf 738675560972320788) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 8560262102494514708488) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585126035516) (lf 1062977062656868400) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10478164998020038606860) (lf 7379472340983537303592) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 1130494776941264932) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 891790796242944014) (lf 14967038111) (lf 14967038111)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 109963377180726) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528773) (lf 1130537660042870852) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 16509747248) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95117487743115) (lf 94568469331996) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189365801) (lf 1130493675819008012) (lf 26941189365801) (lf 26941189365801)) (node (lf 925713) (lf 127552476479496) (lf 925713) (lf 925713)) (node (lf 132507124990184) (lf 8560172045895129923620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 29139004465171) (lf 86871887822876) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 1130534358286712852) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 9395634188) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304157438144) (lf 8781623057767711047736) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8191210140077751713934) (lf 7896026211044618059816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 1107975678689460260) (lf 12953559221) (lf 12953559221)) (node (lf 1594336947366314084) (lf 101165002326036) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 109960827043856) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 131955623329876) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 1044953871208480856) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023324234301610) (lf 135253084520516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 94569274638376) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416572945) (lf 1098963530625744908) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327403610133) (lf 7305658325498614562824) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 1062940778772693030) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 1130531059885998102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 8707754992490189996044) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 8781623065464292442182) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682362613892) (lf 131952670539816) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 516151) (lf 1130534359494672422) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 90170020102166) (lf 7852564549) (lf 7852564549)) (lf 3244369))) (node (node (node (lf 79791760605864921497911300) (lf 7379454313390888255504) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 10402988040) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 1130534364192292972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590573) (lf 135255500439656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783705509597364358) (lf 117659287601196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579221) (lf 1130511268139532302) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834291348) (lf 7231952413996934955016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13798700558169410289718) (lf 1044936275599491120) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963870386419851410) (lf 6641602572536254922782) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105565532897448) (lf 13288824902) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321693) (lf 118756785979406) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 1153055660595642472) (lf 3490077) (lf 3490077))) (node (node (lf 127005338427527) (lf 109962706092076) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197744825) (lf 138004547862576) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 8560181045397803286550) (lf 7047274567) (lf 7047274567)) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 123156980039726) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839069255) (lf 1130538758749208632) (lf 5839069255) (lf 5839069255)) (node (lf 62129454227529) (lf 118758396592166) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 8855301925681393827856) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 1098963530357309448) (lf 131403384971431) (lf 131403384971431)) (node (lf 614471) (lf 8707502788712033533960) (lf 614471) (lf 614471)) (node (lf 62129856946225) (lf 882795691481890852) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731948680) (lf 1638472) (lf 9731948680) (lf 9731948680)) (node (lf 9002857885867424759972) (lf 85222083657748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 8707908112678497615880) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 1071986461069115440) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873428) (lf 6641611585233067819048) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150015983770) (lf 1130504672546062372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490649) (lf 1153029266276384782) (lf 141302345490649) (lf 141302345490649)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160329) (lf 123157516910646) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973286983) (lf 972886381565771846) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461640) (lf 118759604551736) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11610988683) (lf 131951865233436) (lf 11610988683) (lf 11610988683)) (node (lf 35737416622121) (lf 137998104920076) (lf 35737416622121) (lf 35737416622121)) (node (lf 12470512451469814947858) (lf 17180983304) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986913395) (lf 8707755005684329529380) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981059645083369476) (lf 8855193845887406506012) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669491) (lf 738675561106538518) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549291054346977352) (lf 130851279847436) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3162371) (lf 9076843020541638803512) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927599370633253) (lf 8855301938875533361192) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12685058221) (lf 137999849750566) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 8707601874500905631764) (lf 1925351) (lf 1925351)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 1179664) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 131956428636256) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502125765) (lf 1130534362850115672) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788193594314408036) (lf 129755660517446) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2080497671) (lf 109962437656616) (lf 2080497671) (lf 2080497671)) (node (lf 91882494649641645491191848) (lf 698140415144149006) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311307530437) (lf 8781397851398063046664) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 8560118003799113007142) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836371475) (lf 131951865233436) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 1130537656955863062) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 1153049057351761932) (lf 1827019) (lf 1827019)) (node (lf 3457291) (lf 1153049061244076102) (lf 3457291) (lf 3457291))) (node (node (lf 10846928735012546469894) (lf 7379481350381815316524) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12953575607) (lf 1130538757541249062) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 118757322850326) (lf 16443580645) (lf 16443580645)) (lf 3342675))) (node (node (node (lf 92918464454791) (lf 6420241635954756255760) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674252) (lf 747682759421771784) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 1108016360619688046) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 17181802604) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 100067235512366) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 1130522263255973902) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 8781478916191355863048) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259766) (lf 891820483057057840) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269787) (lf 7379481342685233922078) (lf 1269787) (lf 1269787)) (node (lf 11584834534455200006170) (lf 15570526312) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305045) (lf 135249460641806) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 1035927981128999046) (lf 123156845821996) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 140750441922744) (lf 138005084799024) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 9076843001849941131286) (lf 7449927719) (lf 7449927719)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p33159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff2885c28d03c5442633e85c30dcd441e2eb84d30815441634088ae8a5b118c837452b8a561574296501180d64042881c4c10a51440636185eb0b8943fe26a840aa1fb17ac2719070a1f70cdc87148078f6a201c31350f98c02141c21050f7a18e012c40290f580f21d6e3f7875aa1e7016c04943598c2a017c218435786ae0e2c1ac50f18bbe190a877c2850d2543b6198821503ca420c31650eb8a3210c20b9c00f001605ca874c00b02e9439e10981e321cb425c03c50e38bf2014c0f250e1824a0cbc0f281630f22437e408876ea1bb08fc86dc47101290c9e032842e86470c9c1c18322a1b315fc86bc5930b493fb60358fec82f7145c215417782f6004c0bb436586ca242286ad0d521ae383410f8e40a1af088c1158e04a1ab32dc65782211951434e7448e15060236ea868c03903a1433e094814e8de315fc2a385a48dd71bc42de86eaa19b005405e8f9ea197160c39585a88f33204c3cc50c98e6a16aa863c5f70c5543162f781d8905b13842b7479b853220b4417879aa187193434750c1813e034a85fc6c30bd61ba285ec6970d6d06d61c383810b2a06d285dc3e707d2080285cc3e506a142de0948174a16b16e42dd868e9f273e4c14c50b38f6a201a858c02504d207027d7c12902a91c1638487368e031c042e08704907f062c7d7856e904b185c10045ad87c2401a2d5c5ad0aa616aa3d3c83f104a1e9a857c6ff0dfa0d3c29341a183120682856c5950b4942ae26186caa1531f3440ac8291029429e04f80f4a14b094c00b50a386620792850c3e107f1427e02b8420902f204440b509d85ce0e7a84dc387073209e284cc1e5212f1a543a950958262143c266509384664246309908f80ba07f2646c11102263232846c4df20e1422e03b87818f0242264148754a10f20043d1c81f0f45421631481e321071a543fe47db8fde1f6a840c8270f3d41fe03b907d8f96209c3a9507b8026005407a507988b61104548507784a20aaa83acc1d05f62ce2839c8310fc320943f0507188da41be01a841a8d8f171438586c70add41b6235863ea0d7181c320493d896624f214dc0d505351d2e416874b0fe61672388c5750e2141a641387caa0cf419c8348e21040a3832834c21d04223802833ce031c62082c70b50658ab615b424a506380b6023a830c2ab0d21216e42d885302c22122389c3af0e25417e303863ea0bb184c2e246c58e161b1282dc5cd089a102282cc7630f051b16362856ea0af0bec2e78029038541562e684510c55414e1b3878b104e1ea2828c111021634ca827c6e30e3941360948150a097161c2078494a067060c1ec80e1034d1eee1e690328e3f1fd43fb87ba8367062c0d944018302167426b819482b3163438f415382a6003c0ac43ff806617b4189823903ad025e200838107fd025604b800b0129412600a80130b2e03d23a1c7550e8300243a18740a00701a480150478e4e411641c87f0a007148c8015043868e08d40ff50418d4617cc316503f8b9e070281ec4e70a9140ee177839ea073161c24c503785ce0d4a81ac03f02a940ce1d483f0a063407c3d5502f802a05d2816c8270ff940ae0948178a053010400b5027898215ba80cd0190a794096230901aa047094413c476990521da2810cb09160e15ba3e3c7ef0f8d407e41487808e071b0c381501d85ea0dca80dc60b085d04ae095839e8f1300f418d81548e931d243c440a7831e029a80cc8030fcf20443f35017814a03d280ac6110c320ab2805cfdd15dd1de680587789f2f19fc15847d59f2e1f52809c64d0d19404630c842ea01f185c0ff500d825205ca805c83b0fe140260a48143002d401e12882b0a00b161c27750038c2a10ca800c61908653fa60c48fe89fff18641004ffd87760ff27fdc4c109e93fe63e18763903e1d8a7fbc3bd07f93f9e0c48fe68ed720443b5480d903e20327fac6c30dcd3fce2c084949fe3160c1e187090e3d3fbe41487c09fdb18640ff4feb8eea1fca3a6c74d0fa93f6e0c48fda9fd3163c7f3c3bb03413f960e18fe38f8e1fbc3c34fe187723efa1fac58f07e93f6e2c88fda9fbf1f0441487fe9fbb062c0c780f49fb70f240d04fd99f9e3f5e326867c9fab183c3464fd384a20ab2323c6090c7d191632285b90c8d3f462e085c30d193f3e2dc85bb0d193f361f988349f97183c37f4fa987623ea27e4c83910551c8e34087229f8f0ee41fc4fc586b63f0e1c982b49f8303340d04fbf84a209fa7bec6811ef93ef6241856e9f771c241e3867b0e413ee603080f49f6f3e841f74fb58f721dd641787749f6707141df82789f6303c40da4faf826206ca7d6c3031f493eae09a86cd09e13ea62be865b0e2d3e9e1738fa584a20efc1cf4fa3830215f40ca4fa19f161ee2436c0e110d93e7e0d0819d078205527cec57d0e293e6e2ef863e9f3317ac20d47bd8efe1a56413878a8d271a4c2df869481f703647c140f981f2004407d47518ea21ef27c9cf930e4d3e5e40988409f2b0a647c9c8410f3b204c3ce4f91946e0d7c5154f8f8252005a7c6c18b03693e2e417882c9f13016407a4f878f6e3e1641d87789f07060c34083dd0e4e069c3bec8430fee1df241cc83b10713e061b78f7f876e0fe27bec3d10e4e1dde1f8874f907220ec3db43f5831203441e281a087e71d3c3bb419f8312067a1bdc3f506f60fca7bdc4810925) (ReplayFast.packedGroup 6 0x47de2c7819ca3eb161c8f9c4ef0aca12528f8c55f0b491ece3d987c2a3df0b4c7be462f8ffa18b631785af0c5947b62ca81b09baf382c27f8dd69f3313ac7cc51eb80be10b28f4c05f215d21e62568878a3cf120c05351e597462e942b74fc587ca3f128f1c39306b547862af84949d233af474882111d41477e7ef91d4a3bb420c8ea51db8b96189a8ecc04f051617e40f151d78fb620128eac5cd0c51474e88b9124a39335ac2518e0886330c642764ec18d5a1aac7644d898d6619126c3cd891b0e129476051b3816a005a8d7cfcf20bd468e7e891b4a3271cc404b5183907a3e2c7d4517787ce45b62ca8f8ca2d3181c809515d8b0a06726c4c4a3094236228a5d14b1d4a083474a514b842a089c746513d8c2607f287bc32902ed43b63b58008a1cf186421850af8c1610c2200c5770801426630b90aea0db019c8e450538bf243b2827c04921cd3f0622490f69f63084c84c4f9f83123e7a41dc5f9236520be2e49182905317e48d7482780ae4572410c4452311207e02291929027012482948118d3e45da404c04922d91fde029914a8feb015c89e47ef80ae45a23f6c709209d1fae2f0906c832b06040ca41a78306069a3f4c58f1f81065e0c08196832706040c941a9830606a20d2c18303491f7e1f48fb08fbb11448d141278fee049a3dac7f70fe91d1e3da87468ebb1ed43ae47d18fde1f42325c8130c950276409809c8f5f20bc3d74745905e1d123d8c83b0f611f5e40888208f67207c3eb476190521d823b3c8270ecd1cfe413873e8c97202432545518fda15423d8c7e90aa11ebe3f58550897f1f7c25f47678fba12fa1bfc7b306fd1d7e3d8837e8e8b1ebc1bf41278ece049a04ec75f013900263a280088e7f1cfc00447478e8e0022884c7190bca44228e8c5c30cf9456e0c4915aa39f184421550d98a824362892c057224944e62239138a1571c2c85550b18baa42c20acc70902b1415e11090569f8f0f847e34133831a04ca365c70b0d95066e0c4819a833b06240ce41a38312068a32bc70d0cad1c76384871c8e371c2438d41b1831606c20dbc18b036d06be0c581ae8e431c243904f9d876a3e72807c067201d45f630a917ca087019c8214fff80d63ffa7ddc58d1f7547361c9838d06a5472e1ba83b706ed47260bb80ed03f1471e34c868ca35b039400b50e388a2438a141c5f9235a079213ec27d070a0a0a8e2c463085d470e02f8432a34700ac8d151b3842246ca8e0c05f23731844217502d8bea46b487d435988ce145c1ac478b8bee1e2c81690c69f4f0f947d35093846601748498613053e0a948dc51bf8c261ac434651bd85ea05528cfc05d046644c23cac7b50f29460e11391828f9708548cf478b8f161f2c0f28421065213e40bc51bb890612628dcc1ff236f0cec1cf47718d7e141c19b8770a36b183c37e51b3851a1a8c84251b1806a11b487950e3805641547ef91a28ff70854871477182c61bdc3fd8770a35f085403e91ada10618aa8d5c08d001a03da807c34f201d46a61a48376a34f0d2430b81faa19b163c866417b8c2a05ea8d2c2f5027d468e2e690fe8e07185c1a48702905b01ac80044e989d220b28d0c5cb0c55467e2fc830ca33b0f0c1cf4101820201da8cdc01d00f1466627f8420a32f13942a551958c32463a8c9c5f922d94646050856ea31f0194219518d8b9a17cc3518628a317043403b51898b96431a898c6172261461e7ef90c6a1671d748598628a30b42cc3ae51838d5218a28c0c7c100f1147e84b80728a37147c28d517f8c1610d421750eb80d243aa8bec0690a4610c2870c05321c145ee2c384f0a2f3182c40ec05f085d14e629c89248bf717ec32486f70b6e2072829c2ff20a5202e414880aa0a7084c198905300f91d964138764a2ef099c2e99146a2eb42041705173802a03f28b8c03101251eb62f087aca247095c15548198f2a1b5c3da88188f5b1394891476f90761eb41bf47598ede20443ac51338c1644ca8b7c4d5005604fa8b6c20f224145ae36186fca2bb13fc109860522ba45a61979124a2cf00c404751658f96209c3f2c7e50a79458e3058469085d458637b87fb0f2913de018808c89e713cc2aa84f6a293015c8a4515f8bbe1acc835515da22e10828adc58b033945663048640a2af0e4c155515583c60b8c840d0810f15454e1c282aaa2a30f7c1a8838307f1453e306823708de428a8a6c02b09aa049420581630f7e1db6413876ca29716bc186c32f03c90c161868305073d452688e911700f9451e3248660a28b0c540a9514389f21c028a0c12502c543ae305846521d544fe14280f6a27b0cdc87c9125222f445c3e8513b891a121c2b751338bc244ca28dc51b0add44e6025911ca26f1c6439a48238d5e430a3fdc7b5104516de41487fb0b6d206e413881aa26b182c23090a38bc2190a03ec603214501ee03d800100f944ce230863ea2630d240ff512f8d5e181c348512d8d5e404a895c7750ef5422612c839e8f8342243e051298c060cdc0f251278c1611942175123807e448a892c60503c9410e3069042a24711ac20d5099865e426403d51218516078a88fc28501f9447630084fd0841201e4038794a1c70cbc17f905321c5446e00585eb09c6106a88cc4e502a1445e3f78792a22b157c24951138b861a3a888c60f0e0e170c34b510f8a2a143c2b7510da0d2)) (q (ReplayFast.packedGroup 6 0x15fc2d3537383d20ab29b8c5ed0bd21c829b7c0c91fd14db641c93428fc3164c2d444db8fc2136a9b5c1f321714da633686650b894d9e1e88724875f0ebc3698714a6cb0db41fc53638b02169205bc0c3016d4d861ee9342a6bf183431f535d8d061c9a05bc0b7002d4d6e065867b266d4d662af8498a6af179c20d53558aca12623d3c7a70e494d4e0658120a6a3184c0fd534f80c60ac29a6c4c502654d2e1048ed4a69307cc9a3c0eb05554d1639585aaa6871a04393534184f24cfe2f481d6a67b0ed42be86590e2d4cee1dc931ca673130429340c7818e3f6a99bd1f109314cd60318016a667016407e531184724c42998c673265f032c13f532d877a4c7298bc3e9262d4cae1ee872526531df40d353278c2a10aa992c72f14c54c8e3438726a6431bd452e531f8296067a98ec3e107f94c6e1f082b0a6331bd439245a78b26169a98bc0ed22d9169e2a085a6a62b03b415853138c1a07ea988c0330125207630a881ca61f031c0d04f7f87be0da47bf530d807a0742985c15b0de60d52984c1e905554c1e2f181d2a60b16147f353038b0a0682980c06908594bfe02484470c0a01e483e8420a5fb176c93d52fb909e038442452f98bc64bde01981d4a5eb11a404951e988d247a2979c045020e01ca978d2790f0201ea921c129006e490a977c02d254e3f8c8834f8f80c23e3a976c11300f54bae30281e2a33b1bb437382e723394ba693d810d21154b9e3ad807aa5cb018c91851738d5a18b20bec06122e605f2971c01f021a422c96452e1821e01ea3afc5f9009212740f282e507a60a643ce875ea5bf17e42e786ad0c51483603291b889b3136490652dd9fde4b6e01092b6a45b018c91647978bf218aa149c5f920a90a461dd83f884db173c00f85f9008a1d543a9901f0d2a40fc0e1881f093a079417283ab05220a4c3b7879704d9444e2e09112a5b30bec0de52bb8bde4aea96bc21b0bb20c04039878103854abe01e92aea37b176c8de52d58b2e3e32969c5e320d54b4611881d6a59f17bc0209254a59b019c1a381fea59700f42f6831b03ad482e22f920aa593173c93d52c7a4c601ea962c07724c71d6c93152c38bee112400f92c18b9e42ca32ac65504b54afe2e785f30d46499c93d41018036011408052bd8a32117c87352bb8082106a859d0b300ed4ae6288850b0add491e92381c2a56f173420450ff8bb643fa95ac04124ad3e6601f8f98a567176493d52578462495a885c5ff22154ac613180b0a55f08ec2f192ad8622075a955c06b20494a9e17e92a6a55301a480d52a78bb2070a952c5db08114a8e2408656a5430b9c1aa529f8c160c9a818d03106cd491e923813ea53b1dac3c8529b8bc211ac32152998bfe01240848295252f01dc94ad09703c54a4e1018644a523178c321528f8c164a362328642a5171834321528980ce495a943c61903f909ce1858272a50b017404952838d5a11043145281809e1ef4890527f80b2045404f9234a4fb0454047527b804a098c0e0527980560bec0e1430d80a60c3293bc51923d549d62f681d6a4cb00b421d9265038549ce17383e506a9421e17090870c5949c61df8fbea4df032c24b526d847a00cc02e9256a4d7178c0ea526987c23e02933d01f0ffe18a2932d01f0ffe431a931c8050c5949862bf84ef24bf15742d2525d805a176c87f82fb1fc9496610e845124b109ce13981d0a4b713fc21f8420a3f3181c8fc52598bb607047f1840aa4af18342f1925583fe07f40eb8fa703a9494e2f781d6a4a30ee41fc838d04fd493e2f781d4a2cb466427f9164a49b016c046524b80660742924c05f22c5491e3b58784a48b00d42378090936f0d741ab832f136d490e2738154a4830f0491fc58f033d48f601685cf247718a491cc7ff246f3fbc20451bd805a102c0e184cf237937a62fc8de8893b17e410b81e2892f125c2ab849ca4271a5491a9125002a484a90fc02b243d48d630280570d2a44fc0f152338ce61ada8c3c5cd230e483a918c2a70c260802917c129235a42da916c2a72279477e8ef920ea4570f9c1aa522989961b2409952278ffe3fbc82d519980aa4662912c22711c518be3178d6aa4470f7c1fd47af8b3a1ebc3f94ea98d5a1a8475452218c2e07f28e4c2590b893fe67ef862c8c5f128c704862f00ba400275ec3e307f918be6b584a30c5d3a7e2e9809b004e099c0588ff9081118be70091c91d7a18ba748c4ed02a936f67e7906a8c5f47246de84350c5e119c7484dbda39210d4748805f08c6419c2988e0d1d3e36f2762c6070bba1abc3204ebd88d23822748ce911d7918be7518ec5042218ba75ecea10c5e3af290fc4d5080d48762ee8640a4370e140d052198b9618928eec5c90d4e18923e5c0530f9540b618a84ec9d5b18442194e9f809a18bc74f85cd205a0a0c75683290e0137a68ec86ad23b936f63178ea31b7a3a7a317d1d90d5a18ba6dec5f9009e173482a90e305061ff4194869523b237a48158dbc8c5f1a5431752178b02124a90ac64d2201484e1948178a4230514099520f804e416a906c5d70815482e272841aa41308dc049520787020d6a8e4d1eb239148162af85a8a407182432152018776067a8ffc3e3035d47f6886862ca3f7089c7014dd79bae38228fcc6b30c7d452e11b805d01213ace304916a9d3b0bb40994e8fa2963acc74782111d39) (ReplayFast.packedGroup 6 0x894608542d97aa2f1ca15c4a915d54fa615693e8a847006c0108ac2a59b1834966541b96e610f45bb53f5870e0e3c1fc53cba796221c44082bd113d221e15c82c7110d4f2e43f889705a6223a966c2350c81416682c80b0a593007c00d8ab4856700f4159507f809641fc89c4a8b8c0e1a32535c2310c81299e547843b1515055e9668157086a2dac0c6818f279640a49fa8a6714f6098c012821d259211043c18a8f0ec64834a048a6aa7eb116c0ab52cd82ae06340c792cd20524f2e22d844d15154b360ab8b6b031e062c22d8a67153629ec3518263043a4b2408887830f464fcc1708a6b050a048407952b7a79a4b2262ecc5d231a309a883c695103d1f1e3aa8fef256d055e5b58a770452055c9ea811328362b2c35692cd27962ad42e7801f27ea1d6c40286290be217d488387c6a83715b42ad818f031a50945b58a770226055ca16942b16c6508c356941aa85b006c114818f031617dc02592e30942128c5d88ae727ca03f41538b94a85708a430e856d0ac6156c2b491e525c64afc0248045008e31245e38af9169e48b49189429868e092aa13c56d031a156c0c79425a0521252a11c22925c64afc024804518ba2f2c9fd8afca84302ac39f541b8452098c96492e30f06011402387a305c20a14a0d93e915bd4fd603b804727e94f2e11492cd031a063c2f49029002e2b0c00c803d15564f2ca0593f5a8362aba9e5c7550eb63fbc40284d9231a475456b8ad30bea17e43268adb15721b0c82e52cd831a063c56392cd0bee012c8148ac300424fd48ea52cd956a2b1c961c04b2585471e03b804b16ed4516358860f2025441e28b8432a0ab087496447038a2e1c0a54fc413002d055e5b5818d031e055c54f8a67151640a453d821d2592407c3ff818f031a40a453d8bb7843a45ca54fca9f16e52a8e3089012953f2dac114818d031e40a454f8ab5003e45cc402875b27952a7e1148a73a5c21d6c40291728f8f08a456d8bb725c64afc024804518fe2f749fd8b0c82af2dac0ab93d48403012c210415782ae08a410087550eb63fbc402862d28424152100c1570452471c1008fef0ffe18b48c690550d3217c48099422840308a401085cd0fba102c88384cf16de4b840c48aab228a2b5a0abd1c70b9a299c543802702ae080c10e821114f629fc10087dd220e29bc9658a9e840344c455185f50a62158c2b487bf1fde41a43ff86250d462a6c30992cd14e614a48cc8433151d055e0ab85f10be617d42fc8a9b154629fc1a4913104024b94116828514d629ec08182632592421c3c387c72841055e01385cd031a062431590e30ffe29bc7f7901f0816441c97e84cf153e29ec18a803d02ad471e2e6818d0312089c8e3862b21c61ffc4028fef203e1d6ca138a6714de009c97e840b220e29ec2678a9f007a0c6c0ab51c7844e17c42f994290eaa1ffca12862d0c9a471aa14c227031a063c7f7901f0fba508431688050eb6509c5338a6f25fa29ec01e8016a84f008497093caa84b2a6ca11d2e115a550862f985f10b9a1a64a109013153550860108408a83f193482e541d84162e62816c18d0312156c2b48151205a053aa0dc18d031614640ba54198bea18aaa0bc1cd04f150560259413843e01e2a08c5dd0d5e18fa4d7c2fb066226ba945c5e108d64a2aa07c69b0c4d50363c08072a817011c03954098136040c0585407886a18b2a02c04b031e062c07e82a71572083c30293e4a167012c35485c9045211242fb90b2a8071aa45bf5401886a116c9068c42a7ff110c22c8c3ea7fb10243e08076a7f7063c0c582a701f94f463b080b0901f4f4440753f9a03e1e829fbc34702e54fd68c28076a283011c8a053f3851e040c17053f18c1a07f29f7c28d0bfe0124170908103c54fb69f6828f05162f529f6c56d0ac6156c2b48aeb27d70a3481053e9831e062c07e53e7831a063c00b53e5831e062c07e8fdd050a03fc94b53e3a12e01da9f0c3a727bf0f3c1f753dda7b211bc9edd3db040a086c53f53db972a083c53d53d9a7b208741088b94a7b32eac1028bcea7af16c431353d58ada156c24c53d388c6118412253d18f8e10229e7c21d24ce40fa9e6d01f0ffe189a9e5c18f031601ec97980ff01ea2aa23f6c58907861fb29e4c61900d64b3a9e3c31303a54f16331866b0b894f0e0f6861aa7831c34329856ea77f162c052809f0ade0e240d053bd9fb600dc7ca53bb882611f29dcc16702da005a159c31b05654ede12b82b0a76b1b6c37085c4a75b093c06d93aca7670f9c2cb816f03654ec62e085b90dd94ebe23e84750fc7182c219474d8e9a1f8a9d6c2bb27570f6c3438f92a7530f9c0b581aea74f1acc15653a58aee4e649d1cfeb0b394e862f58f9908364e7e06681a2a73b15942af8528a737069c3bcc7790b394e661d880ad032d4e5e21b844f19f14e560f482aea7270f2438e41a987ba06a27cac5911f294d1e1c2838103d64d1a9c8cccb1d92085c74b42b38bda0762157c2b3071a0aba9c7c1e906ad4e360f4938ba39a0ab29c4c5e303b14e1e0648fda9f2b0f240cf419d81920672394c6871f2a1ca29c2c4c902654e0e1de872f07f94dde1ee86f526ed4e0603181f89063093c070829889b7136c418537f87ba1c9a9bec5e903a94dee1a3806720194de61db931ca6ef058439481a98efa06a27cbc0d51f2d4dd62f481d28b4f))) (q (q (ReplayFast.packedGroup 6 0x46345e1415d82ae01ac0328069008650f43478b0702ba116c580415d9776116c5678b55179e4f5400d809b02ba1d4ca054b0780ca01a4035804317762c1c5678b5516022f3c9ea9472960f2eec035806517fa2fe45758b071552006c28f4bf997f212943a9910717a92ff65c1864d0bd218442e2806500d201ac0218bbb0d5a2ff45758adf155217e400d80770ea61d6c34a880521f618a45868b0b8b961b0c5854bfd80d62eec5fc87530d2a47645b34bf982022ac2347c38f02ae01941cc806b055601a45dd8b83177a2bbc5f98abd168e17e400d845b253204045fc87550ea61d6c32686111fde1a54402920f21f62f9c600910117fa172c31486990d1d509e5dd8c11823651125ddcb8304062eec6089447284e2d8c0ab806b28b7080c5dd8c11284e2d8c0ab944700c6516c1148b010946310aa2dcbbb1822511c101942716c6055c031945397d6128c5775427a84e2fcc1118b98a84f08a410d8baa98232d6c53b4c05980a08ac1148be2980b30445f94bbb980a2d6c1018bbb16c629dc0ab806700d20184762945b284e12a45f5820f178d509e577820f15d530161018bbb16c6055c5ad8399071e062c602860b0c1a181c03682ad28a550962d28732980b2eec1018b6302ae002c93585dd0ce619025b1c03916c52eee5ad820327b618345dd934f154d2eee5ad93db040630143068bbb269f1774a124c058c1a1774101821b284a3012898c399071e469c9a79130a7b74f6c5de8b9904122a0a53dd42714f62a52a24c0370231509ea138bcf04122eaaa13c21704462e5253dca7f041629ea5b1c5e904ee07525add44916ce01745ad8b6b284e2d8aa24cb5b16de08345b553dd9fba2f2e08a815696b7080c5e593d900b2017402f805b16862d1c56f8b4f04222d5476284a916b54f660ab802f27cd2f2e5e5902d801600bc0ab4bcba892056c1018387071e0e549ee93e700b2017402f93d90bba51d45e58471240619141ad86b507fa0dda5e5c15b0ac615a4293902d1796081431754759d8a513602f8059283950b633980d2a7bb512456185e702b6080c2b1856900b2017402f93dd27b23b14901852f0c5e5074102942ca83b513457753d9a7b250729eec46f27ba50765f9941d1779512610185e903aa09dc0ab805d28ea51dca2454798c1e1a42a3bc46f0ce61912a3ac27720c92f2e2b4855b09de158c0ad852717962f1c5e18b1b09fe13544915237a46e1d52923c5d90602491aa39c01b0202026c0ae8752a51f08ec9475471841e0a2c19792f3212e077aa37c7bd038151b60c6818f00d6005aa35c46123f1422e84581c0a8d315b40c4855b031e034c01d8492a8cf082403b415d8eca1a540ef80e302ba1cfa960c20908b617e4960540188865002a32c00b01f9518e3d98408a8c3172410b8628a8bf018c07e545d8afa0ed438b545b97f2083c5ea5459a066515e7c383eea8ab062ca29c12101f151464d280e112d5513e810944d894a512e2518c48a50f01ac94350218ada158c2ad85692042128457c544996d62dfc1088b66a23306340c49118a88f511c5de8229179d511e107821717e55116a1e887ca56f17e495b53f9a0aa4fe417054418516264a8bac28d22ea442a876d0ed027d3f7e7ef91a0904f111c413543f89fe4bfaa1ec15716d62ac4081810d15c6016453b543b805a176ca1d92fc98af50f462b843b08a230faa1ecc23185611146134c57988610e462b543b9fc61022933d0550b9e499aa1ac441089a308aa13c03327cd509635a864096c72d8c10c8b6ea80b118c90653e98ada158c2ad8569158e098c8f253d596020a2c5e7512f8c9a44ba918c4a315cd447e2518af482af055c2b6855b092a2b0e0c6818f006a005a54fc399071e4fa254dd12d15a51e96303912c82af1e94a1a8a8f02ae27c62508a9a82af2dac9ea8157286a50ec2ee943e9287177454f47a5a7aa2dac0ab9435287617742b6818d0ac6156c2b4818f0226250c21a8443089e2b1c611902923ca086c13187a513e2312454fc6af20bd27c60c7818b0d4a4fcc170911f15f11e9600d87a10f4a1d84039c75b0162000c039494396d6044c9ea8157286a50ec2ee8943158e27c4101820f1572510c35784a115a527c65b5818d031e27c455a90292846128456984a3280a2aa24f8c04b27aa177400f80770eaa3fbc9528ac309422b4c357943c928715b42ad8495284a2daca13821b070e0e640dc8279153e06340c78017070e0e640dc827916d6086c00d8113286a062401f84130832220c4a189f1023648c4595813d00f61e040de52318436006c0c7818b0096128497480770b5e1d5480f81bd01fa4f9409e8b1b166a07a49184a9f831a063c4cb8a9f20c9509e5b58157286a50ec9ea856d0ac6156c2b4942723ca17742509440a8871834320542596d6098c9ea8157286a50ec2ee94250942509ca20cbb1287f1abc832943d8c0e06340c78017082618faa12c2630ada06342ad818f284a2e8aa1dc56d031a156c0c78acf2876098ca1e543b959e2a5462181130ada06342ad818f287650f6a128baaa877012c221801b031e062c10d84a100ee4ba463487550b5e1d84a048b0127ca03f41538bcea86b055ca1a8b7ea87308d4762543788b2113c61354358ada156c81284948a3f012428f910aa867113c61854318d5e44caa17c18d031200f4188814e9823) (ReplayFast.packedGroup 6 0x1d4c34a910b289509b600581570076506a0bfc00b02ae038c0bf91270092182c01c8037007600640058b830bba2eeca1b826d0d1e2c5c089876580ee1d547f792a48d1f00eca1b804900322eec8cd87550ea63fbc34a910b081200e45dd8b830b5e176c0f18bb105c70a14411426da86e01245dd8b83164e2e84089919b0a3e4b5c3a98c31186a1a5432685c50d8630e4301880927ca2bd20bfc11301c6002c0ab803902fe2d9c136803b00322eec171868f0eca01ec3aa8fef203e207c60390ff1739207e0058157007600dc01c85690ab613bc00c881f243e2e8240fcbbb17061d2496c92a704ba30d461e87dd8d6a44223b2cc27174e30343afc5db25e11d262ed92788e07214409e88468d1f15a40058b830ac608d48219439226214a480042e38016055c01b8b1284db002c893417f801645fc071c0e308b62dfa0aec039002d038e0718b7e8203041c03b40e38202038c5dd896302ba002c01d8037007205fc1368b6b0d5a1a3c9fd875f0b9a07c48c691d517622cd42fa92f118fe305c1a48825050a1c0c3e187c90f461d2417181c307d64072381d18d09b21f7463d870318b91d7e0c58ba1164e173c61885f30c521ffc402901f0eb6415ca058c0727ee2d2a347c6ad001600ec1368039006e2eec5c1875f17422c9c57a85cf008a01dc3aa875b203e20140e18629060217d42f98c3518721a3c618475f8d5a002c1368bbb20b6062c3e48fef0eba1ffc03b91d5008a011c2fa8adf161a0d3c0b9468f8c9a1b0c2f2905c84db062c07f81130212429c577417f82ba002c0bf80ff02260424805417f977601ec071815d007200dc01d8963020202a45dd875b100a1d94136804902fd09b63ad88050eaa3fbc5dd8b83177a2f0c3478b1b0d5a193430884d923aa2f642fa85e517ba1b0c2e2417f8b9e2eec3aa901f038640fc1d5875b100a1d4c34a817f25be4b0424e86a1049e09b43af476597422e645ca85cd0d5a17e4314415d92c604040718bbb170606340c7946d091e1d9455780770eaa1d4c7f7869510c6416c5e1881f002e01940ae4aaf831a063c02180168ecb2e0c0c4818f01fe044c06987651fc6218a4b1c10101c601bc5c180190042007c00e946d091e2e8459385e916c609dc0ec8311049104060718b830202258c554c021091e2dca4b1cbbb0226258c3aa91c692c73fbc4b1905b16e5258e2478b828eaf1d5403c410197762e0c5f5804b0eae040403b87551fde218e247905b17cd1d965dd8b8304ba09dc81f8b988eaf2e0c08080ff17762e0c0c4818f0eae034c247825d04ee2f9c82d8b990f921d2481f475780762f9c2fb8bbb244e12dc8ea474180163f7239fc5cd247107c6973880482bb123c57a41018042123c5f340e381c604040ab8399071e018c15681f0820304045c1864d02ae038c030806302ba2eeca00873f0e82310c5e78b550fea51e4638474182ba038ca00815700c2010c005943d17761d043c9875b0fa201dca11801b003a2b1c5578aab223217dc8cc8aca8e832eec0ae80e30202500439f8b830c9a055c030806328f21d045e38b4f21f631423a0c15701c601840318043287a2eec3a08765003601dc3a990690d5a2d1c87c8c008e7f055c030806300860a14075875718862f1c39f849c8eaf055c021943d0eae2b3c5e7801b0c0a4a5a3abc157008650f403781890e7e12745de8ab916864b8c356801b172a21ec431807704921d4c3ab942f0f462c6c170812528411cfe0ab8043287a1e4c3ad807700362ac2080c15701c60184031815d008650f45dd869912c62aa4080873f050a110c5dd943d02ae010c0ae80e300c6018434c8101156a2b3c55c87410bee1274361869515ae1ff42e58628956b055c021943d1776006c03b87530d2a055c071806300862dfc24e8b6695534f145c149638d322eec307876518862b1c5e38b4f18a2006c22d93e321f51d965dd874100361d942218bcf16aa1fd4638476588924b123a0cacf155e2ae456d84490fe91cfe07181f180de5152080cc43158e006c22d92c481c705745dd80e318862be4563845b02021d6c4028beb177645ca071c0e302ba055c021943d1776057c22481f10e7e006c03b87530eb641a440284a32042010c0338adf21f22c3457785f7170617a45dd864d20ba2c2c94141f183e2006c39fc4a3155107c6037815700da17dc2248043287a2eec0c580770ea61a54834842109f2128c57590f7224907ae302880882bf128c58040e382ba055c021943d17760e641c7818b21364b245fe80770eaa1d4c80f906915a607c414282ab00ce07ac0718bf317562b3c5808b5525d2098c04d87410b5e258c0af842081c750f40ab804317764b2403b87530eca41a42fb8421157a2b9c55a8b3f0136038c0af873e957b50f40ab8043177601dc3a990690bee10843b28755160e2bbc55e8b4701361d040af80e2960f2eec35692c295a7310c5f593e9207e2e8a0f8c15717f201bc12281f1287a010c5dd815d17fa30446158b072586507497186a315a530ae5dd8b830c9a1a4434c92c3246130460ab806f048a07c4033943d00862eec9648b8302ba2ff403b875320d21d5480f8bf317562b3c5808b5525fa4ba425490f9185617646348c71242a31b25fec44308b6310a5fcc06f284d2c1e57384a9176105760ab806f177601ac032815d048a3042347cbcf17aa)) (q (ReplayFast.packedGroup 6 0x2725e3c3d726312b6e1da8ada978700b49524bbd80ae4baa5d8c5ed278d0ebe2bc83ae89b300ac26c4bab80b642da5d3c3c5261d2e862c5931e973300fc9054b958bc64b42139c03904e52e1603492bc96e708448ec4b5580aa43e25a7c3e322d91fa60c487e88fbf062c3ef4ab98bd22ae25a5c041249d2d1e2c89392968708f497c4b3f80d6439a59ac04121892c9e0cf81a1013e402258bc3dd0e492c4e0f490b8961b16042d14b0b8b1e4e82583cf85107206941998724960301641574afd8b8a1c2c1758fa4959b15dc2ce4acb959a2b2c2b74af98136008c8764af58e5a3fda577c59515d71cc42d44ae78b3a41143924ae387ca4c2256fc2ad0562027c99a4adb8afa065a56bc38d07022b4e339827e959f13f46b34ac78b1e068255ec67b02b12ae601c827703b12ad6242848b0add2ac601085cd1f812abe30c84330b2e2aae85d81b2893b012424e4aa98bd209d40ea4a9f9fde407c8de4a9b88de45e24f8c02d0bb6102a4b1c05b2055250e8cc91170619237e46f89430452085c6c549439b32083c6c748df992a325c1088c9c912732541028c9290c736146c58209192d20960c6818f02b9208e28b87009013112422a8c228ecb0c040e14283865e0a0a0afc06101f9038e0718a770eca057c3eec0591795057e0af93d900be1f7461f84a315f91f763ee93d900be10d45c1843f08ae2be46218943094a31223eec765205a2eec0c6818f002e020403f88de8ecb40b49f38765086a40b40af8bbb1706158c2b4805f0106016402d8527109650f4554848f0fba18ba3b2c15f0ac615a43b28157287a017c02d8527101220945f98beb168e2fbc41184ff114520960af876502ae50f41c7805d07320164155884f1012017c9ea88571047110422b8c3e90131d940ab805f0ac615a40af805b0a4e0e3c02e839900b20aaca1e8bbb1706250ca2693ed101208f4438480982ae017c02c838f00ba0e64155943d27da218c4488893083e4fa23b2d02d02be2e0c2b185691552123c3b293e700be017402c805b0a4e18bc3ee8c570c0e208a3eec18f0312034c12e8bbb0d1e2a6a3b2d02d0eca023a347c5db0d1d1d968168b83031e062406986690eca017c02e80590fba208a0bfc5db005a27c20afc82502be017c9ec415f81c629dc0af8b7709464f74571415fa05a05fc0af8bbb17060e641c3838f072a062c02e80590556202454f8bc715f2476414586ad02161e3c4b187a3286a0b842f390fd20e2123c12e93e909ca07540ec823906412a7e02c8ae31776057c0bf8809071e01741cc80590556062c220810b12c7514403f886d90da2242404c05928a505fe0bf8b7e82bf05fc0c6818f12c62094236902d1012310c00b805902bd202654f880915552aa60c4818f15512aae5c18189031e4194554c27701a52a7e832843517762e0c1cc81890ac60e3c2b4818f1012034c12e866927ce017402c805b10460aaca3c852f0c5e173c3478a9ba23e308a347c02d0d1d27c626c83011fc9258e0718a7712c62eec0ab8081010651124b1cb83005e1d94404c08127cd05fe071817f08e229da0bfcb830bba05fc9af817f1706177482f880890c750f41cc838710fe21c411e8278901320240bf8825104601fc322482387320e3c1568822904b038c53b481f805a176c0e0480981c6055c9f3802f13e22a3a3b2c189031e50b20bfcb830d6a2e42071cb83073206341c7818f00de038c0bf87651012207c30688252836123c00b80630562046c4114825886a504240fcb8301c61d9421a89430eca20249ff8b830eca202440f8399071e0ab45b580e300de2eeca0d848f0f5a055ca1e80431046046c03088630f261d6c412801b003a2aaa431d10b08862f1a412c44328162d3a411c18b01f2513a40fc443189120265b5817f01c62e0c1cc838f28da20240ab80650556208c9f6838f07320aac037811b287a2262404c17f031a063c4048065002d20265c1817f28da038c1cc838f0556208c3b28b83091e50cc22784a515e91d963b2880916ed1f761cc838f20c11d960bf818f031a005c40f80e31706123c0bf946d16d62eec1cc838f008601a403281130556208c9f6876516c609dc11d8863004201dc3aa87531fde1a542038409104a133c2d787dd03c62f82431cb4b178630c460385ff1f61209601084090b5e175c0f18bd89047182c4114765822620945d8876518612096412910b0f261d6c03b84a500422bd2412cb9517861d9600f8764903f41940ab943d16d605fc5c180e300de0e641c78825103e51b403282ab02362244a1893ec903f055c021943d10122dac0718bbb17062b1c4a1801b00ee1d4c34a881e904b41940ab8043287a20245b580e317762e0c2308ac7003601dc3a986950f4a207e0218c4922162f1c031944e9013038c5dd8b830096202400d801d103e50f4a118aab0f5a2b2c03d875320d2447456d860909422a6a40fcb831552202640f841d16d605fc5dd8809289e06340c793349013012c1cc838f03160ab441280f901fe01dc3a986951011209620e944e903f038c3d28b8290132e148858b668d1f10247f181c082ff05fc5b5426d8e9243d43c3417f82fe09b45bb84a1170909b6071826d0c1a44b45c1426d84da05fc5c180e30f4a002c5e38bd5153e50aa136c17f1706038c5dd826d0f4a076c00c800b153e4084024810700ee) (q (ReplayFast.packedGroup 6 0x177c32085c10dd152cea2a8565209552c63ba8f8b1f460bfc7ce54af875a15ec09e8194a95b0f2c1f74f9787ba3e5aa55c5b90dd152a61eb9342a94f1dd40ca52538082494aa52c5df0dd10fee1f083faa947003c009808ca94309fc13d949f807249d2a4ed41d0e75526e01c80370639296e1e18158947f28fc37a8a5aa933042465654978c9a184c3465495a14e019402c8476a927002c0a85491a09a509aa47c69d1df509060188240a91b0ac41568063214d522e1ee81a4a9130f0c37185890e41521e1ee81a6a90b0fa41fe548187d2520224dc5870936159427a5483806a125aa40d39f01e2016c0d7547fa84e00cc18e547d886a2f0aa3dc5c10c8151e61db90a0a8ef108c23d51e784ae02f48f354758bc6177c191547389463c3aa38c2ad055e095c7c4546b8cfe035415754618a861304a2ac40f2009514e2f2867ca5134a243935329a6fe0f749945427863a509c0ea54518bd219f2a27c1ed055d42263869088a89b0a7485c544b8982150c2c3840f09d951162df867c87ab20e41ea867f26fd0f561ea81831f0a20e40d3833501aa1dbc12682b0a87b05ac0b28016a87350e403382aa866b0f5c58b8335034940863859020a8730ac415594378c2607fa813c587204d50d665b8cab041632a2a19c00d01194fee9fd8b468cab028c32a5431a6ba00bc00880d2a3bf163c1e091dea85f130424784f4a85b13242b7542b874a0fc2876cc6d078206242c787e917ce43b4628526587ba3e1441c9264a84f0c742f6832098e30b9c6385423a18a0e7aa10c03102a150762c6866f0e41506e1e883f0a82b01640464fa19f420fc214cc3db0d060a62a08c3e31f19502e2c38492a803165c0b781b6a7ff185437f43f387e6210a3a1c74300f13b561108ed4992f325c6ca821f1b094c3e9878caf1c32085c72053fb862a3e529a5cfb507dd3a362c88f95062a1c82660ccc11d4a4d2c6754cc19982085c1118e8ca7ef18c435b53ed80b20174155430987260c2413d53e98e120efc6f4827b0ab60c4c39053e599ea3b741048eaea78f0efc18193c6998333041058cd2a4f31bcc0ad9278a7c71cb40ac53dd876a3e8a935c3dd24d64dfa602cd25043a3342543cc05152a2a0c1138a86a6db0f5c9b652df87ba4b7a9eccce319ea084469253d585ce0d42984c0a926114f1e138839ea77f081465453a1836601847c6539f811a4d74018819aa727385c6b782951c694d7e1468e82a6bb00bc046535ba6b22a241138a96a6b32a145f2822b17e94cd631985c4a5934b24671531f8c121bfa0b0c3dd178e05849355319a632087c1098e00a63332ac1038ca8a61f4c3c10a8213196d4c3e710822b19554c2e183839ea35701648d5530987e62b6a97ec05b02f14b7e12882ab1fa6035433f92df034d4be60fa82aca443017491052f185620aac30992eb80ba07fa974c70b0b894b8e0188322a5bf1df49bf52d989ae1c5296bc17324994b461f48fa4989319b46244d678b16359a964ccd1041634920b6c16d03614b0e1d48714a5831c145c952bf8de62c5a95ec4350c494a9639d8e48a533183c3834281877e0a0418e41c5838a09f294bc67304f905663378158a513325442252839fda14aa93ccb1724d71df40d25265962e4c2c0d2525b8eea0b4492cc7b907e120de1e888369f2f4dfc7cb81a6a49f19cc13d52399f9a2b6a918c55326b148ae33f86b6906f20ac41b8b07960e3252913c0590121487e068819aa42b03e46b7520b831a0ba47d251d98afa0ed48ec8194a24303c489051df828e4e7a8eccfcd1f39471e7c6809f2015470e1aa806703f946f60a08147002d466e7da83f09f83161c7e05187881e125a8bfcf87034d44c69dc81b2a25b120c805512788223f72890c0ef002d447e0d9883f02f1446617586caa20f00f40ea50ff85d2005a87cc587081e31a427650f7a1ee1dca580c05d160143de7c281a6a1eb2d8c1924ba18b1e0f045d087e9033e1f7c5f390ed8282005a873cfdd001600d4219847aa19b0ab482882b0a18b1204241825aa177156c2b69469093135ae6b68d6b041635e284dc03b08f941fe01c926aa0cb00e48604c7b879e31ea82fc06508f1414603181fea08b414469b81051add40b60878d36a0430bac1cf40d781ae069a6f4c3bf1bd140760e7827ca01706cc7c6900180c203da7fbc01502f13f7623e91c308e507e602e81f89f5b09441df80e31f5a09e27e0c40f09253ec60e6827c9d3f2e447d34de984f6363e181839e9acf052c0d147bb858a1eea593c58b164d327612a92a2992b1d441f74c93879e069a63fc3c501a209fa63dc0d9034d31c61f3839e98db0f045d04c698aca124a140c3930501317636785b698af0b9c9154c518782067a624c3bf039e094413d4c438d121a2c2e24c3f80524b5a4a1c6051285147e107851e98730124a384c358bf25182618c189277d30ae2239414984f111c83f4c23843a4b8a60bc58326b530460169258981b176c9324c078882461a600c5f725052ff6118928897f311348ef4bf3889a37a25f7c0491f612f9e00690cc97c30f6c9ae4aaf80d62aba3b2c5cb283117662ec876497bb1784a354887858a221a5ecc01d2815299e0818e9e901320245334293842a0a4a5eac02925b12f3e10e92be80ab015492d4bcb84464b0a0c3c025254906160279120824f0614093409d830e) (ReplayFast.packedGroup 6 0x15641cb85ef08c61b1c2e28c7306a6184419882ad18d60a3450451d58d5a4752ad0c5f70bf22f22acfc62d0d321a4aacecb6916da2dcc5724aff979a2fc45b98afeab3717342e58c36a8c7174ca3184baaadf0ef4ab755998422015c842559784860252acac2650381013e0278211051642126a4c2651a91564e02e8033045e0242555c347155556462e6843b218d563e3058642a10b17e48424e01a86a088c10b8e00a89300c4a24558d8ce61ae2ac5c7751f161ed4ac0c4011f3954162ca83e30365527e132821b2a091fde189949e8f57016c8b847a98d4a45d21b3c32f06ce1ea43d586950fed1eae3d587a9102a1a54ac045b38b661b5a840c057051a442c84082deab13032424b558789021262ac2c3290d2a4492ac1c059011d462e00d820f2315519e00f9466a13f012410780769023181484f480f804e203c40855818dae16cc186557f850a2ef2abece051c320824657557b8aca155c27655798aba168aabbc225043e3a9aabac58709d9524e0099492aae7032c13e557187c644c2ab7c72f0e3955b62bb8864a7c70ef49f1556b8c1610aa951c66725451b7e33a86df0e41136e1d786d309b555a61d68194aacf018c9f84c2b803e30aa5f9c21117e52f9e0c48be6a6470f6c99145d980521762966c5df2599537e17894dea9b70e640718659070e09fa3c5c0570f15484e0309212936f056c4db522f80c248ba3b8c0570ee1105620a9211002d281e1eb8a06a6970e9c9a54ea3831a536a749ce931d45411e823859caacb14642184d059a0a113468b556387661c52ab0c3b1032d557e1c08354a6974d2c0cb554b8bc2552aaa3c4e5281510c60348430aa63004400580d2a93318642e241a78ee63e1408581a6a01f403c2924c91a93254c40898c909937042c0898c9a9ddb3d1468295471a2d33667768d1704223362aaec5650aae13c2aadc3c30e4155660249052aaaf044c53b55558b221c829adccc11b1e2fd45428217177d4d669ad9358a19b0e4c17390cca84f003c1748145284d359e1e08d66aaa7116c5e75211898a4842aa8ccad1c62085c70b50ab85d642aa638c18b18e1553e3389488a6b74d6c1128229182555368de819eaa9700ec20d55498dfe14ba7a2cf451e9610f47aa55478876343a7a2c44908aa3d12a0dc3a92835551695d8496aa87056c29555418e7e4752a9fc619278954f62ef85e3063d3bb610782291dd954ee2f0841a9d1b0f0c7464a4786de1cda3d3c6f5148d0ce63d38338aa730e9c1d28944924f249c299892a86130efc184551b87864ed4390502d866226ea769d51b20593a8e7518ed3041233a2749ce9319b208146634e938436083c7495537818a005a908c2e9242154d62f492f6aa6705dc099553182165262855c6dd215554be0a6808c81e7003400580f292b315d42bb857312b154b67178e1f1cce35dc5f98e4caa57022c08f55299cce17dc72d552787160e04192498b80620c924c4c98b131225c24a3c3a7074a0ea44a34d3387020c72642cd33020a0424642552580be00cc0484d339a66043c6485499a93235ba3bcc7790349548e1e7917e9b1f0c2c6c7552180a60a0aa8fc5eb0dcd547649485331249546e08881131909545e1c983850649543e29181b2a05b40b4656496580c2018c9ea488192ca2202a86c3c103123e8687f839e932b017c08f497d851e0a2c711488192fa2204a8b899492fb27744d182cd111d2596a87950c90d717042dc86e690d30ea47d092c290cf219c4be82c505ae2592433c86910d60afc433497d92fa0b044b4551981922b1a6a7cd4f04d23a8a4c4c3631311545e15b82bb10e9545616582b911b1544e4948537123d544616282d711b15436a86887f059621c2a87c2d1058a0b5c4c94ff780223fdaa86c2b9057e21ba440c2c1056e220214bc2b7049e0a5aa85cb4b26ea434424b55099f921c5a7f1c2e507551d267f18748aa0f17b4374426d804209b2a82c0790f020702179c36d06de0bcaa81c06102e954062f481d8a9ff2cd40ec85e9092550ce02c943301e953f6006800b01e953eea5192fca9f300cc04651318b2e44c290fc3c5243d4c3610b8edc81af0f6c06b4f9787ca3e5a24dd30d093553de0dd8e02a9eb0a5476e54f387521c5a896c4c70add1b1e30a86c68e8b157c89643ab849e0eac3a254f18ce631fa93ccf95277a055275ec3c91d792c4e1f281e907ba2c4c93c8352a9df0eec75e54ed878e0e7a376c5eb0dd94cd631c9334a9d7005400980f6a9d30f1c33d94a11f75539e0f483e525bd53960f494e387ca3f4a944c3d12511537e26586ca9a7334e40888e289aa3537c67a810f1aa15386a588726a9bf04440898c8e9efb0b747be54dd9c7236040838cbea9b71c2c178839ea9b31ccc99d536587be4d9255ec3c71579535e3ba94aea9ab52bc7e683aea9630ed441e8845192b52c464a41c7838e033c13e4fa38d0e1a0450e42f990561dcc1d68fa305f23e72a69c3b907f953462238605209d4a961b992a4a99f0f849b254cd8d861bfaa65c60b0b8950061f3940095eb0f8c57a54c983d23f12a62d4c515c5531e06c9486a98b0e4c58954b1876a52c232ac2a10ca9530e1b68096a4cb17a493254c183e60aaaa5fc2ed073d52f61288fbf297709eca5cc039296f178c0eb52658066075a895cadb2256521a7cbcf85107249941c98f96a96b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f454b85e30da22a04542839b07220e5c304860706a62a94156888d153920a6386870b2995204e00d801d15591f5ead585ef0e1a15ac1ce85610ab21b1c30887d719021a6c73e47d7ab56184420186a118ee2f5c2e48049105210d422e92bb0fae285c2718b37102631f240cc819181256ac4038c130c660c346104a0b8036043c03b481980fa092403e8a891032302c21e8bc107360e442f18be50da218cc31a8607055a3064146881d8d02285240cc70d0e16201c60985e32995201e03e861d04911fee27186e68faf31046148c5f0c2256aa3e5c5c9281d1dc61cd8391055a2fb45e4888d18951bde2f186d18e1a4ba2186c38907221c241fc873483971c2c98f407d840608bc11c807d086a072c403830d103a1b441cb839106a215842b385270e011b4621a83590da24aec87e84e50882302c5e486f716a11b461cb839106a21b4421d8b4d178a30241978be9178a0e6c38583911f960ab4ad28c328da356841cb839106a2302c5f68bc916a230943e585cd0d2a1ff4368862689cf139c37346d18e161a8c7e58c4a861b201c0e5807d086a08e4117820314160c3429185610ace14bc95d90fd099e13943688c1f17be2d8459d87fb19051b461c48397064256841c883510da22f045a48c0b164a307409287708da356843688b4517922c745ed83330a0e0bfc51246d186621b445af8b1116a2172c17f86bf10324492368c7cb0f221f5c36885070def313c3fd8b2c8da30cc438490e1147a289437b86d116710c362b085670a5e0e5c1c88351061a31046058bc916a2314c19785011475282e403807d086a15842b38a0b0a5247aa5a9c45716f9282e40381cb00fa08e411782031415285e2f78b9894172db45b88b8f167a2da422686ad0bea1f2c5ba869521fa1ff48ed8b8890371ff434a959c900f01f421a881b100e282628c9300900f01f421a881b22fa016c0e58239045e080c5048a0b0d32285c5e685f92372201a50bc45116e9282e21a8a1708a246e45054a17872e0e441a98435179a2fc46078c630662290435191c118bd282e1cd8391055a0e5c1a98c3b178a30245f48c3306621a8c1468a0a900f2f345f88c0f18c6317c6148331051a173440381e094130e5c1c8822f047201f421a881b22fa0d4c1cd95ab0c220ab45048bcd17e2303c631888d18bd282603e84570395223619895a4903701f414981ca8a4711042268c24861b11145be429388822de20efc2e10f3e1e8c34a8801177a189c2e58bda839708f45c0407d847208bc11e820307220e5c14986950396304c5e88bf503be2d5c03e8c45061a0d642338c7306a6569cab2407d839608f410182930d2a08bc5e88bf520d2015c5de91251022442c142832900fa13e48888c6a861b08f4117823903962fd4ad1820305261a546098bd103be2d5c386839b0ad60e742b083910ab228241568c6b0bfe0a340f0830d06621b1c639430d98d630b462c8bf50ab2159c2f485ed18ce31bc27684d30d3e1adc50b41df8e1a014c186832f221617c40ef95a918d5072e14990690d2a08e411782030e1a0e441cb8b6d22e61ffc7f781cb06a222342fc8b731036148c38585610ace2d245708b5300b23a445b08b5916a2149c02b87072216183c5ae4b598e1a15ac1ce85610ab2185436395ab0bd217b45a68b590ba22d7a748cb530ac2159c3798331229214a40f08b51051a3ab45ae481b96e617e440d8b4915c23a445b08331224a07845a8828d08ce48345ae4e9186b22d4402b8bbd1022442c14284f922222d7240dc5f90e1a148e029830d21f6078c8858c19183e0a14ad641cb840608bc5b691730ffe3fbc29185f10bf2072cad0452384060a4c5b686950e16206c44681e5065201f474886150a461c1a748d06904061a5488581e50652078c14287010e1a13e42108ff480fb08e45b8820305261a5403e8b8e911b08bc5b441cb872e0e441178239111a0d4c019870d0e1615642b395ab0b8a2f142f681cb17b6136458e896302521464748488d8e1a15ac1ce85610ab218541ac86c72b562f342f485ed178a2f4c2e88bda9037206c801888c9feb56b4625488d845e223240dc22f103622365bc805716d1206e1178239103622345b44a09872208e47fa823d0e1a1c2c1c485610ab2184434685c50bd21af41fc87058b4a1c12446cb7106622e3a40dc397072208bc11c835305262db434a870d0736206c155888d14122dcc1469101161128263868aed051e44045eb488d840607845048aed0116042c446481b845e080c1498695103607845b4481b845e2db4386828510362f7c1468c812203184434b481b845e2da4117823905262db41468285072e0e441a9805b10364404045870d0e1603dc7fb84f908461bdc2e286970d7e17b463e5101845e08e41cb839106a628da7fac46724ed0a4e11c822f047a080c38487bf0ffa56c45fa8bbf17ca17e48d08bff0bda56d4601829317e243f45f48ff50b9a133c20584e700562c82149c5f923422ffc386829317d218b4880860f2b6f1a845fd55b58bf246845ff862d0c5617345f495ab21fa2fc48a495b38d422fb43088bfaab6308f410187fd22e62e02ad7c5b90df956b63078696ab571c3438585ef0b8917462e884d3080956a61428696ab4f2f44198839b072218441568c6b2b4b0a3447f55a397a2304c386839b0ad61c2c1ce85610722) (ReplayFast.packedGroup 6 0xc3430f8c62900f2d14ad58c6f0c26229423586590be201f45a585230ad615841c885590d321a2c24c80cb238e03e440385c9103630d43148229177d40ae1cd838904fd31be5a288a508be11ac32c807d16960e6c1c4827f0d6e31bc08986ab1fea08a47ef4ff580fa2d145a5887b819621ea7efcc45094231aa637cb45114a117c7c848a580de19645a295ab00fa494c2f78b4b0a460e6c2b5839d07120e442ac839725761264aa384e301960c84637869b0c422ca430886b70d4e22949ad89c498df31bc63e4f9197da3a462508bfa914b044c35588a498fb2e1c2508b7898df2d1495d856b0cb2551cad585230c0e184c631cb8116d22c545b685c9003a2c4610b85f902261ab45884c5d851a308261dd01117a530de5f88227181d25fe2e88fef0ffe4772448c2170092421215ac0330cfe148c03e839b0ac20e44ac9922701222f2457d82b500b60a5444881b701b225fa24ec28d093930b6142828d250e2a02612c67f0d0e404415689a49843083c0868049252a427a60ec70d1515304e386839b07221a34349861305552fa6309869697bf2c0c578821115d92f161a3906c96c32d844eb4b89938e151c4ea4b618c6217125aec02708112d662508c76969b2d345e08227177d2d3610a821117c92b4e27e8bde95271c24399461f807a4ab2291ca930a46187c21a807d07360e242b08391169a2d2cad5860d0c0e19145699331055a471c07c8b790886128c5364b4d8a46187c5bc8a7994f210f45ba4b4580fa15ac2ac849516c6124a569c07d0ad615645698b4b09292b4e1cd838915a52a4e5c0861f20f2148e5a280590c3e1c343858b5d0a462a4c57d8c450bc617143038b5895272d145b0861f16ba148c5498b4d16852d8621a807d01292d765a2861f086a01f45a58095169b0e441cd805900ba0aac1c493310d262d3457d8b59894a312a5a6c39107360aac3498b09894612845844b45806610d403e8092952710dc61646f788ae10fc622461f886a1bdc30f807d151b00cc02f809293430a344d446f793421a6c22d8c2d0c431a6c2f78b2917a201f45a58bf5041e1bda30fc9a10d3601f454b8a8d16962a4c31085c90c3e2a6433989d69527268454685ef16522a04ad58611153a15842ac870d0ad60e743638aa50d362a5c21a92bb099e56ac2f8807d24a60bd422b86a11526138c55086bf0dae20543ff862704222a124d0c44d0ee118d654e8a8107360e441568a85042218d23b8cb810d37178c4144635851a268203ec63500fa10d48088b5880fb2d643b8807d0c6a08c41018619165217a45c08b45169a1a6c5fb4b4d8d321c345a6469b8e1a1a6434d868d17f52d165a2862c969b1aa4351868d18ed1dc65ba8771169a18d25acc77116f12d56010905a969b17bc5bc8b298e1a1c2ca4c407d80fa29e232fc80b18ba197a562c6130e1a128c34b82a714d91dc603e8a790ee218d41188b80905f1ab4adb47718c6a1dc4386870b0bde41742508b868ee311242fb8635045a080c3b88be518122d148ea47718892080c3b880210e7e56423b8cb59186e2fa422485f70096080c4178771040120be3e987d10eba201403c92e1105e00745628c2f16520c6c55c477189f22d6461b85ed0c6a2fa422485f70096080c5aa8b4d0e0e30ec89c8c2916ba2b143b888050eb601e400e8b290636490a3b8c70d0e1220bc3168c2f0d321dc25aec4490e16006c08692e121661d6c61788052082507c61947078e16185c1a7870696ab13e43858b5516ae30ea5accb7504062d6422492da96b311242fb8fde96af185c37e48198e16206231ac63516d1289638593fe8c6b01f431a8a78942f115c54948198c2a145c37e477184ee514231ac771142e112440c86950ffa18d41018a2516ae46245ff4b578ee2206434a87fd142e11243b8820322e528f6ad58b370b962ffc22d9172942f206434a87fd0f261d6c3b885f90c6a080c5128a172b562cdc02485c90b962ffc63c845b231628f259bc45b0c521ab4ad94a178c6a289440c86950ffa1e347f787710406566c22d85f90c524b6c3568be890331dc422d86350e161c2450b877110322cdc5ab804904061dc440c8b6d100a1d6c8c587fd20d2442c5b985f903ca0ca424e828518662bdc562809f16b243ec5a6806116ba3094408923509f203fc8158077003a2ca25aec70d22012d66619870d2b5a30ea5abc77110322cdc5a2d2dd0ffd2cdeacd82030f2d28963858709142d20665b680490ee217e431a823b0406442c51286ad02262064189831118fa2cdc2e5801d162318a48c2909e9033012488585ef0bf20794194870d0ad60e742b08559103232043638c4b00f6290e3a990692286204240cc04922162dcc58495ab0e161c2437990fb0c362d740328a4315aa462c3ad88050eca2062521c0491572027c63b9029186a04a44028b370eb6007403b4a3d891e2b62512c771040612741428a2525d928ee37a8810944b1d6c402959e942f0c4ca834819aa0e31f2403c70d07360e441558b030d2e128c3088c448d3f1a7c8ba47718c6a08ec5c046f784ba56ac0248bf50c2231ac37b8ad104ee319c34f811322e91bdead5861118d609740248bf5021a1ea231ac63500fa092231ac80710321bdc30486350c0e1dc448f4a159f22290a3b8c39707220d4c2f1882908861dc4629488da3a62042403c8071032)) (q (ReplayFast.packedGroup 6 0x2004402905d0f461d6c62582e127e62f641428afb16a20d1c9c0439d968a17bc5948b69168a56ac308882f00fa494c34d85ef1652187461a87f50ac21564386856b073a1b1c268831303be0fcc2f885230092192c03b875b100a28f234dc07d168a077c1f98b4b04ba56ac2f7852315322a445b1869b165218445348a85152e2a044178a9d02220844616908689a3077c5a295ab0bde01f4386856b073a15841c88559072e13445488a890d362ca43638611152e2a041a98635954a0cc431a44d183be2d14ad584d10c322de2268c7f503be01f45a28b4b04ba56ac2688621188a2fb46058bc90c0e089402487a9189513463fa81df07e62d14ad585f10a4601f430e93590fae2d8c2688ac917da302c5e4801b0d5a30840249053051a314c3078c4a89a318743fa8b452b5617c403e8b4b04ba17bc291870d0ad60e742b085590d8e1844417887b09a2204c5f28c1918ba2f02409c81314e62efa409c04920a6300c8ba8c808faf01f45a28b4b04ba56ac6238bf7182a2f4c30887d7009245d463b46d5905e27120efcb450bde1c3438581df20ba56ac3068b811d221b543fa8b4503be1c3438585ef20ba0fcc03e8229094231dc5b18765824221f236ac70d168a1c2c2f78ae103bf2d14ad581df0daa2a1435686a5152e181c54e46d583be1a641f98b452b56148c03e87f50eca1ab4352881318d631dc451860916c61b54640801b184e12cc62f846b17124aea409cb452b5617c4291807d0c0e319c5e88b6315a2006c8778c208ecb1fd402581df0d320fcc5a295ab00fa494c2918bf7177e2d8c55f801b10262fd44178c3500ee1d4c34a957f0d25077e5a295ab03be1d945fa88138c0e3a423b2c523168a56ac0ef87650fea012c1f9807d1026181c3078c6717a231cc5b1820f09a201dc3a9869520d228ec89248138b6e0fcc5a285ef00fa2d2c291870d0e16083c2508c7718d62d8433989c48ecb2a5c303880683bf077c403861d083a2d14ad5861b07e601f49298523009630d42db87650fea01dc00d86d516c62d623fac3f300fa044c0878bf716c62afa3b2c7532b0a290a36ac4a115a916de2508bd683bf18741f98b452b5601f492985230c1e077c0258c350b6e2f4c5df8b630226134496245b780fa2d14929861d186a012cad5860f07e6192c5b68523022616dc84f464b8c3a2d142f7852300fa00742688b631cfa2ccc829861f182916de291926289a32d142f7852300fa006c409861f10f5077e5a295ab0c1e19fc1f985f100fa494c17a8b4b04ba17bc2918a9914ca2a145408aa516c6084402b8a6920a6044454483130c3e2a8453886bf0eca172c0ef87ff050e20542db86d50dae15e4268849f0c9615421f9cb452b5617bc03e865907e624ec4e98a970d4e22943fa8a90914b2a1454b839b07222ca43088a810d6e2a74156821113411fd603e8b45169619641cd838904fe148c2f795ab07e624ec4e98a970d4e172456e809f150a107457f8a81114a0844acc860f050a2a943fa8a750196400257fc3f313a62d142f7870d0e162b8682e880695bb2a1454b870d0e1629b40278a810c3241745848a9093a724ec03e8b45169619641cd838904fe56ac2918c5915ba184c4e98c130d322b8457d8c4517da2f242e4804e95c32b7403e8b45169619641cd838904fe274c60986992b56183c309893b0be2148c2518aed161e2c0c5ef80570b9218a43fa87fd15c21a5483491b1223a2bfa56ec07d168a2d2c32c839b071209fc56e89d31611318e0658b4a93a701f45a2804113a52b7603e8b45169619641cd838904fe316456e8c4a98b301f45a28b4b08c6032ca924add8cb201f45a28b4b07360e2413f82b5968a0ad4231807d0082129457d89d380b2272608a808c856b01f45a28b4b0196549415a493b80fa2d145a5865907360e2413f83f32b561a6c30388a508de032c04a48a59522201e2508a9c8d3f08548a443f38cb2201c1f9869e90f72b4455d8add2ab22b021f9cb452b560fcc34d86110d6d0fce03e8b4516960e6c1c4827f2b56148c1f986070c1a18c4065839b07220ab443d88a309422fb41078bc891472fec1078bd690f721dc4d281130d0e2fea1f9c07d168a2d2c1cd838904fe02a403795ab24a6148c384847b0d6e184c307868b18fe032c43d8c35127626944e4857d076a065c1f9932290f715842b3852500de11ec62c8bf5188a31cc08984fd11451a7e403806f0cb201f45a28b4b04ba56ac43d862113a61a7c23d88a48d3f181c304860d18c631bc34f84a117d91a7e02481130d3d31be2508bc88d3f083c34f4c638ac2159c2928bfb1896320462f8bd7041e13f44e749d38d561a745fa860717f521ee403806f0cb215842ac861d0d4e22942d2887a914b2d142f7852300fa15ac2ac85672576271424c93590fee187c8bd487b8d4e1874403806f168a01f492985ef169611ec59488a5186a274c25a887a914b2d1432c807d20562d2a40dc61f09e1201e4038b452b5631bc30988a508d601f4929881b18c61a9c61a89d3096a318c3538b452b5601f492988a508d631bc3098c35100e2d2c32c839b07123fd413f4c6380fa2d145a5865907360e2413f88072b5631bc30988a508d62fd45e881130d56083c7fa4c3580de0e6c1ce839126b208a49ad481b80fa2d1445288072b5631bc309846b0bde148c2b085590b52) (q (ReplayFast.packedGroup 6 0x265c20f899894f31ad4a12488d8d662a2a0e5c5610ace072c84d834b0a4e2de484d84f903960ca4304870d0e162234854823f14f217842e250a98c8a4a6c359843718671284619488d80fa2d945b4888d040a2db284dc70b2117182437e5087851a278a83bc10320b9139e03e870b07121c241cb85df09ce5292096c12d107e0e040cf41a7879e0e9c2bb81970eea069c92c40d78f763e1c06b496587ca09441738fa72416063ca6d949b002e2594a60506d87260e1418e505d843a098c9fc50538bce1252819c7090e6940ae05c9536a00303048d94ff5a892005c05ac0b5029d239647088e50a66238a7e6c5e9283d3ede41281569f6b003c8744f91aaa23d1c65b820f1c413d1e114821119551df6991877d20653d162838e5a9e2b0b44a154edf8e762af276ac0ed07d2401a766c3e926293aae2cb8a5c9d430e9c4e7426d843e09b24bec0d512f93a662838e2c86730b9419c4d9187be3642747cd9d29ea3c9a6f6c3e11fa525f64be93929b230da49504cfd99fa3a9c75a8225199533f66c88cfd04363be26c8d577043233b263fd2c90412088c77842079d1e081c10c821d040a3b7a103cc7f040e3b52407c5d3101d359e39983fc9ab717cc637474b8e961c5a625c39b189535362528e6099b7032c24a4ccf8792056639581589937086c102821d19b5320603e827898ff3b341058ef698e703b4a0044e789ce0c725f7c3b717dd1a3e132868e98df1734016821d247529760768a5c98cb54249bf4c5d81c6500c5b54c59879a0fc2625c07d04f530de1d88267032d30d603e839b071209ea38fc71f07dd30b62c384f4984f01f492a4c198192359a5fbc3c903452fbe1b49222833b163c0ce4bdf887a32da5e6ceab1d32083c6674b899f6a06525b0c2e706d20f7c1a84b5d9fde2f0a5acd3192af92d463f98b499f160eba5a2c23d03ad2cde25084a31b212c762c9852496131b1c6ef47498e923c2257fc5930a4d2b861f192d495bb1a6431f4ad39e1a3a841348d4c957f0f8483b4aa58baa565253ac2631ab529ce7a2844708ba114c7a34a7188721114683445188a23442532ce4d1cb610f465a4a5d87d23e32529c4a3148712849944a3d8b0242b24e5c9cb27b928ee1f481b293a70edc1fe49cf87a20fba4e5cfcd28b92686054893ba4725172452c02f2135228e3519174902b1754a4f47499e2a141c6f6440d8056176c10c874908190d061a091b68ca3193432882b08daf06142d886608b6b172c35482670c4e1ffc40588150cc216d436b487b80ba45c2400c0471001206e025801f2115204e2e786289003007ca0947f58092462c3e086d48faf0eec98e4771993638ba36ac5d316b91a7e34f8e670882396a363c6c71bba140473146c789fe13f46f2469f88ae10fc72e469b8d3638c41108e288d37087410c8e408c97173c10e8c008a471814221811317dd0fce016840a873b160cab742b5808201f4a3693c883bf46645a4407d968a01f45a5804103be0ad42368093012a0164065811c856b0e745a295ab0d3e0fcc30b8b4d00fa148c5a282b507e656ac307839d0c3a2d2c20792330da90fce5a295ab00fa148c2b0856707e6192c4e889c708461492325c3f3056a2d141ce869f2b56148c2b08567169a1864292840f149913461da8fb728b90fce1f984f90c9613421f9c07d073a1a7c1f98c5b17e230dc356869b13ae317c3588c648d3f0ad40ef8b450bde01f42ac856707fe206a34dc4f90c9613442508c408c97077c5a2862188c647aa268cb7909fa2e3a15ac39d0c3a077c03e8b4516960974ad585ef0a461c3438585610ace14b483884d120ba185c41792330a4a192c4e786210c4a128415a868715920444843464b8ac22d142f781df0a5a41c42b395ab09a2185c292839d0e1a1c2c82e882f00fa2d2c30e9233008229742b085670a4a18841138625094212946058c4118a62bec2808b51068e41b492646259896320427e8c5e8c432fb460184fd17e113465a285ef03be14b41ce861d00fa2d2c268882f2466275c7c88b45073a13442f781df0a5a08442db8bc889a32d142f781df20e20e741f9807d1696134462d8bf1179a19cc356821113ad13462b08b450bde077c29690710ace56ac3078525073a0fcc03e8b4b0a460e441cb84d10c4a188430f83530d361ab432589d713a226ec33986f51cf913462b08b450bde077c29690710ace56ac3078525073a0fcc2f8807d24a60bd45a585230e161c2437384d08c4b15845a285ef03be14b483885670a4a0e741f9807d16961c2c38484d70dce189234dcbed17ca2efc34f8c028c9708441138bc08c432cb45908b331676188458e4625989e31e45ff8c8317b6188633986ad09fa08444e744d18c4231e45ff867309a118862e586210d5a134431286730ffa311c5e98e7d20d2015c88e462197da2efc60180570d7e447485486d689a31ab44e58a5304222b4c5e4439d83be2d141ce846f17010e765a281df0ee201f45a5804107360e24049809500b24cc46098645188a2c0c2548c6a83bf0fcc5a285ef00fa077c268861f0d360e743108b452b5617c4291807d188e31145968b630c0e183400e8ac917da312c62e8bc8873b1a6c03e8b450bde134430f92530626077c1f995ab0be22d2c12e85230e1a1c2c1ce8c47189e2cb45b185cb003a2b243fa8bed04521ab45888b371792) (ReplayFast.packedGroup 6 0x2ecc5eb821d0b9e4ada37bc1cb103216dc2478b930e1a269438485e70cfa1ac437b481d8afa4d2a37bcc1d170e2e045e78ab28b6f20640f880350b6e207437b82330125207601a85610722023c53c8f8c8def1bdc0e58819183a26941cd8391103a0a1415682ab0cfe0354906886d04ca319c6238bd30b9e1ab4acc486da65225e240ec1cb103207c460e85b70dee00d44d2888310da20744ba828b0946277c1328c4692eb128c5e4481d885e29b430886b7132e20745eb486d96062bb44cd887f16062bb45828afb0b9e1ab41328057210a1df44bc45b78dee072c0f88c1d073615841c8805d00b601640db82ab10fe16dc03f8ae5021621b243fc21d040a2f4237bcb93039620640f88c1d134a0e6c2b08391138a017402f805b00b22a2c0db82ab0dee2664145887f04ca128c623487f90fe03644ba4999958a2c0a37bcc1d00be0174545820507360e4402c82ab0ac2016c4d2856700fe2a7437b8527132626641458afa953b01fc60e8205073601741c880590556017c02d8035134a01f43868389072e446c54e86970b72183c20d835b09ca0c941ba49c5839620640f88035138a023c5648c4514f2128c5814ac9839620644d281f1183a27145408233006a023c545839b072229e41558ac5051627941328441188d2b162208afa953b0e6c1c887090d6e0ab439a83eb153a265c53cc11514f12a766338c4518d60994355908095172f442208bc88def099437b8c5a950300d404949c5806a024c60e89a507360e4411989c518ce2f4413286ab14da483435b8c6b055a421a536cc670d5609945e8839b07222c0c155828b13c646e435b49c584662da460e8233006a26941cd839111060aac4cdd1b9132f1adc417896b13c631dc13284a5160925ae2b585610ab2159c14593ea910749f453c41f1903226940e58b9300fa220c0f8899b138a3b045d68a7d174a116c4fa8229132e1adc12284a312d62ba24e2c07d138a41e410e8997048a2edc3ff901f207e007c54884a1158a2a72534c5f7102527166338a97188a044c2ea821b1037110c40d499b83e2269438687090bce123c33e86b11fbe266c34c807d0e1641e410e8997278a09142f881ed1026277c3ff8687203e415456a499b80fa27120f8c9a500fa1c3438481f10bce123c33e86990d62266c4e2ca8b1749266e1318ad114d22b240898bca83e301f44e2811303e22ebc6338c470d5a2f2a0f8c9c5022601f41328bad174a116c11485c903e230024b5c70d0c260a9c34b48839032072c5c9807d12d6220c4e2899b175a099463349c580fa29f41328a9893372e4c0e5881912d6220c03e845b13362ebc2e7801f162230ea4cdc45b04521ab403e85c904ca40441228b97138a013c35b920d15d1220e610807d134a25ac4418a7d043a1ab4536920d0d6e266c808824494db308403e89a512d6220c53e821d202229b403e839b0722091415594411501220e356845b022627d444186b7241a047a610c96b00fa1c345d68c67152e1aac2ea81130436007c0e08783101a1e8c1708285228e44046354a798ad6156424c496b934a01f4386870b0e12179c247867d0d321ac4a9f824514f20e6c1c882ad184208444b54c2180fa2a045cb8bd72aa62aea4b5c07d0bf230944b58a7d17662adc22d828d003630824b5c5cf04c625ac5344c25932e264c22d828d153929e603e8bad152e2b446358bd11936044c13193ee934b01f41cd838904f2123c625481983962e0440c8b930ad615645ba89a514f21ac424a8c25182600bc93e4c2580b2304a53ccb87183a17cc22686ad18dd26965c981cb10322dd422686ad0e1a269453c8c25237e2a72612c07d1ab629f253cc81916ea29e460ec07d16c929e60898b93039626943568bcb20222de24d2c44d0d5a01f41cd8391048a26945cb8a81043a044c4e28bcb0d622f246128bd6934b11342e686ad00fa0e6c1c88211138a1ac415689a5051a2ecc54e802d162125ae22d888d803e2c4240cc5590ad6124a403c4cf0dd5189635485d3005a09949e741cb97261c342b5870b0ab2072c30682350b8a4d3c31245b792d61df44d241cb97261c341cd8391039616dc305920d0d6641822dbc5b70ac215643848a790ad6156441486258bc2124a2dbc39b072220641568b6d072e0e44875835b16d218942db8b8e8c4b43ac59e45b7970e0cdcad241cb972601f41cd838903962de4312888d0c8a1acc35a827b100e307462f8e910b6e30cc2508c77086e265a62fc07d07120e441cb87ad21fa46c4192835b06e916de10285b6983b01f4545c4a11765201e03e880713c228645cb820f14f92866102821b1501278603e8bbf17360824542480780fa0e6c1c4827b07220ab44038443134a27844cb488d8e1a1c2c99a888c93c31a1c63b8bfa911b08fc5bc8c1d111a110c403488d87360e44156881d170d18965c9870d111a2e4c0e58b7913c208fc38485590ac20e6c53c862507220ab42b385251516207420f8a188c4b01f41cd838904f6159c2b0852517f62a7462f862518ee111c4f94a198d0e1a0450c481d8d0e2072545c70d0e164cd24f0c5670ac2149403e839b07120e4432286b30d6a0ab413d8e910b6e27845458c77051a269420f89a698ef01f45d9826518ed2a2e03e8205056e2ea45dc84fd087e284a4f0c07d133208145d48bb3177213f414689e09333)))) (q (q (ReplayFast.packedGroup 6 0xe6e9ee8af915b50e5e20980cd09290d862c085a886a3110c9764339889e2f0a18ec42d061b148428e8ab485bf0b7c6d484a31ead0b7e25084a51b410a5602f91c48527172c2d991a0848f00f492b41f18d5a044c96341cb80662d1205ac0b5196610e465840b588a6111c7254003872e0e4400180b503e2072c14a82470526139a14ad17d06a2208a0e5c1cb048e000c27381f1169a187403e838907220e5c1a9824316d20a5402c9171063a2c545b28b71135e2e3a14ad079241a116c03e861d04860e5c1c883530c6a2a220e5c24703e202d4273861d000601f41cd870b0722090c15582df061a072c5df8aed051e2f5c8da85171515072e30e870b06722bc414a8bfb236a145c0e543398e160a2c4b591b50a2e2b12186c00309ce07c45a689aa85bf0e6c1c882ab00fa18741218b4d072e0d4c18682df16d22dc44d58339205a300a19cc28b089a2bda186c39707220d4c1cd82ab00fa18741218b4d07120c7c4d589b3137626641868bc1172e0bf45ed430d80fa0e5c1c4831f05162bcc03e833118062ee46418b0f05fa0a2c4cf424b8aea1d2a123c1f109ce1874001807d0486000c27389c503e3404463e81f10e1a2fa20f8c4e7202207c483c81f109ce1874001807d04964d644e341f19726000c273830d0d32404403e838907220e5c02e81f107f2091c8b3831d00ba0254047820303d200d40178a151812302c6038ac0848f0a1403e80ff16da2de45b2905d09462acc08a8ae483e3404414941df8af2136a05ac1df000601f438583890e120e5c40c89b5016a07c4273800300fa1c2c1c4856107220e5c2b3831f1456265c80890990a4a293419c8355048d0ce6101861d0f564d62123ca370dea0d8460f40b583e2404405a41ef803e011c03c40b583e2091c05a85670ad601f42b0855923ca07bc4da83390de616da19cc1f1016a159c03e85610e1642645dc41ef80fa13e427e84ff17721c1c5a040b58006139c0f881df136a01f4386870b071215841cb85670b9e02d42f58f990b8a0c742f886170c5614943ff901f067226c451481c303de00a451186f516750ce627385cf000607c44da870b0e1a077c05a85eb0b8a17c431588030fce1ff483487ff203e1c2403e839707123e6418e86ef099e159c2b086170a4a1b34123833907e6447427e80011386293c29d903f03da15d4ab18a131056189641c932287e7302c17d8b2c867321fc60f40b589ce173c00181f1048e077c4da81db00fa1c3438583890ac20e5c2b3831f016a179c2e285f10c2e18ac29287fd149a271c515906903de1c148cc8a3709fa0f5c19c40b580fa0e5c1c48003063e26d405a8c1510da31e205ac07d072e0e24001831f09ce173c0f8824703be26d41f98705132e17dc863803f0ffe1ff4402901f20d21d6c858919916e20bf46158ad916be2a840338129002e02d404743f380fa0e5c1c48003063e26d4515424783be26d4273800300fa15ac2b085590ace2ea460785cf0442279c62090c70ffe407c82b8b2f1f3231844cd92a7037e0094565848f048d077e4da81f109ce000c0ef8c29202201f45d48c0f0442173c38587091882303486382f513361ffc7f7901f07e6207c26786ef0bca091e62d826517e1077e4da81f109ce000c4f38c1d16ea091c60581df043a2f920efc5f70b9e2ac486390e315121ffc3fe8b25140a41a40ef42478b9e1c2c2b0856704424bbc31288071562313c4d2802d0b9e1c2c3848fef203e0fcc40f81c3099e0bd437785e5048e311a403c5cf0e122a445508c0d218e0bd43ff8fef100e0fca312c62516f126963ff94192132314a312c22124ba4bbc2e7870b0ab21c242b385f7181a431c17a87ff0ffa3fbc83483f32332133c5058b39134a1bbc2f2862494172cf4502c12900622a7a4f3d01103e118965998b21167617d431249b589ce07c422b901108823102123c26517d907c627389b503e2139c30e800300fa26d412389c5969a271a4dac4e716a60e44001807d09ce18741218b4d072e27143d58351136a2cf45b4832f16e12716001807d07120e5c18e89b1138a265a4efc35f2959271638585590e12159c37486eb0bd613ba4d2c6eb217e13ba4cdcc0f05fa3182382cc4f05fa302a273cb8100062e4c03e838907220e5c1fc899b063e139c382499b97022e4c001890907220e241fc856b0e16156438482f5294a265c4cd87ad20661ad4249499b87220e241fc8704933301f45f28b9b05fa2ffa382c5610ab21c124cbc07d132e2e7c5da82ff1631265e83a82fd06022c92441c5dd110525e602e823722e125d6306823725d5220e35a867c90ff01f45dc82fb167521b617e8a2a90333e642f5831d0dd11f060c387c114151fee1f591548def0124a3345b78a4a2932268c07d043a08a453e43cb80fa2e6a16fc70b0e1217ac3fd41f188b6285a001c00316d9072e5fa844117d9000e0e58b930e1a1c2440c89a503e200d42db86590bce123c9ab867d0d321ac437b8003016708cc942400380fa0e6c2b583890ac20e442ac83970ace0ab40018ad1156e2aec56a828d08ae2b2c87e84e5064a2b6455683011409000e1cd8391055a01f44368b6510fe009413180b317a20444146917505c2000c9e887a081670d743848b6920aa1e0c3d187630efe1a542f98263004a0a3488589e703c20b7c00183cb09a202ca436c07d18d6) (ReplayFast.packedGroup 6 0x86c24792ab1cfa398c2ea826510350a3671b8185830a398c1718cbd0e0a395c54d8e770d5a1e3c6bf94051d060a3444680ff022a41746a0488d8e0a395c1718cbd030a398c3d1c03517651e3e1718cbd030a398c3828e57153639dc356820505162dcc83b810b0f1e35043d1848f05c21fbe1328e7c8e0b1c146bf82e3197a061473182050fde3a0c906843508d239dc2fc86ad24791fbe3828d7f05c632f40c28e63040a17fc352888d287635040178115247a39dc23487ee911b061473182e3197a017c21a844d203639da382c2e3197a0614731805f17e6458c73b410384c6040c04d81c085c70b8c72b85db040a044c38242e3803e01240c28e63040a0b8c73b85cf111a442c5b98e831afe483421a8b10911b007c3c6901f0f834154552877f9a82123c73e42e3803e01240c28e63040a1184171877f1afe0a2c08087550ea6407c34a8aa503c639f42d7848f24f635023bfc1851cc648343e08e8285c7061473184610bc2182c024820505c635fc9068e83022611648858e6d0f262e64ab2875b1b722f646f242e385c6116473642e3820e061473184610bc2182c00f8205173255946dc8de517b21d5428f901f1d0644cc55286af1cf906161718185088632f20c2c2e3030a1bde21b8e56830b0b8c21a888d0c0a081401a85e10836133c37b80ff087e39b487e87ad1d0e36e401485d90efe1e0c34a8763030a35fc08a8d4104c602c400392468def22342f082e3086a00d420d84cf040a10fc736906321fa1eb46f28e871b7200a4092924685c70b8c4fa8cbc85c7007c446860500ae081425081131d061bdc30387550ea6407c34a8aa503c60b8c73e488d9cee173c5da8bb7111a32f25dbc9f5176b110473b4add8d2a49fc5b98d7e93eb181410284a31afe27d473b85cf18022e6c3fe927f1a8127d610284a31afe01644fa8d4124fe04543bf87bf1786395c237848f248a39f411f85d5154a09947238029037e36e417e8f991d0d27d610284a11d06181402b81b9015250ec1318e5708de2b745da877f0d2a078c142912f04fa27d43598e8a976b00943038aa5256639f474386af1f352b763028b9b1cee181c102943b1cae178456e4b9b8d5a2e6a3f7d17920c6398c10287ef047e4374736852b0d8e270a3f7cde5040a391c3f78b5d0f192ece02f8463011d1f0608986f7212e1c32136c7c104da35043778db8975f044c9fe4bad8792555238dc5df0bba1c6a5d4c31324e91d5e0108123000a2a7c3ab4ba5801e002c0bc4b9f80664a1219dc347067604ca5cdc21d24cd2e5e0c680b729b52e261e894e0970f09f45c0d253092d25ae1f2838305da0bbc05b896a96f30f9412882ab03e61c241e38b79016e0634a5f4b79878e1c241f2825129b640ec4b54b758cde5622141c05305051d2e03e874a872f163c1cb45b78b1216da123c07d048d2dc60c592d094e3111c53845d1889617425b4c04923151f2e2f987ca96cb01f495a4b5f80fa2ff25a9c07d24ad1c36024870c969b00c492649998b2e26625a2c3b907f525e6238897890f708cc43d46df8b1a1b7a5a0c07d24d9072e2f181ca967b19a464e4b3b80fa2e5a53ec07d14f92ce603e8bac936f4e8488f4283842a0a0a0edc1db136d2cce1e0954c965f0e2c8664b2d80fa4f1a394c3db0e511d7e10f875e964b56ac9674b2180fa363a49ec93d127d2c6617786ca93731a8c4dc4b15a59609f2587c3cf1e292c162ba89da96070944a78471f8e3e167257dc3c70cf64cba57cc0cb252d0a3e1478db305163bca57bc70929d92b0656093de95cb1a1c74241c1804a41640e0497d92fa2b92579c5db0e092bc65788edd04163c72578c205043a3bc2576c3a7079e0fc4082917e95d315dc0564ae59ada35ec1468d6e95b30c541b94ad589be4252568c3e506b52b2e87b81969593164c9b1479b849e1a143cd8fa894270dac5094ac58b2a06ca560c7b71f0a20e45594a4d8a8a16aa511ca23149a34d255dc26318212ade2ba92c29567521ca35937e955b11d411f8472954316445fb428990721dbc1448726953b1a1c0709376851f19fc747828f051a364a548c4df22751d26363874894f32f3453c8edb041233c2545ceb51df2098c6a94a899b8e374c17e8dbe94f3086c1028ce094cb0e240cf40b5816a2992536c581266d293e70094351c4208247064a4d84ca34da51bc2fb2062415a1bdd52306f528ae5118e0f04c638ca511c26904ce380a50bc4a119652856305918e942707a481b4a0b896612d442e4a058562507c15549e794e2340a4e2d121056126ee1f19382834b515c0d249b585ce4daa4d8c59506c126be1f4916c934b0964951499f87d203b40d7499b87d2208a4cbc3bb0b0a4c0c4cb819e933313240b38528932f54143778b4e815b0e9c056925b2ac121fe128887e92d70944803887f85563efc7e6827890db0e9c5c48ea08fbf16543ef48238b2a45b47c781b2903f1dd47c593dd1f561c5238ec3c30e3920661e88ae6900f113c3e041e5803e0824024946f03c91d2e1388275073d0806302820120fa427a386c20f2215102e013840a8e0f179c8468ab48e0b0084227804927f91bbe04f80371f1d18d6229807a8bd73e341c081a08b6f1b8ca1794888b672d2ca9a849682030114080456780ca10b229dcb73212e4bca273c64d0c22171226dcd7f021232f21f9c5730b39)) (q (ReplayFast.packedGroup 6 0x6f408180451f323a1c2e584e9008a3e6474382fd254e06fc0128d41091e1fbc71b44e9a03e1ffc410828686a301147cc8e87037a040c2e5803f09ca4aec9ab8e371c2639f4354826505fa06fc3c1901f101a1ffc9eb866083df389402281ef09ca4aec141c28d1c2507be7368457037a18740228f991c4a17e474381030b9600fc5c68b8f23420a0c3fe8de50d2a04a40f78cbd00b6005c3c583511cc638dc5b98d7f0906159c29084e883df0d744e3806f049106f608180451f323a1c2e58e47037a384c95d817d099e139411c822d1cda38dc65e8e2508ba01243cb883b0ffa200c4028e830d2a1f9c3ad8b7316d235fc6a0920d0dde1b1c29e41bd9c8e040c0228f991d0e172c01f81bd03de0a3471282331c6e32f400f852309ca4d5c73e8aa50d5209943c1901f101a1ffc33085b10c51148e0de8233197a007c71b81ef008a148c6f28047184620543bf4523807e04a49bd8067068e05e400b859706a21384808852486a300fc5f3904c83df06f40dc823306a232f20dec1bd197a0a3471281ef06a3112414341ef8206271a0dec04510f606e61468e248207011410181031c8e05f47098223041632f443d8e2482fb17bc30f4103840608ac1108215197a384c5cf8e24808b011471b4073a0223892022c0731cee01146bf81031c2605f40dc8e63037a13e40f78e6d0d5a148c1a88e25088b48b404e4351888a08441a84523888a080c1178e2506a347f440841ef837a13e40dc8e63008a35fc0be80590206384c02080731cee11b487e831d1d0e024c2e5822f1c4a1104600910d102106f60dc8e6300e639dc356844100e639dc0818e13008205f40228d7f00b206f4236831d21fa3a1c2e581b91cc617dc0f78628863b080c04941ef8206384c0be81bd08da01146bf805900821ff4049869500e639dc0be81bd21fa3a1c2e581031c2617bc83884cf0372398c2fb80451afe36e45c68b8f040608e41178e471c4a0bfca908add224a37946a083290b6a05dc73e81ad0e0d06f60dc8e6302fa040c7098041008a35fc0398e771cda11140de86ad063a0d441018239045e391c71289430c5a37940f787fc86a339dc3568e631cda11142fb8db906a2379436380550fa2201490c8e8707fe489472343519cee01640468e6d06a2391c24fc22711d10d461ff8bc51d0e389426b821113990c7620781bc83df022c11792131c4906f60dc8e6300e639dc7368445123d06e60be81031c2617bc0228d7f00e639dc6dc940508c614b414a8e830c32389410881b91cda115c8f58e6d099e13e480c904083730a5430c8e2508c617c402c80410ace024c27c8519047237948708e4682fb32f40398e77024708a422d81f0820701146bf80731cee36e40148103024639f40be87ff203e41542478d4082fb39dc0be864b1cc505f60c28e251cee087430c817d063a1864153864d0d2d048e65e81851c4a39dc10e802903721aa45528787203e1d6c3ff81231cc618640be881303de17cc6f28e83245a50a4972417d886a0c9a091c44914d1040e73b8103203e1ffc0c28e25043a173c6008e630c320a52081c21d0f8101160818045197a118c0914045820610d40be8e1300e639dc0228107184606f43bf431d9d0617cc3518812837b01cc73b817d1c2608746dc8029154a1e1c3ad86a9030a38940808bd9179611746f28e63170a39b2081c17d1c2601cc73b8db90052061471281031a8206f4143d0111cc5040e10e85cf020506f62fb821d0b9e123c73e86a9279a2a920bec0d500e639dc6dc817d003a32f40de85ef00822e3418e417d8bde01045c6817d197a0a1c18ec22f00ba0ad46138e630c260b8e2548e82850f05f465e80d500e639dc0dece2505162dcc34a87fd024601cc73b8e25042217bc0208b8d171e14b414a805f08c6184474182af0d4606f414387cb063a39f2143ce471c4a37941ab832f11fd06f602f823921e607540eb952513524844852830b266105f60398e77045205f421a81f082fb08a429d8e252022048e2518e6280e736e40398d7f1c6e048c7318461153632f400e8107255638940c2820f1c26010481292bb00d2133c6f2812518722f64723875504761da48d294b6824701cc048c4a31afd01ce6dc807300c2016403280631bca32f47318e25051a384c71b801d024a010c005820f287e39b423592bb099e148c723823b253652dc30382f51d0604fc94e910a80e717846dc8b8d00e6384c5b28e25012239b42358e37024608f465e801d0226147c74191f91d15048e0488e6d204a398c04e8607253502762508e82812340947318e3700e6384c0488cbd171a2d94712820f1b7200745c58b8f287e4bfc2238de509f213ec107804900f21d4c34a912506522ef4142817d035a06ac14380d5093e05e4909812302421d0c0548487013a26dc2b885508123010411e8b4308de072c91392bb077e43cc9088645214a4cc2039cdb9051a389471b80290bc20b8c0488e6d08d6453c65e821b02264a2c11a8e4705f60d44271841b0076350413181bd0f061e1c3b1807286a336e472382fb03720c8c4284091851a38941718e3706a21c1465e8237006a0242382c11308b2215a1a8cdb905c638dc014843508de118465e8e630436044c0258351094220543aa8e831cfa407c91682a70d5e08d4723884f10ba0af45ea42e381fe38dc8a78cbd0242) (q (ReplayFast.packedGroup 6 0x1d47128283013a391c03a8e250092011472b8021255e08ec6dc8e37041e01e43aa87531fde1a5426c870d1d0e3a0c3fb8ec51a821fd473e409d80ea389402480451cae008410980af21ca0272057c045089e395a04ec0751c4a084c02480451cae00848c080751c4a084c02480451cae008405785af0ba6078c04e8e7c815f01142048e56813b0a1403a8e25225e4d7c71b409b837201d60228e5700ea08dc65e844f008a395c03a82311c26026c5ae87548137026c6dc80451cae01d411b8cbd004208d47238e370462384c1018101100235fc6f286ef2876350204dc0451cae01d411b8cbd046a391c1188e13013a113c3af409980d62d4a03ac09b197a011472b80991b722e34227809d00ea391c3af8e131c6e0894057806316a600e43b240af8136027403a8e47197a38dc112811f1095027665e81131c6d01d604d8cbd2086379402380451cae113c04c8db9005601d43aa8fef09b23a1c966809d1a821fdc19c8e12813b011472b81870daa101c7098e7d099e0c4c5d886710dd5026e0228e57013236e40158b8d1682384c04e80af1c6e35fc6a08105008a395c04d85db04c6502408e81c10ec608643e18e47030e43742258e6c815f01749168e830942043a04ec05d005e27246bf802f00ba0274057810fa2c6398a057cde5009a011472b8b8d1682384c2ed860d25d60ca402e80991b72107421b80af1cda11c404940af8d8e453204ec02f008a395c5c68b411c26017404c8db92086391c97a8e63086e00bc0228e57012611c471b8e6d0432497204cc60d008a2e345c7809909f2027465e897900ba4bac01891e91cda4fc41f286c702522d345d5834d002e48bc7c682570aba154c2af839f014e06647fa8319209902760228e57171a01bc010844f013a379402380af1c26091c96580631d0e136c2eb923700e902be0f88099013a379402384f9015e35fc9168e83094220b473140af808a395c2ed844f004204249fe409d813213e43068067013a10cc731409d971a019c1238e132086391c1a88129008a395c227802100de012c403826d1a82136c01b8077153e1d5204cc099013a32f443d84691cc61114048409d808a395c04c92af1c26176c01690431bca011c2278e3704362eba04cc0451cae391c04c8cbd013a02bc26d844f06a2047c43b40af813a48b474184a1050d027604c8cbd1c8e011472b8b8d086a0274731846500d63fb4736824706520d4470980af1c6e50ec0898d410c6a1bbc01b87531bca1db4023875702c502be0228e57197a136c31a87551fde0ce204ec099197a012c21a80451cae2e340488063245a091c7418e130bfa10845ae87cc8133017401893f101321eac0948b4d08d2005c07380911cc5026602e93f10c1a4bac1f28b8d1682384c0188e47008a395c939835505da005c04c843508d2398c2518d7f013e38dc6a0821928750266018805d0c1a4bac176801727e22e345a08e1312f239b40228e572296039c4b58287083a10e429589c3145206ec4f94045813232f404e8e77008a453c71240459c6e02bc022809d1cee1eb47368099197a11bc08787ab0d8e14ac6f281851c264abc723820d03b5043e04e8e77013232f4081c23d050502760578e63013a384c08187d1100a192c71b4103821e02747098099197a040c2368e6d086a02bc73185f7008a46642518de51afe2d3408a8126821f02747098099197a040c2368e6d086a02bc73185f7008a043c3fe90692332128c6f28d7f0dde049e71b8b9b1a81043e101809d1c26173c0818435015e431c731409d808a027474384eb05660c6c1fa8152813b040c21a80af1cc617dc04c8cbd08da39b404e8de523321f4440292190d5a38da04ec099197a02bc7318b8d00b6043c712822f164a184c04e410f813232f408180450252043c74385cb00b610d40578e630f16080c10a817d1c8d043e2758788815f026465e8a9b08c6040c73b4099837a39dc1498de50132398c0349024813301140de8e77051a384c9578e47171a00fc1498de516be389410980490f5a39b409a8b8b088e07ac6bf86ef1f1e350404c801b25c21d0ca6892ff0eaa1d4c27d87610d2a4494196832b024e043c05780b10762093c1bf41eb851a384c0de8e77171a011401f82931bca2d7c71287ad1cda111c9578e47042638dc0f5810725ce1e4a149c045037a39dc3d68e6d051a384c9578e4702b60a4c731852b0d8e209c712823111c60d461128e36852701140de8e77051a384c9578e470bc200fc230902525563e6420d80131c4a3a1c267821306ce0bd459a83f5029d0a360de8e77051a398c95581b8851b07c402281bd1cee1eb473684470096007c1468e250526379403c87550ea6407c83491990bfa3a0c04882a71c6e44bc5528e7c85270a347128045037a39dc3d68e6d003e01bc01f81292086019c7238017185602643aa876101221bbc71b8d41191a4ac20f8c21b1c6d07be9168090837b06f40dfc2291c6d06f6081843503e238da081c045007e3e6474385cb020606f40f781bf197a0d44709801f254e407c3ff829326ae39f43e58e8308b6431c731806b23710a4e1a88e13037a01147cc8e87020606fc65e801f254e407c3ff8785102e0bf426784e5052611747364351837e32f402292bb09ca39b422e891e837f07bc022803f00ba06fc709822f012506fe1a88e6d03de) (ReplayFast.packedGroup 6 0x165c260858b031206c47c685eb27720e448c844db807e3e649ab8bac89b3123c5d644d58dde06ca255c7d50955134e07491ac893b0fa489081ae84ef11741f3858b035e3e340b2855f200209dc222445d81d24ea2229c67b1f7613ac93744478aea1672222d00922b50ffe07483fe830f0f8c0c39200887b1cbc55e44398b262baa205d37f080b1294a4343ff81ca40240ce437f8e9a12aa1b2c501162d0d7e19487010dea0002149c40f05261b3487c957b0cb226848254351815252ca1a6c6cd0e2e196487c43398e62534a196c5950b0a16a2195c59726710c761db909c8637036c06c898083cb0cdc0f2431984de2c82171d121036d0acea4486e321e90576128838305da09ec0ae8fbe85330d9447442938b0e47647ce8135106a4c248f9428d8cce1712143c90906be2462141c065215d09de800921b014d09b65178a550da62982130c595037f50f40d9402d805a06fa12fc3e506da4e32123c37d04c2097c8cd8196825b0624096856e846319cc7f0422f8a0213f46f7421587163f0a0f8ce6109fa39aa0f7c0ed055d07ae6f78df309fa37c20f1c55526a9076e08a935c839b08bc5cf41cb8bca193c2e241c18e9607520dfc9f10bb63f920dec053225106e60208ba88333196491541878aa606ca0c2c21b19c505f61078cd0824f224c107821b1b05043e1ed8f92820b1ad4718410394565582080d39102023bbc1048d1e8203088c1058cdc81630f04a8c40af849e0a6204dcaf11c29024663f92c91d36085c7654079a12a15ba03acfed201d01ce35d864d0d7901162a290d6804f073487f4007849200cc1214001800e39dc0228e57089a38dc0008cbd008a395c0108027000e1cfc73b404f8c260a9c8614027804e389403a80071cee011472b918d1d06184c0278e7d0c9a01cc34c8079054e1a4203cc0071cee011472b8001197a008403a8d7f0f8e0402039c075000e18b473b404f809e39b40138e2500ea001c73b80451cae46347418613000232f401085cd0d5218a42fb8e6300d62d5408987c90eba01dc02384330a323792027c007008a0004039853108f9009e0008cbd008a395c01080071cee17345884001800239f471b80271c4a06147098033000e39dc2fc8075008a395c3568bf900f22fcc6a08e631afe045404f8ab904ee017c8608491166500060038e77004e38942fc8e3700ea011472b85cd0d5218a402787ff1afe3fbc02c86d51a82045404f905b000244fc84240279c6e01d403980071cee011472b8b8d00ba009c2f885f71cc6119c73686ad0162024473e868f1c2608bc61385ed1d0e3fe42e84091800e39dc71b86ad00ea011472b862d0ffe3fbc9078d4101222f0c7094091845e2d8a013ce37000e39dc356802700ea011472b80072a8239da013c075008a395c0038e770b9a38dc0138d41005a384c1178b631cfa1aa431487ff1fde00ac6dc92cb1d0e01cc20284d30cbe39b432484671d0607bc7314075812201d465e4091800e06fc73b4075800e39dc08280751cfa026c712805d01223a0c10180071cee2e345c785e9006654d471b81d7184e2aa413882270c32391c7318b2d068212a40fc82a31afd026e003809b1ced024671b8203000e39dc5c68b8f0452084410e8227197a38947098e4700662aa484940758406001c73b80451cae38dc1148211043a089c65e8e251c26391c03a8d4114ce203c6bf922d1d0501d61ff8e8700e6001c73b80451cae2e345c7827321263a0c2f984a11cc6119c0484073800e39dc03a8cbd037e01cc71b88050eb61ff434a80af1cc6011472b8075197a00840038e77020235fc90683271d06186424e8e24815f011472b8075197a001c5588e7680e7011472b80071cee1734863862b1cc6001c73b85f900e501d603a8103138d01d608180af1cc601d4712822f1c26001c73b80451cae56445ae87fe8207001c73b8103020b384c10e8e36820701d4712805d00660c72058c0071cee011472b802f006200cc6a08db91c26135455d40af80ea01ca04ec2ed270901d60038e7700ea026e1088e36812325fc73640759c6e01d47318079800e39dc2fc80451cae173460086ad0ffa2fe456e8d4080eb38dc03c80751afd01e60228e57000e2fcc73b40759c6e001c73b85f9008a395c2e6920d1d0620ec35180012475001e03a8e250506027403c8cbd0bc600cc9248e63000e39b423880930c86016430382e31afd001e03c8cbd013a492473181cb05ea2d0c12e8033013601d471280451cae024495783ff1b723a1c01584d90f7e1f0c3e290690ec61dac40884a30d8e35fc926811501fe3504058800722dd0246048853100f232f404e92491cc62d0c04d80751c4a011472b80af09f214ac40887cd0f9e3fbc3f381031b724b2c0948b4d1d0e02dc2eb84d308163502081c4d50a7902be0488079197a01d471292491cc618145a181cb077e026c0228e57015e36e426a91651bca040c19082e905ce05e2081c079197a02749248e6309423a0c8af8e8a815f01d47128079197a02749248e630c0a2d0c0e583bf0136011472b8b8f25963a1c26991651bca258c5d591cd18e1024603c8cbd2492398c02c80908137026c04ec079197a01d40818e24813710d404d8e130bc60274ac78e62813b011437b407980ea38940228e57013a391c03c843d08a6398c7368e37030a384c2f1928e80f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241e45d8913027a241a5c3c61120220aba5c2c47d0c1611d2593c299123128d651a89010f96213a51ac2c705922152222c2c7058623721cdc12507350f162ba94f284ef1cb475e40c188ba09dc0728b27088a40241c180c1200250f49a640bb87ce0f140c582510175221e44393ca8def0dac9ea466d877e31c22efc5990bbd0bbe12b8b1282bb0efc1288c8116e102ee05d86f70cda4da462192f8817709441f383c503123efc13d8c3501760bbc1cf82ab01e205723d3c7a71469267e0769439133d2da69de8faf1f292846040811a866b20e49918a10848f0f442d883a9106e0cd4123945c8b631edc2d8942a96c30b3ca7b426b837609aa5afc31d053a2d825aec08b02412d562cc94d887f70dbc1fd4b538d16513a5a0c67f27292c5641c8f8529162acc0ad928296270f9484e41ed83ea07b41ba4a698d1629a2588c0e701d6005a585c1e923c62b8a583c07d05dd2bce0f48ab293130ddc4c48e4892cf00bc0494677a952259a1e9d20b27d2196433b80e31f5a408405b80eb14090a5e1e9829695e30af4087429783ba0a5a576c7d1002d2bae1ef8ffc95d30f6c7f14add81ca55c2481c68112052b468089542957719b480e48db916a238409e88da94d318c435d49dd87b6232229cc539123d16b635a85ac85670f0c159486384122bca0e0c5e90381049e0938862910f277407f88868f57444c5344317862e1eaa057c2bd015d14ce29983f2863b0f7c18e426187ce098255cc3a523dd0d7e27c835e83b701640ed4099a8da0262509c3e514252ac61b786ea93bf3f1c12883e129b60ee44ef4a9f906254b23cdc2bd0f3506961e781a4946f30d46f449ed844228da4f1c029248d25961df89649147084445148f983122e822f5c3c70ce21c820ccc3a90331162e15c88f88363162c2cb81b1018217aa4eec9e3141e0b544ee49e385920aec4f6488785ba221c16889e2807b076401e803915411e1e017878695371b8c27a4a69a16a139a177c25105dd299e302915494c3150c88149c993923e42522c2231d5d28e67178e1f041e32d20f2c60303c928ae114820f1de128a6114821b1d95209e12881f5104e0d02268c4d11509289e1478e8e940f02244fac41308ed260e3438a2081b7036c06c8982938f271c32049f3a14a09e22f6cd851b32082c6c542ef83e60bbc7db839e85df0bbc0fa85ec93e3387c717820d1c7d277e5908278939353e483349c78846182429549c58aa644524e1c05d011926a633d8b151f75268623d84750bc241aa4c0c4c7156925fe2de85b92a9125e607c8c9092d71bec1ab494382a648a2458c6152999229e01a803109dd224e2ba857712c1223637c85c490bb131c42e409d82d2027242ec6f9163120ee484876d126520d6a5d827e9063399c70f82111c5d209e3858669186920863bd8f850eea3e2c3f8958082570634095481b8d7601cc34b44d189a22a5a40bcc890422321a40acea30cd1204e07d88cc90230ed441e958b1085203e239803508f520362aa8c68900f12d442f480382e64132400c6150c1211ea3c7c6e50f1d0b1616e82c505ae26a2013c02704f11ffe259895e8feb1634a8d47bb8e9e1eea3f7c2c518b11f5e2cc8ede8fab15cc4ab44558832033c24b4449819e071c5c3443b8892115421d8bde88ab397422a8cb28893392c727844919611f460c6942c8f9f131c33447038e062162140d3690b8a073c14047cd878a067a3e5c2dd058a2882143c287121905c60b88169002d1f265138a4b0da629123e3c3d10fe22c1c3fc47c3914e22c4369889a8f8319fc823467985ce0d6a334c6790cd217123d5c07d26151e5e1e883db140d0b8e1f482e28f1f105caba478ba02248347e9478780622a823c2c3a313bd1e0e1c693a121491dfe2cb83e91f1a06cc0b391208eef109423a476d8da624920c2c1851d351d9662182ae82ab004c00581548ec7310c35c476183ea2b423aec40f0a8e11d21bdc0d906f51d5e0f98fc487570eac15545dfaa3a177a0b1cb3d0b8900260b190df00111d4e1e88ae88ae313142b8474da3460ab23a1c3e526e51cfe9908a38832f0eb40cb47278b7a474238bcfc926c11c3620984968d071a0c087470789f63fa2382cfc9075d1bde385903a8ccb0ee43398b4504a21ae435e827b0d1608ec94845ad8cb2038c2ee83b9168a09442d68ded0cca08d430690510b8a1c2c1a046d587d2062c33983bf04a231249389021186a033c621920b13891a8e11f80948d1f0f042fe46858ce6461a330d20b1f4e05e232fc0f1164d193e20786bb0d163f72325cf8b26791926207854d2ab918d61499512869b0d3438a41a7834e0444576462daa3a1524717462b90724afa2fec5852606067c01b85f987ce098404f916c8bdb4da40ae45df8a9239ba2edc58115dd0eae09783aa8ba70de41ab45d187a20e9499182b90eed06662ba824b0332411a1d5c06702f10be617c83aa866b0f740c18f8510720cd43b745b585ce0dac58945b18afa1dcc4158c3728b910161ee83a307e21edc41c87271f0a10122d7c7310fad15c60a194548aa31dec41e8b1729161bcc0ad8d908a7b161c815841923e514ee31b86bc86d30da4a3c452589a63e32291c4c72231148634283d9106113561f1859709aa2b8226dc60909d2190226cc3c909b62c2c26c8aa089f702f4066801689d3177c2ee8bac8363) (ReplayFast.packedGroup 6 0x360471c85df035e041c50d83851371286e71c82ab05620d1c7e88fcf1b7a39245028e791cfe089c35489d69373103c0c58b931f4e0fa47c685530aba06bc5898257287a053427a8a1b1389041e1bb94fb1c9232fc112810710f92556120895491cf0ddc56d424180a20bd447386ce80a3166439d82f50d9e49a402841ef83920904836405185ea1b3c0c58599152601440f78b5f07d226e42c392112242053420c81b30aba2a6c3994873978e21ca4dcc87909f254742cc854905ea1b3c0f780f100a21c046ef862d0002141c72d882d1d5a28544188e1f1cd6399c19b89b883df47fc028c2f50d9e01440768a0a80a30edc43c84f905ea1b3c1f4859914163e040588a591efe1ccc5d283ab00a21b8ca44937d064a258c08f405185ea1b3c1f4887909f23dfc1d58ba51f02267ca3c8bdf156e16642a4951d0c5a413472d95291aee01440f7829f095239aa0f7ce6707d23e0407f83b707d60a140f78e1f10623f3c8aa81d50d520c948848e68863b0edc7d0831d17492b6e5d2949107570e4c1d5487990f224a243bc599096a21da55dcadb2ac2222a43cc2f50d9e3aac403487790f221da473c3b729090fee1db83fa8973239c25c884a956f03b41f4882d03de0aac7e88fcf0c22472252cc0ed07d2062c12883bf1daa032c810887e94371944a294a0d84a20efca0b49a99b5a128c7ac4955900e0bd43678eab0fd9036e06d92fa924f249c27c859d126618d446049278aea24ca036c17b00d923ce3be88d28fdb166439d87ec8d0b032c34247ed8fda177a44ed36f118100ae015954080470ed49cd87790b3a3fac0114821876a208212ac67326620954ac648198aea15cc52c46cf84961b3a3e3c38d07024cc440346cf818e234a32ec121023a016404945fb8d2e181c35e439b823a4ccc090424b8efa2412055c3cf075215d4223824b1032411c3f987c70cba3e2c2fd86cf156d008e026839b032900261d8956101560654011800890b30b4c47647d584e209bc24b40c7818e24123e0c5c129550ffe1278af082872e0457c811984724d4a063c0c71211030606083ff028606bc97e81188e97081c925930e8deb090c003950089ab13543f946498c6e449a26ac5870eea3e2c9ee8adb1f3a517409a80a90d9a196424c81dd8aca161c32484f4818f031c0ee84d511824dbc058895089ab077446083f510be4eb447d44018dea227214dc58f240213540d041dd818e077448c8af5052f12cc49741dd8802031c48c8687264621043ce874b1efe0f6c1f18f81076e23a448681dd052e23ec99880cb049a0a6c08e47838ad6508a3a5c3e3076e16646b34401818e100425a885527c6282a200c577096a0f6c3439323107a210c3ba8f8b0f6a21841da8715076a15dc200904710b214c4256829310ad1ce649393a510c118d62988634818f031c484470d819619ccaa28af8879b286c1af8a0c818f031c482430989662552140c58d0501095635e82550c0e1a5a140c6e32912130455a8ffa84a703a4269902b0e1907168158120821f059490840c7900e043c063819907d61f5a063c1992a9e031c3ea83cd0ce21d2caa783c3019616347dd8af9266249bc55d81c5246226a436d8309062612641c6825508360a042b28af70c6254743e041998ba223ea087c80711e624cc1f5859904a61ce406583bf079a16643399331038a125c918874b023a0484126838d0f06035407481b3025204c404991b128aa11bc91981990cfe239415f810e84a7201c47983eb0b32094c39c47c18f8248ca39cc7390d262b92129c3bf0ce64cc43a5838d04a644c2479c807016223cc607c5d1128923ce2bb83cd0ba223f499186871022411c47a8531095a0a4c47946258c4a1eda606c02f2181302e1e186e3293a1fb23eac5770fa930262838e64980f1664a89854d1cdd2e06065867317022be2601d449219d3006064811c902f205c10782291a952e9e2c78ba683630ffc0d841bf87ce06fa5ffcbfb1a092ff61c1920697f7112c22b84591a0d2fe6030902f02bd2fde0069464972f021c040801695c3157c0d9431f878e032c33d8fbf1f762be49988393071a094c937804115c22ea4929831f0242047495d808101f92b861e3933104a6032c33d8fbf0242047403f80fc95bb2b745704af783162bdc5cb825327712e5e09984d3036d1d2e0618fb0863f0f1c3719489063e1964071874a96f31c245bc8fa701d62e5a5c3cb87085d2fc607393b697db1f448154be5a05604e25edc3e708ba06bc5ed811c8a27144c3e84117a1a2492c08b4bdf9b7a410c0f74bdb82ca40aa5ebc08b02312f4e371944a97a309647ea4139892e126420c8483002d002609c8008979f19d43fa4b0b87ca2c2a2c8d15706b500f61e4859126e200f25e6c38b17970e4c1758a04962b1c0451f80008c5718ac58a464b8c9620f24eec3dd13b92f2637a890c978b160c39785a8916f0ed41d988b69787027c07e42b9849e0ae49d5458b9786162c48b4bc3858e0af44784bc1921e1bd44954bbf8a0a24a25dec36d2325207e1da881e977303646c0436386c62432475c8eb06c6243a5dbc2cb10952e2e5c5842a976b18341574bb3878231440a0900103412ebe397932c9027204c42a4ba181f6234a5cfc6a51ce52656217832713292e6e1bc8b1306ed2e3e4948b8d86be24325c5c567170d279e7768a7313cd)) (q (ReplayFast.packedGroup 6 0x28e41028b431c150c262cc82f50d9e1cec380926900022e3431689d113f60b3c39f41cd8b322a4c39d87330ca20bd43678f7f24d200642cc83090a9e191471786611cce19dc114821d196a073470543098ca2282c17a86cf24d202c400c83f31b7a510c15780d50e220c2422843f394160bd436786511efe49a41f083b700320fcc5f8851307260ba4597931b172e108c07589f521fd144e17a86cf0032282c32883f3134a163405887110a2617149da85230de61cb406a932a8e5b047c97582ae8a270fcc38884230a26021c04093e7073e1cb414e811d01521d8c184c5770ae60c223b1c59d0fe61dd42598a010e7355844af472d855e186c370c0d50de64caa289c423023e048423d84770dc203ac81584870a26186a388c4b3131d1b860fb811f13ea0a749f3839e87e719fc36e8677139a0fcc3f8883926fe105236ec2a7053e4bc408f4677a0ce4bdc7c84661939a0fcc3f888390c561052328c5b90b762f3a2ffcf7b0d19177ea25831528c114ee83d95028a070b6c1668a0089733bd4673822b1e15127611288e888a30f749cd44158cee25ba206d31b055e07dc8e4440785b20b3c47843fb9696139419143aba94e1fca1afceed13ce29cc5388450869f40548c7431d88863d520d7c1af03664304918430fa46200ec4e2424183b6520a0f7c1ef145230120f7cf1d148a33d20e4c033131506b69ec8a2b261a3c72087c2af0556181c8e4402d811a53e49714019803221e427c82f50d9e00b460385df035a043c207858707d2014436e84c3215613d40a6849d224250f41a79122835b13e438090ab00a10436a398d9c80a329a49e2853b0ec500b6016859900a23dfc0834051805a1664028810798161cda028c02d18da161c00c82f50d9e1b5443c84f907d2062c39692690e02000408380ed01de03c4028810d2a26000c5c5809516f6396c28385031bbe06b418e89b7053a11fc51c8b050f5d043620793af286254bc8fa405185ea1b3c01680190e5a49a41f4810701da31b436a887909f216642a68051286253ec570904a80a3006443c84f90b32153429882f50d9e00b4396926907d2041c07880ef01da31b436a818b00a243048908ed3230e412c908956d0d6a15ac18e859d053a1fc47c8883910e50146016887909f216642a6840f003214c417a86cf0e5a49a41f4810701da2e940d989c50d6a11dc4168f9100a1041e43c84f90e020004636858705ea1b3c00c86d507d23e340d7855d0abe2e94083811f00b6258c049840f28aa3f0427a85310cb21b340868acd0b3a15d41af894e821b1fcc7c587111781041e27c8ff7174a31b4a7d80d3190a217a028cb050b3a1fc441c84b510e500b617a86cf00a203bc00c83e9005a041c0f4836b0dee50f40f793a7000d041e0168f7f0b3221e427c862d00a254742a480190e6e2df417a86cf01da1b540c583c30cde50740838b131cd20c4c14e8e0b1c3e099410284b510dd00b62cc82f50d9e0064016810d0e6e05fe1e1866f283a163437086db1886269435b86332a35043601682f50d9e0144076887909f254742cc854900320ddc39b8107878619bca0e858d0dc21b6c62186b7134a546c306863113e221da016c59910f213e431682f50d9e014407890ed01da547400c86d50e5a25642ce87f30eea3e2c25a8865005a517461b888880a321e427c951d0b32152417a86cf07d2041c02881af023e35dc25284a300b639ac7568e5a820f0bd436791e723be163c1e0887909f254742cc854900321a641f4818b050a06bc599862d287a010c033805b07561c041578e1f14721dc484480010c061fec34586b10fea1cda028c2f50d9e006436a887909f20fa42cc8f8d035e154c2af80510e6e0f0ca0e86e10db6310c15882af23922d4c0fa88e680a31664a8e854905ea1b3c9348f7f0e5a53ec3b8951d12b216743f98f8b0eea219455d80a909321964a2e802d8e72222a00cc05100320434083820310f213e417a86cf180e177c21a840f099e484472c9121005a072470a410785ea1b3c028801907f6043407880ef01da080c43c84f907d2062c0d681070fda301c2ef8b93086a103c26785870cc239640168e1520ca07248908f8f026220fc27a848128a6125a086c10705ea1b3c028801907f6080c43c84f90fda301c2ef817f2a5604320bfca1303d2468c157410d886a0bd436783e91f1a157c5c98e39035e13e45d28ff707562dc4069840f2072350c72c865128a250ec70a40198032041e028887909f231b42ef401980a221e427c82f50d9e041c07780f1180e177c21a84cf021a379c20a92111cb2448400c814d1b76049409f876b0f8a101a0bccb9305ea0c3c5cd8313053a3854713820500590436028887909f2090417a86cf020e03b42ef84cf180e10d471c8b9301e203bc1f4818b0cc2103c72c8179097250f40a68dbb021a3924187830b068e3a2470a8e27040a05fa086c40d1c2a41940198d43197e0434112887c89730ddca7d8e49197e089425c417983162e4c07883e90cc2133c07780ed050a05e41948c71287a0a8414e80191d0a389c20385ff0f7e1a540f381e100ae272450a8e6482f30ddca138178820f0bd436783e9035e041c120805110f213e417a86cf180e177c52e855f07d2103c8258bdb138a047c5b18377133e258c836410792aa0904028887909f20bd436783e9180e) (ReplayFast.packedGroup 6 0x16c08f428985ee0a2229cd4d514ad12fe1d687f3192a1fe206fc6ad1cf1037625380df01ba1ec43a385050d8212fa29bc6730bf65632144c3db051114ce2dc85bb217913763398af909ba032c93843b38af20eca0cac57d03291456101874a8273161c09c45138b0e2f92279c3e5271513c634c8a34882b002c20a44dd9702542a24ec6af0b59126e29c892c88a3030c506429b87760a6a20ac00f0a791036808906688172cd45d8937521a2126a1f9c3ad07e50fee0dd86231c190fce2b9813d07550fb61f68d4f04ce35221f6cec714ea3c4a1d5c3ab0b390f562f286e887a706ec43e430f861e20aa1e2cb510a650ede1e8871e87671b4c1d7907309b90e9636087670fc90d961878772839b073463d430f9f0a20e420540238a6e008a184cf8510720d94a4542ef8c2a463a159c6870d02225a140c5b90c9109fe5e3874f0f09091e9b6882a8403472432b41af83660c3c0d7414d814e05320fbc56d0f05077632c80e3156907367c38b0e832b0ed43ba8f8b25b206520c9cb1729162acc3798ad082ff0b5c168899c82c3137c55a414baa7a190a081c18f05dd02ae27183fa80330b4c16788748013002417a86cf100e166400c8b7906d21cdc1b492c11d3d00664038009077e0bd436782512662040c05585990e7a002417a86cf100e0efc12880cb00323ecc13f865906ee38e4724891911d60fb41e288371219040e00482f50d9e201c1288afa8157002417a86cf100e0efc12893310012201c17a86cf16aa51e41f083bf04a21c241e9401985ea1b3c00c800926760efc12880cb29b63ecc13c807d16262622026cbc91251008e0c1859d0fe23e141ee904715ce521ca458505094e1eba004c0090a62040c2cc8023009a31b4055951312660a4c46040ab820600242988023029631b448c95390155052e2cc81030046013400485310032234c49988fb0aea0ecc055951312520d340b08f8b0aa22432055c599009a24cc2ba801911a6161c26080ab1f16207c38a88c10d9a052c27840ab907a1dec2054023801202ac48c810311f6008c40c801911a614e417a86cf0b32201c39b8925126605fc4608e39048e2044410814515e624320bfc0a7248203248de80eb142102ae081800900460064469880726de249449988c11042204420540238a720bd436783c3283a19bc32886db188626949fb93b48013064c2cc81030012013426782f518da224c1ee893300462302026d3e3181500260bf800900322064469818307ba411c57387792736129c5df87ae801313e40bf801911a6002448c8925126602ac47d400980124dbc403400982fe224c00c82f50d9e234c2ce87f30eea1fc441c8f8507c213e4a459487162e056c02686f31b2200241ea88c1076223ea004c8b912160024477417f82060f0ca0e82f50d9e1b6c3288c43134a4ed4337859902fe1adc318860d0a9e23a41f98e2e83270064469417987ca07cc33c417383ea19e2083cab9118d040e08184ad09662472081c103141602c417a86cf003238e49bc810711a623ec48c8145074a0f3c045859b023e048406a80a909662b2c45f414591f6246416588e8820f040c71c8a0b086a39bc083808b08e2119c2368e791cca396435685f718de38542d9811509463602083c2f50d9e282c053814d0026040c21a80ff00320a1465f811f020e05141f281e914261bdc1b58e27200605a485b8e491cca36ec302801d209d051673780190b3205142a481772421051665f8e6f1c7210d417a86cf09f2051423584651cb2399401084a104023a141538e26828b38e473c86ad125d041e17a86cf1416047c0908103197e39bc053814d001e4de471c8435172202c407f859902e6041c2a484cf0b0e103c26281451cb236ec27a86e502f20754724875f1c29041e0548e6f013a04d40838e7908ca36f473284a11d09041e11486ad020e24fa0b9c377093a3922083c5772746064a081c5990612166439d810305ea1b3c50580a7003216640b9817724220534a89810682e70bd43678a0b28f249a41f081030b322a4c26081730bbe14c447486450f1e19dc7f6873329120a04a2d830510f60a7408f40a784ae039c24180b9014d05365cb811f024203ac815410782ee484454981070e661c041db83e124d251e4a4486df2156196433385c501c607740a6830504ae005c0e681f70c0e19dc5c689d083bb1b8c0bb921103ba0acc825854d09e638bc5c68d3d169627ec1318e0a85675224159902b01d62f2a0b9c2f50d9e16640b992690e7505ce17a86cf0b322a4c0818a0b183200640838733076e0f84a3c94890dbe2f4c32c864501c605cc9088281029a0c1412b801701d6047c43d8677081a16742bb893c881b1fc47c2883915661052140cbd30dc6161c2db8ffb08322d2ca8b812127da024a0b9d4890cb2038c5e9817321e60a0480680eb023d0a0637184c1050214548bd41cd81d61032081c5990612282c05881cd0a7223eca8e801911a614c42cc8a9305ea1b3c39d8733076e0f8493486510c561dcc0818fed28861b74407847b08e62fc402e8ac31f420a7408e80a90b3612cc39c410385ea1b3c2cc873b24d2006446985312a3a18ac3b988e907c20edc39988fb0a7219dc6de89c7055a0abc0b98803072603540ea8f83064a22fc38c8577020507362cc81cd06133dfc39d41cd839a0c221f9ce1f1062))) (q (q (ReplayFast.packedGroup 6 0x265c26d800907ea47fc06a936f096e12b41ff84c089b70fd40b591ff07c606cc2a98fe7013e061c01b936f132e0eec32f9121299e520409582ed02820a741ad90d129de152439984db0ab22394660845501ba0b540cb416b82ca05ac38343a5932e0e922acce93033104ae1f183bb031204aca0881b3025e3e3c1cf8559240104ae1f183bb0aa6158409592008ae70ee492745718bc2179c35e455197b21d648a0454f90d643c22a6c6ab0d4a1ab47b8453f9d2a083c664453d8196125c95d95728a6f032c33984968a0b11bc83744eb889e13aa119c233138505ce1f286fb02e500260048fa284db002413644eb8012518a260c009112912ee00488aa896b002429f44b3801212ea256c0091109129e00489fc8937002450e44558012297a229c06900b611da20ac05920bd088e20a821d04462a1220aca9704362fd2073c0e702e2468a1fdc153013a152a1f9c3d110390fc62a28ac887df310c1ebd1c905610f3e2ca916d1862208a1e3c2c3057e227a1dbc93f12de44ac4ec43ab8bc629aa0e3c673038d0e960048b14874700244ae4365951609941338d4483030f440c0857d0b623e1441c948b290e2c5c9bf8505094e1ec21a8c0651d590d363638f4500010cd62c08cda861f103c7e0871909d90c261e783f10f6e3e1463d42f997fe2fec22d844f1e950b96085811319310a5e3828b1685271abc41a41b194c6276c52883fb1405069e2bc82d110d1066600489d4832f00244ff4193801228ba0c1c33510550576004892c8277002450f4137801228fa076c00914a9037600488ac804f4054193402384a20efc013815c801300240118908818f032c118402381ba201c17c802301da14c41498587018e15dc31a84c1103e20f43bd8193095a3aac46740ed85f2008ca6a8924804724cc01193e3052d008e48c83d10746201c2c680ed01ba0a1c4e787b70f7220e43ba93670276008c33782f9030215dc9a5886d295e02a409b849908fe12b41d287b0827703b4143830e81db04ec17c857701da031c06e8531052e008c4948c7311a60d940cb9569015204d408e8415013a2c4209dc0ed01ba06c40a980c70b32547424d809d029903b617c80dd018e2464076885f0ea6066447d40ed90be54740d393b311a5037609d85770b3a1fc41d6818101ba03b440380c703060f5c17290470ede19fc1268ecd11a5060e4658eab171d04ee06e8309100d037617c81830aee0eb41f983ab0b3a04ec09b80dd0fe103b640380c705f206042bb859d0fe21fcc3ba94af2ad204ec09b80dd01da234a06ec8391f0a521ca45937f01ba2c5a18fc0cb1fc10c260d880c711660c2475588bc861f16649524199878e16247dd87d70dbe1b64621819885f306c4460428981f623520d8c4b50362217c0048909018e153418488d312520a2427584ad123d0a264998925061e0eba0d8d38710bd066633885eb04a25394a5040c7818e24120a1d01b0d6d031e25a824b018e06c40cc84b305120bd418f8143069a0f6c460932305f223ea1a6c1990496031c0d884b305120c2417a831f15ea050c461892b11fa060499193b3107a2ba4487431f8496031c0d8819909660a24991883d10861dd43da831f0aee1ffa18fc24b018e167429887ff032e55a40548135082a52cc56e951285130f6cab688470d0e4c8c25683ad208e20f442b8a0b0a623e2c1a693e310c1066625a81b10496031c1a8819909660a2418f83ef181d0c7e12580c70e1e0edc2cc80cb0ce640e424087370a6d0a261f788468333092c06381b106a212cc42f88c10aee0a242ce8199063e1a143e38453095a2482229c0cb0ce640e42b2845524621a142298afb2a260e4c57b431f8fae0c7a259c53d0496031c99184b3107914f60d888c087df1a1c5c4435187b60bd445d8687264615dc823883d095a14c43ba89112ad2065c09a8351120d0a260c083a307b61fc43f987f90eea1d44ab483f105120fba0d8c4b50a9e14f412580c7100e0c241fa81b101824c8c2e8883d169223d20d8c915264606c441e8b49122514f629e854fa6de217a29ec807270e0fd448d85d111f903060d880c08497092c46944eb8192412c24194610a86103c2b88b970eee402226ad3c5093112fe02d81748967535c492444986ea025a223d3b121e1101609e88e087db0e0caaf4255877209521e2c67b24dd0ede3ff83d1171252c49918902863f12cc498430980460a5a076c0ed17b50306a8c8381033a032406040238612008c9b793e3063e0f141db42f9830220f441c82f8876f13e42cc88c1124a1354493431f80464f8c499430980122422011c0090046242213fd4e709b900f629e88cc804724642a7844909f216641d1803d0e6e09fc25f890d1266234c5818575076e0c2420288fb0fe20b2c011844711d2247c298863d0c9d00f6224800909f21664337831f11f615440648b75175a00f4550903d09d654741f6455188920c7c47d866f0a9e23045c68577074613e446983090ee61fc4a5795610b3a249405491872a25153e482844911e512fe27c88c107a224cc25f8927076d15360768c00889313e422480ed17b62e3a224c449120a23ec2e889188893002427c80cb0ce6112408e923115ae134c0d98165171d050e0658673028649421dbc2f50b321baca8e85490eda3dba184c3091f2e0d741db453d8efa240217bc0e923fe) (ReplayFast.packedGroup 6 0x1604073950b008a19140d8431f86aa0ce408b86f3063e20f458b431f82ba3e2c7d4945d0cb243640a083af063e27e21aac33926de057498b81170de624dc148c29107c205749c1931713223ea4a2e897b0cb20c7a19cc15d26de05041f09383262e045c3798f7f21b21bac14b836d02a60d5419c873103330664869435594c614e44af4297812e464c992898f052e295a19dc7c122d50a7e58b94a7107909061558bd1055d06461f0815d07f20e147e3869901ce4dbc9c181170322468c15681f522d61bf42de87270c82153478d86a11e4906461f0815d07f20e142d68581014e050408b86f31efe164c86c804526c60fec00b902b02420474120865905221c4a073c15d0b02045c1f081e906da530c9b29151070a2b8c9b980e723463f3c003804523f105067bf814126de252a0a0c15d262e3dfc0a08984830b045c1a4836d02ba3dfc1f083390e6206440cc90d9030a16ac307809b0dfa11c42de92028283045c3798f7f02ba0f849c1829f06920cec58b883d1f164cac06a82ab070a05045188fa914650cee7bf833b04a227aa19dc117053e0d241f086e105550a7e0ae83e127064c5c08b86f31efe3f1c8c98a31053e27ac51886f3162e460c519429f930e25dc7d48291905620e4391426b8d363812110cb3b0796083c53e411782ba0f849c181171265037e06f8e3883db3c5c34e8f1883230f840f641179efe045c1b6889d032215f41da826b262e234c1108c6484d70f8433f8681125e07b60a087310d720e142d586bb0bba0ab42a381ed0c850886474890921b224a432c829b063e247c5c5840b11f6107c0dd865b04423b0a12fc58302b906160d6930702fb06149f2820502f9065e4e686d31365064612f8f7f0e1e045c44e819102a60db41f2815d267616041b083fd0b56066425387e10aba0e142a58197029a0cec1568dbd1f9e3f5c249846d03de23a212fc89d04be3dfc0c994d501d9097e44e81d18e623dfc1f581d1124a4c5c46989090e2e0eba0e8ca3107b6295a0ccc1d121a200cc090419780a2151c3758b18822f0f941488117012e42841c1838506aa3b3498d815b01aa065c1d1873112be066449b4197832e025c0ae82218e6224ba0cbc197022e42841c2931b01aa0f941c1835502b63b341de83a11f8e097c110819912f6196c7d4882b106620e43cc934306fa09ac4b84221833226420cbcf7f022e42841c28ecd130a3dfc04b81970e6228c408b90a1070a4c6c06a83e507060d540ad819983524d820cbcf7f0325045e04b829f0b5a0f941488f7f21420e0c1de83b906a60d540f481f5054e045c05382210332135c0c9819716c2115226bc1170d66047c08e802f02e2101634d862e8443045c3988581023e047401781711806024c3178fd120263f3c6de816b05361ba42368221133a26cc4ed89d71282196c20242218442166c2db86ab0d4e3c4478d84d71b8516de51881bb140108862db82211d4e089c76442218442086478b45b79df23cec10e8eb48b631a6c70691fb1c0916b61f29348853f0a7c8e64405880a2a222c8c3e50b21167690787b30965166e4fc81bb1459166637581530e061f0c6e44185830a3b72146c675051909ae167826a8b1b19045c286448b1316247a186a71e79162634e86a11e75161e32984988af315dc2208d168aef0c7422b843f1a210c7622d8459063915d623391ea8ac7155492f456192d21df44d1455b8cf2174a2acc32505ce0dda2abd0d9008a106a117c22f1e651526235864489b743f47dd44c189fa13fc6ff44bba50e559c23d44ad89a647b2253c5572409126e2ab91f0889316048f0936287ff160c38e43dba9aa11549928a4887773c8c3538f1c848f091c7d4424d93a61122057cb4f01ca03a406a950507c60edc0c583bb0b0228f405780cb07720fe40908b97010e022c2368165092a0dd42b58fa1049a1a0c16188e8815f2f84420879d015e23ea1ddcb4f01d203544dd800907c60edc2578a5112a62f841ed879b107a27dc7c580cb0772517409083f90cb24c44ab943b7a62e24121d2c5930e620d821b4c1871fb90a6e7e0855f0de109ee84a82778da215ba0c3c5b9288905ae80985fe8257061c09594db02d504ae09581870e8206340c4818f002e54c4031805900ca010c071865907320e1c13d8203050a0fac7e3823b16d629dc5b38b7718ba044c5334187831a061a095c18d0256061e075902b02ad04ae1c383e107f2038c32c8399031a0e1c06a83e102d6536c13d80cf03b61fdc7db8adf00c2018c032812b06d2073c3fb80a901c619640c3827705361af43988f9103310a6e07186590ab60e1c3908189031631747c883b684ef158c2b4906b0c0e4a6c62185270e0244620c3c0e30cb215b42ad84928257536c06780e30cb20e641c3827b031a06242b48285297a494c0eb814f025630b42e388db01c62c6c58f8b3114de1aa4404889082d7038c32c90ba82574f6c095800b1f6d0506398931c8277055c7db8399070e038c32c827b28d104ae9ed94b70177511c54a8a7f04222a0a01bc7871385002614d83a526de0f8c4cb83bb02d647fc0c381b30aa63f9c01b809f001209dc09d80bb0cbe4484a67948102560504868829d04da1bac53c8198827705ac1f181b30aa63f9c068899726de03740cb93ad027500269b7899707ea136c004849b094e4eb425d400982d6)) (q (ReplayFast.packedGroup 6 0x15bc3e883ef098e2c444578669051a2cd40d1884710c2214c123884c82d3058c15a822d00fa0104a3690110c3217bc7ff81690a7214a424291950a36158c2cb8c570ade1f3c0ec45638a5203e424782b516ba4042294c5ef056a40440b181690a72117c30c918f1ffe18642b181e32462126429484811119158e035809f155e03f229cc581091a14e20b4cfff0c32158c0b4918e8ac70104a36816300fa404415a861900d6005c04f856323760c348c745638b0214e65ae80dc899751b403580171622029406e85430add058e30c829502c63b4a0d1c3c1062e068a0b1c0ff008251b430c806b0bde01f429c809f002e158c83281632276412421941638992132c1a881628ac714e4246806b013e03445998b348aab1a843538f1e8a8718640358593086514e630c829519210b961728e2889b70b5c16d82c1141d135e042807f002d0f364be83cc8923016c97e917702e911f658882ae88f71a7c48f4477801e004c04943559e7a1a9477b4287850e1ab41aa40b7816e27ca1e2d35302ba305c26d83c488eb4ec4217426d88de09b220fc681130510062c682e2816b11d405a891e87971864306837c875b0eb448f43bd802a004c07e40c38186408c5fb42f982ba1cbc2d542e385f211f448f42778d5a09da150ccef04123b6214dce3d094635c2143cb9f1c6109de3508efa84db08f432241d18bce41c20d7c82d231e0aaa0a1c41f123d04de8dc814281db03b421640eb8e6203aa078c401115103be1de8efc800f001c015c59502b9001e015800709121244339829707d23e340d989b7026e1bbc532402b800e122424883cb123e062c2cb802b0c62108c078402b8cd600ac9e2400782ba03bc00383cb123e1f7c07640ef81de03343bf40ef800e0f2c48f80ef0c7a108c212829702ba16042a288a5035e1e8c2498483002e034c9dc89990daa07444a186fe835f0f2c48f85450b02062c136847d144a121c28d40ef8796247c0038425052e4d7407781af02ba09b62118597031616042a28999114a11f41718411090e147413b41af8796247c0038465035d09262ed815c835f165c0c2d36302b903be003859707d2543a076cead27ee10ca003c0ed000e0f2c48f829707d2092413681af06c605742ca858122da0a6c8658701036603bc89081db0dde0a1c06986d50b321bac0008e450f4e061416b8e28850f0fa40d981310796247c0c588f9033e1bac1c494df136e44ec240837d0c6218dc2e241af852e0fa40048fc7035d09b60768007052e0fa41bb837500121b540d7c137035d0926076829707d203340678ba5035d03b61e5891f01da1dfc2098475036f15140ae40f18796247c07689f50efd03b6017877e800f0f2c48f863d000e281c3bf402b8da244b2003c15d135e0f2c48f80ed02ba160457785950d3218f435b870104060a1407880ef054e0a840038243049201f40db828704da38f43008a3d08da266c71d8db700563902136ce7d1dfa3cfc77085c92b323cca0dbc3e90daa54340db40ed88ee0f2c48f863d0d6e1a2c34486bd01da0dcc36a87f5148e165447c81b7852e0fa409b81b7054e30348328244826f3fdc5d280d281db1c042ed800927c60dbc558813702a609b40768dd488ef0f2c48f863d081e11cc21dc54702b9102e345863327850fe656983f91a8e09946ab43f984c6099c75f43ef93024f121edca3d02b90f2e14b84b110bd0ef60888d54876b2d3c0ae43af87d245b40ae436391d20d8c48c43ada72e33dc2218f2882b30f0c0ac419988f6066448f43a38ae2106a1d0c0691d590e0e631907f06fb11dc21d891e86bf0d7c48f43558d4238d219fc6730d79064e2aa957881db0e8c0c9813d01d90cee6b184a31bdd0ce63dd932286571ab47b9431f8b46057218ec56302b90a7e2c9815c852f4c5c0ae4291811a025402f847284b32d4c1f741d18b2e150c530944b11620caa0b6ca3114c61b4c52b40e98b2e03a40b641b18726513208cc3b904a23f1c0d880cb023209e20d8cfc701ce0dd406589de833315dc18e85791a1d065e9908a408323039c86c8b8e830b065c4ed40eb87c20ff41c1931701ce03ac1269347030a16041b087e1094e15740bb8495026640aa0c2c3e107fa039c126934701d60e0c98b8185014e16041b080170fc21574a99418581ce0f841268085022f00ec09040eb87c23ff44e9815301ce169c5c740e782ba0f849c18933022e039c0a0889d0de606140758290828316f4ad740eb81ce061434c819907c2045c0ae819103620fe41a4874d04a24e0c12c867d067e0d2c44e857d02820eb4379824101d6144c2628133026a0a7a0d8c69903323dfc08b83e102ba4e0c19d8141070a0ee43a681f506921bf42de87270c82074c8d1854d0b1206c417e8f1b0d4e3c820ccc11707c207a49b283850e9906460c286991efe045c1f0815d2706039c0a081991f8e0fe41c2874d03ea1bf42de87270c82074c8d1854d0b1206c417e819083633aa47524199830a1a6444e80e702ba045c1f083490e9a0e140e883fc830b050444e8f7f022e0f840ae938301ce0cec9b793170de6061414b836d03a2054c99d8198830b24bc0ae8bbd2326061447440e7a6de05040ae83e12706045c379835501ce258458b883d1f160ebc86c895681cf0d5419c83e1022e0c7c0738fc706924b7a073c699028205741f093831efe) (q (ReplayFast.packedGroup 6 0x158e25284a11ae915662ac837888ab1154680843f05763cd489a8f40887b10f4658844d196d10f615d843c8a431484227844d19f5144e2898cae8a4333dc15d8f2a8a27113c71d44559a02113c796443d889e393a1fec58517650f7e801882d06a50dd66968f75087e55ac7b1436da64e473c9808fc4859f0b3c1aa843f1a190b3e68a844f1e9101d62c98fed00ea2bfa164c2530b2a4d8c1f3845d0366152c0b2851284a716541f3916d0366059412942bd85763db215bce5906aa39920b9c17301f909ee72c844d1cf1091e2b18f01089e33a2117c2c90a4106ee0dd8e4f06aa39720ddc44d086e392a0d1d52327c1031e241839a812f025c9f181a3018e24ca0d1c15d012e176c46940c782ba068c46089290afa057404b8731018e2fbc9bc822e818f06ec06389088377057404b8731232606ec42f8375298e0f7c3bd94d30eea4e6447d41bb82ba025c5de8b8e818f057404b873101d6031c0dd8bbd045f241454e890c837723a40ae80970e62129c27580eb11f606ec70182b7120908863398731019648c41b040978442057449781a30d02025c9bf883d10823e2c3ce82bd045e24cc7d488c0845f1154482409782ba025ca8288d28443057404b9505125e068c2c08221045e22cc463843d0232032c46a89dd07364d0c32591ba845f24bc0ae82210d02025ca8281a30b024dfc41e8f8b045e22f447b843d0232032c495839b28ba19648dd422f82ba08844978681012e54142c0822f11f60ee408c80cb023a0e6c09080d517ee0ef400880a523764ddc05b833526ae022c99f8f7f121908be0ae8221125e025ca82819111f6032c08e839b014a412c22b422190be057404b9505174224ba057c2211432278204bc92f059e025c12380af01962fe408e4097859e24bc2c5815d012e1cbc1b683df04f62fe434983fd0abe167c123952b023e0474117921708de07b2117c187091e08ba1fec2cf125e162c0ae80970e5e0db41ef827b17f21a4c34085810b4a091c08f811d097e11c40c6813103da12242b7882f18d509ee2c0818b015e165485686f10e8a471c24c90530e4e061c13d436d82ee3fdc1f180af0b2a402a167c92f059e02bc12342cf925e05dc0738246812f24bc2db817707be1744073809707fa2fe43498681068e0db41dc8f27144e236416788fa8ba3091c49745b7936205722c5c457125d1416240888286571b0c37642dd8d560caa0b4c58b02d22402144cabd0a0a4cec497868110260b74144886085bb0ea416e8f7d10910b769bf88450ea2506c16e885e8a0b03e406d86930a0a35ea278c4f1115e1f2c48b4107820e23322d6c38122a5168e71784fd1c590b3608986ab078d05fe0bf89c1059a27ba2cec10b0b3716742cd85010a0e36822cdcacf1ac916661b183770b32166a2cecda51b5613fc6b4459b82260d8c6574599821634e40ed8d708b2f0d8c71e843f195d163635982ae8b130944a74867b24e10fce49a83f312e5160e65b8437196515e607f8978813f029404f8ff28aef0d546b940d384ae094406945038d921bf2162c0ff058a0b0216ac16d05ba1f22168c503133a0b5416889be8ac7110c1868ce48aaf0f3c2218ce68aab474c210454d8b26409a0c9c19315fd03de07c80f700c2541229cc1bd066e458229ac00b083514a621b8e5a8a43393c1868e668a3747ac2b3811e845f48747ee41eb83d608bc79785071e7108be27f822e88a30b9c1df94db04a2114493883e5038209e2282c681125d0a4614882e289d72d2c90b8b631fe50a3642e828c89b7118c93044b581b64852164c44d04ee3932160c4b5059221d4160888e8593136c16489a2896b26fc26d88ae8967050490144359dca3c0c1028eb680ef10d403b44af886a18a222dc4350969116621a84b2881310d42044421886a108203dc43500f501c6038891e88af12bc48f444f889e247a226c44d123d110e22c891e888314d448f443f8886247a21bc441123d0f3e21f891e86ab10dc48f42bb88b6247a13bc457123d093e15d824e84ab09dc1aa40c3818653f20d7d015035d05260a483ce818f031c12a44cb889a16721e3c02109d50b0616083c6857b0af429044c1822a30321d5c60d075512de865815c89634d140ae415982b20572245c5e10a0902be057815c87ff0ffc0ae43b7876e057222acbaf02b9112e12f955a88730f94583439f85960afc476434d8b0a45740188f9e862f47acab582e2861b112c48f42c785b20b4c1638992835306a49bf42e18bc6441a15dc4c11bf6141c7b542b5869a2c22145c2650baa0a2c17087a10f3e202c34a86d6852b09441dc83e1073d093e6fb8f550a023d720d1d3050192091c12781a3260a03240048585109222bc2d78439109e2a74494424f849e09d6258891e849f068c1948585008a2e3a0d1c1a3260a0324123c4b710bd068e49783f5260a032400485850b5e10e406d8929034623bc47f8853049e0aec5e4872883471cc457541698b1621620b1c6b703da22ba06ec85d0df21b149ce848302e1026604c81630c320a54123811f01b90266020809902d20a9c0d186b703da1154123c5ef008201ac30c822d086507b62a6855503d908b62c08556834718648c7848b091e0ad40b481e9053a0a8c0b1807d008251b42f78619061a068c2ae84cb045a076413a8814845b0ba418b93848347122c242804100fa) (ReplayFast.packedGroup 6 0xc34725409b813624ba06fc3cf04ee397204dc02108ad01ae32c80e3013606b4019933f05ce0702010c15d07e224a40ae8021050e1a6403580df0b562a8c8a283b7000213f471786ad1ccd037e01080df02ba1a640108287029a0fc409683b700d619fc8a280010a0e49ac469414d852e1a4a035c15d07e201ac5c7412d8aea039e1a8811e80d70574073802108120fc404b825301be01ac0b4812c81cf0574010840907e2025c3118a6d0116032c169406b82ba008414383f1029a004c75682ed07ca025c62e806b0b021a642cf91a306b60d4c09890330ade039c0458b5d090e0df2073c3791f4e0b4a035c15d0042160434c806b0a8a20b407382dd0b3e0a1c62e8613234600041db84e104a624a428383bb00ce05d409893c10d1913860108699292e0a1a1ddc4e11bc10ede72e86ad1c590b7601080de81cf0084073416b85ba0eea073c2870c264b9408f952b25d501ae010828702ba160434c861302d601ac0458081286e021c89e80a7002e063407386130042104459283b7283e55cc1698408876f1a647e8406b82ba00842c0869905c6066420984110a861864416806b28da2ca41db85472226131c06e82a722762f5ca1b454782ba160427385c50ca6123424c43b782ba20b42a180210b0207b4247848502361f4458883b6881338cc3538e30820f4ca4469402182ba160434c84090c0e0084065868d2026161a010c15d0a8e0354204867f00420edc14b9329020e0fc404b45478812008434c811f08de17f20ffc2af0196401c5eb8a1107ca07fa222d18f105a0aba204c15d00420edc1f8814d00261f8c0ae802107e2025c1db8297088a032c08386811cc2101e25193288043057401093630b2655ac34084071cd60f3c730440782ba008400485aa80f7182c8088327055d008622b815d0c6a03fc238854708d6151404b8445019618ac20386990d4a1aac7298cbb1cf63a14010807b22121d547408fef0bae1022315c62b1c6918e679384a11e1d18d634c86070fd617f2169c40711ae0b4c46e462d81fe380c7158cad10c6385a315c4650c531284716416182c24d5a311c15d0242047c0cc936305c601942c9848f1d5a07b2307cce719a6015c30281e68bfb05742c0860702d511160ae812108e211bc22443b78d021a643498e350bfa05a4090811d088a03541db932911911116222808b08ad17f60ae8581012e011422b41698d32032c0b445f9963a05722f9c17f109a2edc42a45b598861ada2cec28d0add105620a90a68b2b017c756458f8b3a1ab44574479925205dc38081ea86bf11e41af457b84a24d047df45578eba0572294cdf509fe3cd2270c6ad1bb5108688b8420897b0484065907e895f081c932930e894f2d8c83f86bc88bb332c1078e9687bb182c4ca43d185c62d2c66043c98aae33a421f8f08871333d415d843f1e3a55ac78743718942128c77d922d1b290d3e695843f1ec10ce6767820919c90b5e98982d6865b045c0dd4309aa76045e01a811685af3ffc0fc819885ab14a473342d185c61774200428d80ca405a13fcceb08863c4200cc2d11112006445741df88860c34661820519a906ce884828c835f40444b5842e834f1adc2c88696833f191411b864683031a842f9845923ae12ba0b3cdf90a023d9a002c21b187e00144f141499a2a0b3c15d8f5f022e54ea09ec0db1af90396128878b055502262a28089027a24a2044c545125215140448b8f015a052446980e5019619cc13f812d8c060e6a072c545012e234c06bc933123223040c088fa815b0f9c22e8bdb158a03940b28b97038902262a280970a8e24a409e8b8f015a2f9c1fa80d7025a16541f380070bfa06fc7c6900b0c7a0e14044834f13e904b649288d310760f74499891910be069c47d40d7971e1a3c06b40ad8a8a151c04b8929027a04b406b885f124a23042bd893312320f4405688fb0daa0ce4482413d999e1cac52d812c81af025c4698b8f1266246442f80d7075224142da88e905ae0c22096c5470a6204b4395866f094e485c23586bc825b24944608933121204f409641498a8e14c40589387033a04d44928933025b12f40ef8908825301941be40cd8242030624782e28013362411b91f8800f057406083f50b1e002400387e9260617f40cf80bd13360ddc44084e0800f030430785950b1e00241c08385071206d41e483c1274206cc09480cd09f617e4a758167025a121c1b881af06fa001c1b18645296a1d7471482d51c8904a61e091f7070216540d9812902920f240da83850182183c1fa858f00120cb431193b307e20dc41b1851281830324a8c80c1033a04841c08be70062208a270c3631c51052681a84e10291188e24b84950902220c3a2834f06f9183e307805b169a4d748ae460f8b2a47b40d9805907024e7a078c0f11df90b0616082d9115d180e2c091ba8c03191411b863e891b12345f64077803e086c03b45ff8a0e37aa2fdcfb520c514e630186bf0a7117ae00f940d15491446288842a85ab0b543e145d38b72265211bc6390ba618ec11b85df84ea22ba2edccb1087e392a1e3c44f197108de2f085d30bba125c2f1863b0b7203fcac495730bb6265411b8e4b087e32c425184c11ae508de10183c706aa32cc7048e2d046e130470e828b1ae9176e2ee85e10c7616e44ca8e5106aa397a2e9c63b08ad15f635d835106f9))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec9808678832310dc16a40ab887619142f086430c0e04e404a958d032202ac5938454832310ec2f086430c0e1914ac68b4b0272138c30684e5012a13841bc95272a2e0ab44408388827310ec27083eb02721a3c08e80cb0006064454882f7023e00bc23b8491095a024c32f81bb065a2e3c00484b30eae0e7c01e43839c360d5470e432d9c5a0d5471541918272047427080cb070e15b407184eb0cb2502caa3819082730fac2708139070e15b407187dd0cb20484a05954701960e0c0c8c4e30322025c2ac41398876000c1f581390c8a11f4196865c88fb1a3c08a8a9106f904e623e843b07d6197c290811500b2197409c81170d6a06ea1cfc39f2a2a235a290c43b00061a3c0908a9107d610ec15f447d87d610ec001868f001e11dc32e84c5057d0fae21d836589c2146a180c11f023a017c4b342f78cbe0d4c32281ba857f151c2ed429986ee0d8c1b241918d1e064420c84e509be138c21d80030cba318c89d80cb0646038c5938b2317c6306c5ce8299060209944f4419188321a3c26f843b27ea0644001913b031e0e6c09082f701250a661f5837909c210ec14c82bf022e146c1b2c69b06aa113479842bf89c210ec15f80930a36016414d42bf8cbe141c21d80030a42048426f8b6f227507160068011002a024c0e24299800619141f5837905321a7c184811724a6178426f865f15f2190c28386b500121834714925305320fac1bc82bf06ca44ec5c1826517390afe1f58379133a2d6415f847708fa279234fc3eb06f20a6434f92491c760d5471e469f875a0a0c27085348d3b045c20d469b9e5610dc79445cf84be0edc38d45c7844a08646614547889e0d54659453584fa047c94f827d061214d41aa85da8a6b0c242ed844f196501de03b8355089e339a03bcce5087e3bfa00fc21b003e2a943c08076878f18ac22e8ca885eb0824701427d8112026a00dc01b087e32e200dc01b1cbd070e13e83f911110406283830915220482012c01b004a344c21b8d1e804b0aec21f8f5a80370f1c01285350202404472885471dde006c1078f16803740447778b830b9e28240bd8dfd1cfa0cdc0de878d0f22407c86f869b09f20a7c28584e1228244ec95d8dcf1aba3b245cc801b0b8e16e40e1842f05ea055234dc5cf02f639f48088eef141237f40de87930eb610b42b384e51b5e373c0848bd88b9f110c7b445479ca255ac80d800b0a8e54ea29acc67185e178441444758f7a1762080c0251a12347c0b4860b0bc255ac80d8327053e002c64f841b09c20c7c5ee8534804b0aec684802504ee3462012c69b09c24aec66585cf0a32329c28b8e7d0a160a7c27c8a990c3a2e0c89d8c8b2022009466e8101037a1e3480f81c305ea14e4694911b08e91a6e2b38c9f239e14d62528d26885b10b421585b90a691a3e283865e8d1309dc2218d2282930a7c1b040e18b7218047e7865f01c20522335cce71a26099466242d59ebe0aec68a40e1886e12847ba40df8cd619c48f580e101be19ac33891eb01c20b52342c6f517fa0dca341d4c52b5a1a0a1d4c3a9074e256a341d4c517d20d5a33ac3e5048106961d381a4829b0de433c837681c3038433a91ae81c319c4494866b029a026c34180350cde0abc1ed867123d22414469868701c2050c6d14683822a19de1a886b50b2519d635983508ce30a7c0c243cf8ce2110c1e78d148ce3347421f8f5885e30bc40bb870102663e64a6f44c5831a131489d4195922a234449588bd1246324c0ca877a8cd70d440b4866b0332026c35986710cea10fc72d46759a361284687467182d219ac22183cf196508be663843f1d7505360a6822e8cdf0174904414d87ba0532335c2dd053e146a072d01101c912a67298e4b095235ca333c97d1441198630586008cbf16041a8843b0cb7196c28d8e650286294c4c6465b80560d4418683bb0a95194e73884371cbd1946262854a826315bc887813109a7124426984be8307060ca2e45259756258c01883e702ca1492061ce55089a39d205bc0c3016d193e35086ad1e09192e78186a51e9919260b48497092a1ad42af831e850747a4141811e86370c6c6b7463b863622ba31ac49b0b5508062e28c43040118ae6588e1b0412381a22ec4590f6651f2123c45d0436081466e41df848e077c74945df8bc208b222bc4570bbd063e0b4818f1f79188e773820f1a19180e44083d0879b014c451415d855e0a7c1e6414d829a39341aa8e5a813f027c0ae45d78c060572164c2c902b901d603a815c8b5f3fc40ae43fd87fa0572056c0ad02b90226044815c89b7136c0ae419383260572275c4eb02b915362a6815c81ef03dc0ae4221844205722a1c54302b90fc61f8815c81d703ac0ae43a5874a05721a6c34d02b91246248815c8b57485c0ae4191832205722d4c7e102b912b6256815c889311240ae422d845a05722d3ca4d02b9126e24d815c8b4b333c0ae4335866a05722d0cbc502b9167e2d7815c84c309840ae4045808a05722c9ca6d02b90d861b0815c8b0f54140ae439d873a05722c2cb0d02b916062d3815c8aff43240ae4575a3da05722a3d0d902b906d60da815c8a8b42b40ae45419fe60572283c59f02b913862a0815c877715fc0ae43b78e5605721a9c73102b90d462d5815c861b16a40ae42dd8b4a0572169c5a102b9094e2c2815c82d316040ae414d879e) (ReplayFast.packedGroup 6 0x8a4067c033149d031602080790066125ca9f8a4f0a82119c24d407980660104101827305961a6403c805f08c6119c9ae81db01fe06141f8862f0a86117421a820b043a3b3a03cc07900820be413980cf0066080c06281b7105a3304095c17f0255031603c82cb05f209cc067804104060b8c208848f0d6e310c943860280f30b2c139804102d202e4062807905c6104424381d7071101e602082cb05f2080c139803321aa0ddc1bc82e70156117c0db8223105a29ec06280b902d2047c096826100ca463c177857d01fa1adc3b08507091201e2165c2730066010419f82cb036e0cca165c041006609cc19f816905c622942088487059602e40eb8332859701041398033019e0be419f82cb058b080c1628cc0867f119c0c2854320cd0be613980cf00820e4419f846308ce0be40c283f106d2271219fc04104e60e44019833f036e20b40c6439187d60d4c308805110350cfe1398033030a150c52742e982d20ba2139c04108c2182c0b4820304e60ba62e28f7b0cc61902165c543030909ce23284610443177431a40cf8082033c110860b0cd2119431a42218196080c110805f26b90886067803300820b8c0db8220831b063449740cf840608a4019804108c205a406780bf08be104424381d7044320b452741d7853e51dc21286d115d9073e0b485c50cd2561a019c2030066010419f822901323e4201cc735035900ce1018041067e0b2c0e785b90846109c30f80390cb22d8c5dd85410aca120c0eb82e30066023497b8b9724ca0f6c1748133165a0d0c0bb41d78c32119c7c840398c3e125c2d5880d0072209424181d703aa005c181831902660d0c1108376839f080c0208335067e0b2c03e81690b8a17a424b89c50b5609cc2b682dd08ce06dc219918f039e20b41c887d5157e2e6a1c8c5e9092e080c1398390839f01041018169067e0b2c19a85c50bd2125c4e282dd036e463c219846704e64a1c0e78391aa160c4408f923f2a61073e10185e9092e0cd406581cf06f204441da88df0d2207b431d433582d20cd219fc1690c1611842f185c5066b12047bd8b630a810c0624d84ea859701041658467036e20b498742cb8406061424d8543261e13ac02f8463066a53e20efc5c5167a0752088c353067d01068088041040604445468f9082e7142c504817b04060a7c808820706ee0de40a693b30722063c180832700ca05ca088c041081902ee14f80690a3a16745c340418406182c32185e300820f7480d860b064e4aa4924956b2022080c0ef80ab251a43c40bd866114f2173c13a87c3074a049c5ac820306ee50040bc80da8083080c89a8203045240440b4804101be02bc29f8487024101061018229202202bc05d8659090a123c2f384e71776044402081d5257619a4055854d0c2a13449808431125104468088203045233040c68817022222bc1f592330be502ee05d86b703da24ba05dd011040608a498780af0c22483446f80bb0b7617bc53d8cc1031a042c457857106a60ddc1bc86971f4e04ae44482cb114102ee8dc800b0026473c14f9011040608a4057841b025602ec81344e78bce139a162c17f031a22ba160c203058a0b02301c2030c0514fe10182290156152c95d8a7b257109fe32f827e89a3336432f8f108453017c33c418d9982326c356853e82af06340ab902b027507be39a81ee8447088c2688e0304522ce233cc4631501197e13b82bb19d1168e2d180008ca328241794333905a3e42198c333066237620cfc19f05691336266818e8c4f0ad4494416782ce3d622fac279125111ee8f5847a8b37036c2cd45db8b7a51ea2ebcfa70031160e79784a11e6d130e26384c30a95153e14f8b8a8a8f1324328452188e20612259c54b01bd127613e854a88fb02240c24455836e20b2223c543086601a41ad4305860a054a100d3c5040110c6221868904ee14046524429a602066213cc27900010fae1a986ba8747111c0ac854e827b20ec09e439f96a60802192c32521150e26090811f091e0194076432589861b0c8bd431f8bea189c84181bc85e7160c21f82bb1cb90a5668682bb1e9d09e674c8dda84db30246f3403f807600fc8fb422187c605da095c481090617142148016816f02dc1dc811907c204ac128948d044209b476294bc84db09441f094791d8a28da110c12b02320f8405b8251291a181c11b86d1052a41ec7e3823b05e615cc7e840b7877202dc08c8fe104a253f424e827913be2e548b48dec816f0ee407c83bd0736048400880a5016e0884136833485ef0a7c0db831e8273018c07a40e181c204e48d8828f0a32160a070c0e100e10b56a7e90a701ea4d5c2eb428f8156152a070c139236202ac090803b083616f484a828f023e000c03093e72276141c01d83a301c10a3e28c84310b721a7209cca09037502ae09c843b00e210ec09c8095015632c4270843b057e1134ab58cb6815704e442f843b027202ac283800300e2025453b8a911da501c642f807111d102ae05584e1012d02ae09c843b01560de4593809508a902ae21d8139012a02ac1bb836308a902ae05584e102721394271843b012a0b9c16a8321064a01f45a582f703222cfc1cf8659091e09c407181ad1aa22e6c2b387ab10e20a3c1c4439f835a05ac4eb42f7867e2d2a16ac139087602541c082f703230b540c8843f1a490bde270843b167e)) (q (ReplayFast.packedGroup 6 0xcc05980cf0d26080c0118033013e02cc59380cf014e48b46098965023e006465640cf925e033c25086a519cd033e6778219044e08346668d210756337a059c023006633e405984a119fd02ce67c8203014e48b42518c98814f080c98792d316b1027e04d820306c6027c06780331dea029c056c4a11df5029e0198ef50046080c4d080a708d604b42f1837116b1029e1018371261d027e1018363004600cc1608ef509423bec85a935120d64c3a049cef50bfe3bf2011c1690406027c04980952946008c8d58045092215d2049c09f0056008c101803302d2151404980a7036e021c238846d015a00540df81f9016604bc070837723960ed41f187010d26076c30d84970a8219a40fb40e1840605a42a281b7010e02b4097802b0a4a11b4238820701c2076c06581b528fe1452070c18b023a125c0d581c08167080c2db85870aea1cd41bb81db078a16cc10340ad89a612b2053c4770c8a038425680350375024e1018169013e15140158023006609240538477051e4ecc0748093205600d424b81cf0531029e124816904061514056847108da07e41bb8537040e0cd497b95350b7242f204fc2030166029c04f808102720714011803302d2072c0ed8bf901fa031c8dd846d0ce654d44948203056a488483341cb840602cc0538139013e07140118033023a032c04484730602123c35b909120cd027e10180230166029c09c81c5235624a4a5184bf0066072c01a846d1386166c8da92331696027a0e5c139040602cc05381c50066022423941c5845203aa0c6c09701b613c46b74139831a04e414380230d25063604d8203004646ac09c8033115e18ec822802f13861a4c6bc818d04222cdc6c6418d9b3612846cb40c7818e1502053c28f014d04e61018645040608a42388449027211c40118203016600cc0ed915901360566a518929097e166a09cc471040608a411040b382d20a7c05982dc81d718c431b82e88167080c0598229053e008c0198169015611c404a86450e1a2d0c18681c51b120e6c01781db0cde03aa077cd87040a2cdc6c684a51dd103ae19684a907060d541028e08818b07442999070816719c410180ab036e00cc0dd92bb1502017483340a781be0252018c031082600bc40783970f0e487c2828496813f35ac2518d4c80eb234c995805b81b2217a011c2030046027c02d8075014e11b405940a780ea008c101805b018a13745a5809f031a037c2088c4306ee1adc9e281f520cd01d6011820300b6031426e8b4b0d32029c14b80ff013e00d4019818d040e0174049801708da104422c8c430fb21adc3f393c50c2e07d41b1807502ee160c0f5845a80eb132403a40c58136016a059c03508ee037c049865d01662c44055911b019216b4a1092bb0ab1023603e925324162d2a02dc023006a080c019818d012a270c046941508da1044157805b18860fc449480c501d61d22062c2af12520314075c675253103162c7824e813f027c075809a813f0f840118035040600cc04a89c3011a5054236809f00b6090429580968047080c019818d04ae11cc0db80970045027e1a9805080470bbc12b80330406063423981b70046125c01781db26ba0ebc4e182af08a6027c8da8590813f0ddc1b1806b1dea128c6ca406b8b32216c19d402385de095c101818d01de04e403581db00b2027c06283e9004605641c283c3055a3f64358805082b300cc101818d04ae11cc07782ef00d60164a7c820706ee0ca40ed85410ad6027c09c80c5004613dc5ad80ab050a15645cd85e503961b9c32a85f102b200641308e0328fa1efc34a81c90416079c02b8f0a83933b442508ed880d7080c019818d04ae11cc077813905de02ac2d6826b06ee0f941738289011a07242f286e70e3201aa144c20304ae00cc0c68473036e03bc1358377055e04e422991b502f109ae07782af0b5a0bbc101818d040e54d45b185890ce621fc39a83e9051104e61018379095d03be5ad82570066080c0c68473036e0bbc494805d26ba15042b580ef0272080c12b8033031a11cc177805d06f206dca7c84048273017427b94f902720c8c83685e5140a2f346994139a33e0ddc0fa83471f4e4f1400c827881df080c177805d26ba15042af89c3001a13dca7c8b5b04ae00cc0c68473036e02ac09c922d053a0a8c13580ef06ee07d455540ef8ad60c8c2f281cb233a1b9c30b836302b20954457819701dd09ae1018379164e09aa17cc8b7128e292a177c2570066080c0c682d984fa11ca12bc203006606ec0c6c18d045311bc24580950156037a0c6c18d025a08a415789750c1a0f941eb422982d2076c24b85410abe14840e7c30d0d6a19120c6c1690bba271424b81db031a017415781cf1b120c320e7c6370bf906360178521012504b662185fc819f166445782d91141031604f8f8880f3339c27e8cf280830abc1f282ad0726095c7dc8760806701040c6841108be080c1148079018a04b401980cf039e0bbc0c281210a860b12177c185053e025a165c1210589033e0628203008201e4096818d04521864067418d808201e410180c5025a00cc139844908ce0632139c3f110590986101843504c222bc0bf8e0304163b3a130c64f0c9504b63058461243a125a062c0790082031423084650c91031603c8041018a10440eb86190259075e0b485c509021352096c203018a) (q (ReplayFast.packedGroup 6 0x35d203ec0df037617ec0cf892880f31aac204407796ee10dc5bf4071854e517a035c41d03761acc1aa84a880cf050c49440398e020bc420585c480674f1426181dd09e9005e00b8a4f0406008c0448199277605a42a1882d1fda51b406e40178406008c2ed870b0b8216f40198017007202642098b4b24a6019c88981fb03fa15e4067806302360b040b182b30cf61cd47934067833206dc01182eb077e1c2c2e185c10b7a080c0388a87025a259457e806700c60d8c38082a505ca07fc03580f080e30ddc5d491a9104e01162b486ca80730df422a8400802f00cc10180230bb643541bc8377069200e402281ef03e642ac38585c30b821b6c1ff87f503660f0ca6f882d020627d400b40458072080c01185db21aa1c2c2e185c1250e07f400881ef04b61fd41e1945b068100e610180230bb607bc36d8fba8067080c01185db0b8617042de930f06f200cc0db80390db61fd47dd804506fa463c219811f0016075416240458406123c5a582ca806700cc01182030bb64c3c1bc85c30b8200e433d87f48067008c10185db07a2026c00c4023840600cc011807700fa01140388557016a06642f0841301c203fc4d086412886027c40080af06ee01e40748b4b1c060a840758041083d03ae1bb802b07ce0534a1e816502de1332074c37702d2538c2a2857881c30384022809a81c301c40118077006602d420981990bc2011403e8203115e1a044d09443013e0ddc03c8ed919de3c9c10487351c062d2c5d48fba80f3080c16094e3003101c6070804580ee05a416e82030066008c03b804501be0a7c494814300e232ca022c07702d2151401180770066066431880b50bc2075c24382010b8a4f14209855700fa05a4101804506a21bf435983b70cae077ca8f8393071a0e14074855901d6053474986ef01de361c49481c9041201e2075c1992086559c08f859b125103a61018b5923860b5a03ec09707e201f403b8203012e0a7c32283530b090386949807d804601dc019819880ef029c0db809700ee008c7c8802300ee029c074807d0406027c1bc8377036e03844948033068e46a407582790406175c16040eb82ae07cc1608b6a81d30224053407d80fa088a070c0a7036e080c055849c814f01dc011803305e501de10180ad01d20a3c1d28203015a03a4011803300ee362430390a3059d01de10180ad01d201dc85186090c1a02aca9d800b001a1eb4aa5828f053e0e8c05380230066055c0578b5906ee0de42ac82752a2e549c5fe82ad212a05bc0af8ab50236049c25181c280ef080c05680e9051e0a7c0538023006601dc07583cb278a006c40680e106ee0d24821852e81d701dc075843f089e083c77140eb81d633141028cd681d712841aa8d0a81c30eb409c85c704320d5466240ad81361742053c0eb01c2080c2f180f30c8a41ac1d5854901d6008c5b18107024215042418bbb004602b407b80a7058103de6f680f7190a22bc1618898820f080c5b180f30c8a06dc1d580eb020e02b404b8018820f008c09040f381d6080c011816901d2006c14786b50b5103ae32c85e300fa008c019820301d61524322906b125e125c0db86ab297241fc1378097092e032c0118203013e0ddc340885f0cda33bc084810681d702ac07492bb057d03a623580ea81c3008c101801b08d603ac24b83ab20fe032c056892f05b6217a056c92f177600cc1018699015a03a40708f0d1e2e178c83584a11e3d03a60118203261e19140db8097013d03861018b630bd2008c057803301c2074c5a58bb103aa0c2c1be8645243a06dc2a08187073a029c1bb90c518e212f4079818c81c3080c019867b01c23b1432281b7012e1cd431c40e18406008c019837d1e16494c59684a109463c6446f82a90d2502b634c80ad1776008c01982030c3a085c987837d1dae06e45a592531f76038459640ad840602ac5dd802319da02b495d8b4b24a611ac33982710cf64c3c59080e1835a0fdc01c40ad8066008c673820306fa02b40758076815b02b4059c4a119dd02b61018ec520d633b476b85e305e9029e101809f06ee008c0198379014e125c05680ff04060f9405782e71f4a0df483f862d0c56091c05982cd078d02ce3558246815b008c101809f06f20ddc1f280af05ce3e94019837d014e125c83f828506520064701833928fa1efc34a860f0412385a053c203013e0de41bb83e5004602bc1738fa500660df476280a70242006476991051c69029e01180330aae02d4101809f06ee0de417383e506fa17748ac835b212a02bc7d2816920fe12242b7850702f9027e059809f004600cc10180ad014e03840fa81f302ae04b4a2183ab243a104467e813901d224ba096c2030259029e01180330406029c30981f302ae04b410180a7245a268476283ab08d633f40978139843608941668eb0825f380c64b821f09463bd2096c37d164a4352074c2030756487467e8e03043e523a070c3e5261e2d6427982ad0bc618248e440ad81c21a4c059803301d202b410981c881d3026c16040e18d26027c01180330aae080c070944327e2004c00580e9164e02b42f082c10a6a02d2056c0ad1de903a617394752a7a0f040a840e18d2602cc04f802300660df49ac90d5019e048416084b9125e095411584a11e31033e1018b4b24a6123c13780bf019607b4336945f05820c6c0b140b38046) (ReplayFast.packedGroup 6 0x43fc099813500ba0d4c2d0858724d251441de81ed0066014c03f803523724044333405d8136037c0298025006a00cc042807f2036146c02e800305a6011c9f3850b0ade46e435b84b70912047406a8933008e037c02984b705f200cc03f80352372406c35b86590a3628240d7806300e2272c4a282b91291018e019805300fe00d48dc901b0d6e196406f8047096e40445048359123201cc00089cb06622532002c0df00a600941698003006a146c023805d002a00cc03f808527ce142c2b78a0906ba00141b790ff06d604cc56c813500c61964244811d01aa026c25b82f900d62464039c035202201cc14b89cb158222ca039c29714962b0446a407183062542035c06b1496272c4a8406b91f60ae448240638066014c03f8035004a04dc2258734800b037c0298025006a146c02389950b7e01742dc84e1006601fc8dc901b000a0fec9d8837306a6168433e81ed02da030a02ec0352022037c504803300a601fc80d802505a60d640028ba717664dbcac486852a31014e002843d006a4a7c08f4035806a026a026c0a1023900e602982630f5100d600281bb004a1ad4002849700720094359800500c500ce0198645000a00d402680250d660174031c115013201ac6a6405d8066191401286b5000a125a026c0350073001415f403587ba00ce00280df051e00cc012809b06a606ec546817311d100ce21e800580c6037c01984df0a96011c2b28003022e15a40b081e3091a01742a380b909ae14f406484c10a1a130c56a908d0b7616e40118361000a026c46b88b506a61adc0d383b111ba19fc1b192888067037c0018063008e045c0198169000a063c0ee80350a964aec34e853d0b7a013401c86b7018a19fc03980770932047432e856d01aa19540388b110552090c182809d1f9614bc0ad81a911a501de243913b091a0e3c1cc93ec80e700d401c80df008e12dc20185310162067409a893312120ecc492404d808e4ecc9dc897e8073001400180470066077401c80790ca500e60028003008e00cc0ee8035257614f403b86532276288c5004035808e000c0ee8005006a1adc2c54035808e000c0c7806301be02ac26b84c5023a03540b4807f02ae15bc240847f09ca105c27081dd21fa00cc00285310cfe013414b858b00ce16d401c94df1d3a1bcc0ad80351251013608e80d5008e0d841de82c90cfe1a4c1a980670f2e0134255872480c700cc00282f2808f037c14f868f096500ce06f83650ba61a72002c0df0612138414185e10136037c18480ab0c661b44270806709be1a3c3d6804700660014595913a808f0c2404d80df00c602aa002c5e10136037c18480ab0c661b4426f868f031e1064270806709c6133c3d680ff006644ec2628395070e2fac62684d7151e00145d1823b06424e22019c8fb06120eec06f84e3013602ac31987ad0d1e17843688033207215b4270806707f208f400d8101008d018e9a9823d15f1011e78782671ab100d61bf8508804b0d4413e80248027004c01a801d008e198413d404780be46e492486ba806b0adc00ec01d004b052432d401d808e004c0128035012a1e8c047958300ba007411f809100c6029c04f8072814f05248cb409f80261e8c0c980668123004c04a801d047e00d404787a32236064c03380739ebe09dc7ac406380c63b0c6e68eeb1b4e3d947af80731e1d018e21b806280e711d45b940639eee36c47788ecb1ba23c742ec8605250100760098035011e017404a8047003a16042458242803b007400980352b061e8c023862f06a243f4191806704ea373479a82fb10a1007600980352b061e8c7cc808f00ba011c01280630f5a064c4d4892900ce00747b240638026023c02e9596808f004c02382390129011e95d85810026564c01a8de7012a1e8cac1823d08ae019c35d80731e6a3bac13a832f0d06214a012c203012900766f3844109fe14a47758ec305fa0d9a009c0af1bce004c00e82bb089a343430e8191004a152c95d84f90a2e34c4808842f0122338c88d85391a5d00962c0842a803b004c0578de7057618740c886150c3218442e08003154e34b46718d31089a1a84686801d1a5e172c053831e803b16e42e084e327621b9c2a5825f0b5e121495c4013802634940578169004a007404f8d14803b004c69280250c022a9c001841d00ce0b3c14f858107de428ca9d92bb2a960d3c0e38cd1003a323a012c6070c1634b42508d14803b09a447d4013815e379c012801d04ea0b3c33086990c1614442278c3d2022406cab5817b064e3b9c00984f90b02142c7a98d9f066e12947a886af00363c1c31185510516372c75c949302aa4abc3c4825307820c1c291814b27824cd200ec0af1bce162c21f87ad019e31546e6801d04ea011c7b184a51b4e3c3c35c851f091e3bac6ac860d00c6428c5b28203046a3b0c5ec8f3504c61d5480f8bd4808f1eb46e6801d024a011c30386af21460d3c78782030bd62f647618755257608ec3b484cf09c63cd409f82ff1ec9033e0b4860b013f14441864025889e0a540c880af1bce00942b391cf1b6212941ba402598ea0644001829f0b02145c285913b25763de455a8d5f1d96404404f8024815f0f3c05780cf04ee110c69240cf879e02bc15e8d1c815f55ac14f8584813f3bc42ea826903c9016602c8128805f003c017834c80d301a485b40998aee)))) (q (q (ReplayFast.packedGroup 6 0x10c08640579c0617b42518ed104163c2a010c021000e005c02b4021804e2c0ca8583c10041015e00286bd000e21f46a894dd017a123c02c80f480ab009c5818144809f094c0138b0306a20a3c186846b08ca05144e28ec50c71012e147802706ee0de40b8806d02f10126013835d26d60d8a023c005051a019422f90a70929010e0028467012900f600290da80730ddc1b18478806702cc6734027804e092448c8033074e00a448286250fdd00ce0138007118100a6002885e804f009c04b83a5004f00940028867007a036c99486872a22213a012c00509690086253819b05c2441c2f486bc803f40441c08385004e16b200ac6a3000b0054002804b1ce6007c2508e5c803f007c00280470065007e0028015008e018408f8cbb196e285450b4005808e007c00280430042022c3d28028804300140108047008619fc00a801f00ba1e9472e80250d62404c031840712dd005600f861d007200a400a80250d62026a014c121091e0df200ac02900721ab400a8285008e007c02e800501fe022c043804f022a2c440248055094234ec82e8e092a6a4cfc046825d08a20a8c0bb8e1d079a377202ac005009e01242368087002a2c4408a808b005200e43568285008e007c02e80ff1cc234fc82e8e112a6a4cfc0468451054605dc711806f0422238a027c039009b158c73084a31af5012600280390c3a0b6201cc047008600e2019c6210065010e2ca80e68073187400f80050072117c23180cc8073011c416802900c2001407f80331e8e32ec65885cd030100ce00a8047105a0abc0028467022a1122014c015008e018400280ff195a02040148621105a11a47568e2b1c620a1c15784cb022a34da014c025003e00e40198e2f0052376c7168025003e17dc02a87d30f2a010c32686b1228a1a34000861300c606f470b40439c5a128471a40299c5a00140308cad010e0204045802516da00541428047003e1964071805d01fe2eac0bb81751b6a0ca41f282ed0382380c01480430876141c16981d108e204c47158e31091217dc08e845d20b61a6414387bf009e1a5470b906703c1010e02e804702ee0ca47168015050a00140218e29068e0d2c70b85a300ae181421081e68087005402e804702ee0f940028061195a021c045801f0cb2038c040817505da07047018329175636d401289ed0073041404d4015803e009400a86b5013500560028049011600e4026801508c6010c2508e3c80870014024808b009a005423186290942127c72e40158092017400a8115018d00560268563000a01240458039003e04745b185b10086011c4168014809b007c0248043050e011c07f8e351ce6013472984cb1a7e04546bd84a317e639844168e22809b0014024808b0072007c0218e431c6a089c023805d08da118c7358e61094617dca038d7b0ffa2fe483480551bc5010e02180248093018400f811f024201240328cb3094232ec897848f00b100e601c8047012d00e601c804d0d260edc012404d807201ac0268025000a0f14030805d076e15844eb8287058e11c4656404d807212c404d403980660d4400f803900871ac43494039803e1964035803306f20ddc194804307fa00e408e80a900e20d7402691a712f901c64d6893b1271013608e80a900ba011c1a8804d0652010c024801f00021cd42b083f30d6a01c416f81f109fa12946ba4071808e18844168a9f12fa14040d2893880730174023835d00d600cc1bc83770652010c1fe804d0092045401c8621018d00e6194804300ba03f4051804717f2012408a8351003e196407180ff056a469c8a283451642375c0388e2d1bba387473080391a7501c6250806f9bc613fc735404d934e26f44b683a907b25162024c05d023e2f0c090404380c2007c00280430102047c65a8049097601946518cab196613fc026406b800a09f400f800506a201bc043806b078a4df4031934f211e419a035c06b00df018400f8005023e048465684bb16c64efc655406b8afe007c1a886b5000a021c031908f20ce54d455482712661018e2e0802280c3012c0378121003e00cc060404b8136007c00286b504fa0d42024c00507e2047c0908061000a123c9d7401f800a00cc0358071196a007c024804b1c3e09cc72d401f80e200cc031806b196a39a400280ff003e382c035803300e232d4090806309360014065809b024613ac31e8e6680e301c4035c0050102022c019849b00d6026c03b84a50946011c01983511cc21acc72e800500e6047404580630936032c27588e9043a18ba03bc07300ba35d452188d280e70454019859280c700cc24d800500c638c4039846f0b5501ce0198e2f00e3047c06a812100660d4424d805d000a026c1db835311a60fc47e080c90196035c0ca40638066001430e8063023e0664032809b07e203b2031c03309360014045808100c638b4035c6790b55018e71985c90d4e001407f85f708b21f6c40292bc80bb00cc1ed40538d263f441f2810e809b18142aa404787e2001201ad4b9063241fa019c27d000900564be89aa800b014c012800301be0b4c019807f010a00d4023851b0a164f9c2b7800509ae0294026400581be009401a851b09c2282400a8005078a1c3439a80cb0b0e04641cd400581be014c01280350a36011c4ca85bf002a16e4285803300fe46e48088a0920360214002824303b2) (ReplayFast.packedGroup 6 0x5dc1a3855f06f23ebc3e6849306a253fc235846d0489005600280090026005414f802b02ee0d2c29d855f0aba141c2bf800306d61bac58c8281073e006e00286eb005604f200ace8d16d1004e004829f1252157c2a983970926126420880d10026141c00a87351f2a3a345d6815506564ec421982b4802b141c14f80030c7a00540cc8543171e0dac0ec93d2802b00242968005053e24a401582b50de601d2009c5530abe124c1a8846b0d7a154c2af849306a211ac0b5892e8013157c00a8fc1000a0054004801b00260a7c015855d003a14ec5d5900508c60d44358804c803b0014004801b0006005404185530aba004c4538233053e24a40158351076e1ac400e82b5009a1c041a2947101f1007614f85530aba188426d843309da170418a83d4803700542a9855d0026157c1a8830f0afd00560048013053e005423d4013800a002414f802b0a0e10ec2fd80128013002400d85070876004a00dc01b05c6103c0cc829f0856159c015801d00062d4c125401d83320a7c2b38543001e0db45c7401b80120a7c494801f142a0ad4002829f003e285405a802b29fa41ec07c800912521c0419292af0042000c31e814306d60f240a78b03003a1ad400d8275111219ac1328443045d00862f08026803f0a7c2a9855d003e050475984ed0042009e207864680430a7c00f80030c7a4c9c1a886b30099007e0028009053e24a4015801f06ee08d401380210c6618f40a1842b02ce16342cd4021a2660082013c5530aba13b456c84ee80430a7c313401f800a002414f8929003e00842ab84568043154c2ae8661226613b42af8fc1226e0d4200fc005053e00ac00186330c7a2c2c215859a802f014c1574009800a00ac14f817706860cf41a58017003e0d1c29d855f0aba155c004828f0a0e08dc010863f00ce0134357940b09c62c6412c80db1b4d0086002829f0aae0a3c11b85070c3a00ac29d85c10c66181c087837529ba0aca00fc29f0c16111a004c005002e00ac14f853b0aae0d44004804c802f0a7c00f8017081e10a200fc43b0ca1005e14f802b0aa61574277806906bd003e002892f005603e4349868101b613c46cd4003804e000c1a983e102d2092400783b9022208c41288b452b1a199405b80bf055615cc149805105ee10e41898303006a1c04022400f80060d4c007802707c20932007c00306a62fbc00b801f0006003c013859f11b5007e001835317de003c9f186eb0046217404b401780060d4c5f78017001e4f8c37580270b3e054c41d8005000609246e2810b02263584a198ca0802f0014007800327c61baca8580270b3e054c44487030f86226c1e98dc0801f000c1a980ab06a10036044835080170014a5184be8007002c1f8801f001e0034001800b171e005c0448198803f0014007800d294650cc00f84bf0052005c0108b27053500a600f8b8e8043001401383e524e626d49ea8b570d8600b200fc3f10015004600882ae801f00a4002802706ee0f941bc800f04a219cc51b813b16d64fb4aab400f801602240074011905a0132007c005001a002c1f88929009e008c2e0837906ee0b9c01383e50006126c0c290e709d6003c22382b5249a0662007c00306ee0d2483340038016000c230846506a2126c35a85aa8007002c0448005000600340058637004e0d443598677009a50cca7e907b016a08b40698adf07ca00e2006c00b01120f6a005c00500160254013800d0332153c0c2400d800a002c1a8831d012a009c359807b016a428c304860d0bf20f6c0028027008200e2005c005012a009c147800b001a008415f82f329fa428c3458bb4801b0014005828f012a4ecc1bb859680170a3c14f80270a3228ec0028003051e14640bd9011001a02ac04a8027001e0044005953100ca012c642859110fa0d8c98791350a25003e002901b170e0b5421e400d803e00348dc901b24650036002801f051e025401082bf001a003c814803b252d007e002828f012a002c00f802185e6177c15f401f800a002c0088027051e025407290110a3201941c5804b00920b946578e191c52083c43e4007800a001a00bc005004e0f9441680170a760e8410a83de802f20b401383e50ab642e430a8502800f017c9cf4003800a001c013801700060254a198021036e169c0e2801f006211cc4e184110ec9007e00280950f46017c211935d278a125a001c01707e200140138017053e001c12981890006007c0198585002602ec28782cf156a428c34586b8803f009c5818003002e0a7c1298189005e10f4179801f0a1644ec0d04033802e009c359807b057e00fc2ef402f800a17cc13f4021800a005c0038027012a528ca1985a700421e8c02f84fb273e125c1c083850d620ac2010c005012a06dc385829f098e063c0038527006205c496b4017800a009c58180070042013c01185bd0b82015400b86b3088a00bca518229007a2c0427d8648805f013c0178e030066087c01488d306f62462017c0050255005e0138b03000e013c01185bd00aa00bc00b828f1716066202ad50b23be0752017c0271606001c017804f809e231446e81cd11ad013e002884a808700140bf887c805f00140138b03004616f42e092f7025600140039433012a00bc7ee90e708c6013a017c005000e50cc0558043005e013e4e1805680430014003804f00aa0d4414780212866)) (q (ReplayFast.packedGroup 4 0x3606a8007053e4cac9948681032d002e37980d52656001a004c00500060a7c01593950e8614ec0d840078056234a000c005005600041ae88d310be246446080d90345000614f80090002152c003800b000600342168316801b0a7c2a5800d047e11ea006c0b5033200fca9d400b853e00242a5857e800f0a7c01584d909620c5c03e80b4800300042d280090002002c001863d000e00343588003053e0134008854302ba0dac00d400d801a0002003c0050056154c83d94fd1f3e123ca4a40018016001c283801307ea1c9c0118001008638e2000c0050016004c00483f5030e404c2af8397053e00ac00081770a760d0c1b58faf247e0e14158800e8003002c009800707ea061c14f87270dfa404c494800f0a0e00ac2a98001179209b40f480471f89004e00280070a0e002c004829f00564fec5a38f9506e60de45b492792762055483d901322d610cca64801307ea221a009c29f0be9001e005829f000e15fc7ed848f155a2a8c33d8013088a003a009c0050a8615fc7ed802b0c16105415788870049001e002800b06f20f04563848f2482051c1bb829f005615fc1688291286600dc00384e922b2005c0ac400b800a004c015829f02ee0d1c29d8015003a0dac9208311001605f44b88bb910f900760048013002a154c14f802b1f6a) (q (ReplayFast.packedGroup 2 0xac5c793291682092a004c007000a24bc07d885e80030014000829f125200ac07c907b29fa14ec0058011054620b4153829d15be002400683ed24e64e3c2bd8b270032024a004c005005603e400882a7053e03540038001125200240074011800a002c000829f005614ec1ab80d5000e24a4007cbc92655) (ReplayFast.packedGroup 1 0x15a001442f800108fa09d2000c29f012e0014003805b000e00240008003053e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33159 : (runProg 6 (evenMask 217) (s33159,get4 s33159 0) p33159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h64 h76 h80 h88 h102 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124) u127 127)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33159 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u81 81),(R (R Z5503 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6486 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z174,Z4802,Z174,Z174⟩,⟨Z1146,Z5980,Z1146,Z1146⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6696,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u63 (R u39 Z2795 39) 63),(R (R Z7483 u16 16) u80 80),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z354,(R (R Z4968 u12 12) u76 76),Z354,Z354⟩,⟨Z1327,Z6146,Z1327,Z1327⟩,⟨Z2199,(R Z6838 u64 64),Z2199,Z2199⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7645 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5231,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,(R (R Z5581 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1789 u33 33),(R Z6532 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2644,(R (R Z7417 u16 16) u80 80),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4856 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,Z6020,Z1190,Z1190⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6761,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨(R u40 Z2846 40),(R Z7503 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5019 u12 12) u76 76),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1356,(R Z6188 u88 88),Z1356,Z1356⟩,⟨Z2233,Z6870,Z2233,Z2233⟩,⟨Z3209,(R Z7679 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z721 u80 80),Z5328,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,Z6362,Z1500,Z1500⟩,⟨Z2473,Z7138,Z2473,Z2473⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),(R (R Z5702 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1824 40),Z6576,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2676 u124 124),(R (R Z7438 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z284,(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),Z284,Z284⟩,⟨Z1207,Z6060,Z1207,Z1207⟩,⟨(R u109 Z2110 109),(R Z6794 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2907 49),Z7535,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z491,(R (R Z5085 u60 60) u124 124),Z491,Z491⟩,⟨Z1391,Z6240,Z1391,Z1391⟩,⟨Z2269,(R (R Z6944 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3319,(R Z7722 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z5370 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1532 93),Z6408,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z7212,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4749 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,(R (R Z5866 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1847,Z6644,Z1847,Z1847⟩,⟨(R Z2757 u38 38),(R (R Z7457 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4945 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1224,Z6108,Z1224,Z1224⟩,⟨Z2171,Z6815,Z2171,Z2171⟩,⟨Z2990,Z7586,Z2990,Z2990⟩⟩,⟨⟨Z531,(R (R Z5190 u60 60) u124 124),Z531,Z531⟩,⟨Z1415,Z6288,Z1415,Z1415⟩,⟨(R u109 Z2320 109),Z7050,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z7790 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z958 u17 17),Z5425,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1581 93),(R Z6446 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3806,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z992,Z5522,Z992,Z992⟩,⟨(R (R Z1735 u33 33) u38 38),Z6496,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u113 Z2603 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z183,(R (R Z4810 u60 60) u124 124),Z183,Z183⟩,⟨Z1152,Z5988,Z1152,Z1152⟩,⟨(R u102 Z1960 102),Z6725,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2817,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u40 Z360 40),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1342,Z6156,Z1342,Z1342⟩,⟨(R Z2214 u47 47),Z6843,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7653 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5255 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z7091,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,Z5611,Z1008,Z1008⟩,⟨Z1811,Z6544,Z1811,Z1811⟩,⟨Z2651,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z247,(R (R Z4891 u60 60) u124 124),Z247,Z247⟩,⟨Z1194,Z6030,Z1194,Z1194⟩,⟨(R u39 Z1996 39),(R (R Z6779 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2853,(R Z7508 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z6196,Z1360,Z1360⟩,⟨Z2238,Z6875,Z2238,Z2238⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7688,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z750 u47 47),Z5336,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1504 29),Z6376,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7154,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4734 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),(R (R Z5747 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,Z6586,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4923 u12 12) u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1211,Z6068,Z1211,Z1211⟩,⟨(R u109 Z2122 109),Z6800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z7552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z503,(R (R Z5112 u60 60) u124 124),Z503,Z503⟩,⟨Z1395,Z6252,Z1395,Z1395⟩,⟨(R (R Z2291 u76 76) u124 124),Z6952,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3328,(R Z7740 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z923,Z5380,Z923,Z923⟩,⟨(R u93 Z1536 93),Z6416,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2523 49),Z7245,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4770,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5956,Z1114,Z1114⟩,⟨Z1854,Z6658,Z1854,Z1854⟩,⟨(R u102 Z2770 102),(R (R Z7469 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z331,(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124),Z331,Z331⟩,⟨(R u93 Z1286 93),Z6116,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R Z6822 u88 88),Z2180,Z2180⟩,⟨(R Z2994 u124 124),Z7601,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z554,Z5197,Z554,Z554⟩,⟨Z1440,(R (R Z6300 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z7066,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3413,Z7818,Z3413,Z3413⟩⟩,⟨⟨Z967,Z5432,Z967,Z967⟩,⟨(R u93 Z1593 93),(R Z6456 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),(R Z7308 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z996,(R (R Z5539 u60 60) u124 124),Z996,Z996⟩,⟨(R u102 Z1750 102),Z6510,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2613 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z190,Z4816,Z190,Z190⟩,⟨Z1160,Z5996,Z1160,Z1160⟩,⟨(R u102 Z1970 102),(R (R Z6733 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2836 u103 103),Z7492,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z5002 u12 12) u76 76),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1347,Z6172,Z1347,Z1347⟩,⟨Z2220,Z6850,Z2220,Z2220⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7667 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z671,(R (R Z5310 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1492 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z7103,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,(R (R Z5647 u60 60) u124 124),Z1019,Z1019⟩,⟨(R Z1815 u97 97),Z6554,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2660,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4901 u60 60) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1198 u88 88),(R (R Z6042 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R u39 Z2037 39) 40),(R (R Z6783 u16 16) u80 80),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨Z2868,Z7512,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5052 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z6210,Z1369,Z1369⟩,⟨Z2242,(R Z6883 u64 64),Z2242,Z2242⟩,⟨Z3310,Z7699,Z3310,Z3310⟩⟩,⟨⟨(R Z772 u80 80),Z5342,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),Z6386,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),(R Z7162 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4738 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,Z6594,Z1832,Z1832⟩,⟨(R u113 Z2714 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4931 u12 12) u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1215,Z6080,Z1215,Z1215⟩,⟨Z2146,(R Z6805 u64 64),Z2146,Z2146⟩,⟨Z2953,(R Z7569 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5145 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1407,Z6260,Z1407,Z1407⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z6981 u64 64) u88 88),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3339,(R Z7765 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5405 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6428,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2527 49),(R Z7282 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3649⟩⟩,⟨⟨⟨Z160,Z4785,Z160,Z160⟩,⟨Z1128,Z5964,Z1128,Z1128⟩,⟨Z1864,Z6666,Z1864,Z1864⟩,⟨Z2775,(R (R Z7474 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z343,(R (R Z4955 u12 12) u76 76),Z343,Z343⟩,⟨(R u93 Z1299 93),(R Z6124 u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,(R Z6826 u88 88),Z2185,Z2185⟩,⟨(R Z2998 u124 124),(R Z7622 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z558,(R (R Z5205 u60 60) u124 124),Z558,Z558⟩,⟨(R Z1460 u76 76),(R (R Z6308 u16 16) u80 80),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2329,(R (R Z7071 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3430,Z7833,Z3430,Z3430⟩⟩,⟨⟨Z972,Z5466,Z972,Z972⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6468 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2575,Z7346,Z2575,Z2575⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3849,Z35,Z35⟩,⟨Z1000,Z5573,Z1000,Z1000⟩,⟨(R u102 Z1756 102),Z6520,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2617 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,(R (R Z4823 u60 60) u124 124),Z194,Z194⟩,⟨Z1172,Z6012,Z1172,Z1172⟩,⟨(R (R u102 Z1974 102) u104 104),Z6737,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2840,Z7498,Z2840,Z2840⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1352,Z6180,Z1352,Z1352⟩,⟨Z2224,Z6864,Z2224,Z2224⟩,⟨Z3195,(R Z7674 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z714,Z5321,Z714,Z714⟩,⟨(R u93 Z1496 93),(R Z6354 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z7112 u88 88),Z2435,Z2435⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,Z5694,Z1029,Z1029⟩,⟨Z1820,Z6562,Z1820,Z1820⟩,⟨Z2667,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4909 u12 12) u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1203,Z6050,Z1203,Z1203⟩,⟨(R u40 Z2050 40),(R (R Z6788 u16 16) u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7530 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z466,Z5074,Z466,Z466⟩,⟨Z1386,Z6224,Z1386,Z1386⟩,⟨Z2253,(R (R Z6935 u16 16) u80 80),Z2253,Z2253⟩,⟨(R Z3314 u127 127),Z7716,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z883,Z5359,Z883,Z883⟩,⟨(R u93 Z1528 93),Z6396,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4744 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1836 40),Z6632,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2734,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4938 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1219,Z6092,Z1219,Z1219⟩,⟨Z2156,Z6811,Z2156,Z2156⟩,⟨Z2978,(R Z7574 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z511 u76 76),Z5176,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1411,Z6276,Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R Z7008 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3355,(R Z7781 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z934 u81 81),Z5413,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1567 29),Z6438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3692⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4794,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1142 u88 88),(R (R Z5972 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1868,Z6680,Z1868,Z1868⟩,⟨(R u102 Z2779 102),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4962 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1317,Z6134,Z1317,Z1317⟩,⟨Z2189,Z6830,Z2189,Z2189⟩,⟨Z3041,(R Z7638 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R Z562 u76 76),Z5212,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z6316 u16 16) u80 80),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3460,(R Z7842 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z983 u81 81),(R (R Z5491 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6478 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z7369 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3797,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,(R (R Z5506 u60 60) u124 124),Z989,Z989⟩,⟨Z1712,(R Z6488 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z177,Z4803,Z177,Z177⟩,⟨(R Z1147 u88 88),(R Z5982 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6704,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u63 Z2796 63),(R (R Z7484 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z356,(R (R Z4975 u12 12) u76 76),Z356,Z356⟩,⟨Z1335,Z6148,Z1335,Z1335⟩,⟨Z2203,Z6839,Z2203,Z2203⟩,⟨(R Z3049 u124 124),(R Z7646 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5232 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z7082,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3857,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z5588,Z1005,Z1005⟩,⟨Z1799,Z6534,Z1799,Z1799⟩,⟨Z2647,(R (R Z7419 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z4862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,Z6022,Z1191,Z1191⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z6764 u16 16) u80 80),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2847,(R Z7505 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z406,(R (R Z5036 u12 12) u76 76),Z406,Z406⟩,⟨Z1357,Z6190,Z1357,Z1357⟩,⟨Z2235,Z6872,Z2235,Z2235⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7681 u64 64) u88 88),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z722,Z5329,Z722,Z722⟩,⟨(R u29 Z1501 29),Z6366,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u104 104),Z7141,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3547⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R Z1037 u88 88),(R (R Z5714 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1825 40),Z6578,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2678 u124 124),(R (R Z7440 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z285,(R (R Z4919 u12 12) u76 76),Z285,Z285⟩,⟨Z1208,Z6062,Z1208,Z1208⟩,⟨(R u109 Z2115 109),Z6796,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R Z7538 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z492,Z5092,Z492,Z492⟩,⟨Z1392,Z6242,Z1392,Z1392⟩,⟨Z2270,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2270,Z2270⟩,⟨Z3320,Z7723,Z3320,Z3320⟩⟩,⟨⟨(R Z907 u17 17),Z5376,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1533 93),Z6410,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),(R Z7232 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,(R (R Z5869 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1848,Z6648,Z1848,Z1848⟩,⟨(R u102 Z2763 102),(R (R Z7459 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z321,(R (R Z4946 u12 12) u76 76),Z321,Z321⟩,⟨Z1226,(R (R Z6110 u16 16) u80 80),Z1226,Z1226⟩,⟨Z2176,(R Z6817 u64 64),Z2176,Z2176⟩,⟨Z2991,Z7588,Z2991,Z2991⟩⟩,⟨⟨(R Z536 u12 12),Z5193,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1418,(R (R Z6294 u16 16) u80 80),Z1418,Z1418⟩,⟨(R u109 Z2321 109),Z7057,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R Z7793 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z959 u17 17),Z5427,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1582 93),(R Z6450 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,Z5528,Z993,Z993⟩,⟨(R Z1736 u33 33),Z6500,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2604 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z186,Z4811,Z186,Z186⟩,⟨Z1154,Z5990,Z1154,Z1154⟩,⟨(R u102 Z1967 102),Z6726,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2820,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4995 u12 12) u76 76),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1344,Z6158,Z1344,Z1344⟩,⟨Z2217,Z6844,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7654 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5265 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),(R Z7095 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,(R (R Z5614 u60 60) u124 124),Z1009,Z1009⟩,⟨(R (R Z1812 u97 97) u103 103),Z6546,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2652 u60 60),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z255,Z4894,Z255,Z255⟩,⟨(R Z1195 u88 88),Z6034,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z6780 u16 16) u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u40 Z2856 40),(R Z7509 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5045 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z6198,Z1362,Z1362⟩,⟨Z2239,(R Z6877 u64 64),Z2239,Z2239⟩,⟨Z3304,Z7691,Z3304,Z3304⟩⟩,⟨⟨Z767,(R (R Z5337 u60 60) u124 124),Z767,Z767⟩,⟨(R u29 Z1505 29),Z6378,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7156,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4735 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),(R (R Z5750 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z1829 40),Z6588,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2705 u61 61),(R (R Z7444 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4925 u12 12) u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1212,Z6074,Z1212,Z1212⟩,⟨(R u109 Z2128 109),Z6801,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z7556 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z504,(R (R Z5124 u60 60) u124 124),Z504,Z504⟩,⟨Z1396,Z6254,Z1396,Z1396⟩,⟨(R (R Z2292 u76 76) u124 124),Z6965,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3331,Z7748,Z3331,Z3331⟩⟩,⟨⟨Z924,Z5399,Z924,Z924⟩,⟨(R u29 Z1554 29),Z6422,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R Z7256 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1117,Z5958,Z1117,Z1117⟩,⟨Z1858,Z6660,Z1858,Z1858⟩,⟨(R u102 Z2772 102),(R (R Z7470 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z332,(R (R Z4950 u12 12) u76 76),Z332,Z332⟩,⟨(R u93 Z1287 93),Z6118,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R Z6823 u88 88),Z2182,Z2182⟩,⟨(R Z2995 u124 124),(R Z7604 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z555,Z5198,Z555,Z555⟩,⟨Z1441,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1441,Z1441⟩,⟨(R u109 Z2325 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,Z7821,Z3417,Z3417⟩⟩,⟨⟨Z968,(R (R Z5440 u60 60) u124 124),Z968,Z968⟩,⟨Z1606,(R Z6458 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R Z7332 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,Z5545,Z997,Z997⟩,⟨(R u102 Z1751 102),Z6512,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2614 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4820,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1165,Z6004,Z1165,Z1165⟩,⟨(R (R u102 Z1971 102) u104 104),Z6734,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7494,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z5005 u12 12) u76 76),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1348,(R (R Z6174 u16 16) u80 80),Z1348,Z1348⟩,⟨Z2221,Z6851,Z2221,Z2221⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7668 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z5313,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z7106 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5650 u60 60) u124 124),Z1023,Z1023⟩,⟨(R (R Z1817 u97 97) u103 103),Z6556,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2661,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4904 u12 12) u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1199 u88 88),(R (R Z6044 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R u39 Z2038 39) 40),(R (R Z6784 u16 16) u80 80),(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨Z2871,Z7516,Z2871,Z2871⟩⟩,⟨⟨Z455,(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),Z455,Z455⟩,⟨Z1370,Z6216,Z1370,Z1370⟩,⟨Z2243,(R (R Z6886 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R Z3311 u124 124) u127 127),Z7703,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5349 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1509 29),Z6388,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2496 49),(R Z7169 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4739 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z5839,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,Z6596,Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z294,(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),Z294,Z294⟩,⟨Z1216,Z6086,Z1216,Z1216⟩,⟨Z2150,(R Z6806 u88 88),Z2150,Z2150⟩,⟨Z2965,(R Z7571 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z5154 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1408,Z6268,Z1408,Z1408⟩,⟨(R u109 Z2313 109),Z6987,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R Z7768 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z931 u81 81),Z5408,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1564 29),Z6432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z7284,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3651⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4787,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1138,Z5966,Z1138,Z1138⟩,⟨(R Z1865 u104 104),Z6668,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u102 Z2776 102),(R (R Z7475 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z347,(R (R Z4956 u12 12) u76 76),Z347,Z347⟩,⟨(R Z1304 u81 81),Z6128,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2186,(R Z6827 u88 88),Z2186,Z2186⟩,⟨Z2999,(R Z7629 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u76 76),Z5206,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z6310 u16 16) u80 80),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R Z7836 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z979,Z5467,Z979,Z979⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6470 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z7351,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3850,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,(R (R Z5574 u60 60) u124 124),Z1001,Z1001⟩,⟨(R Z1762 u97 97),Z6522,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2626,(R (R Z7413 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4835 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1174,Z6014,Z1174,Z1174⟩,⟨(R u102 Z1975 102),Z6741,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2841,(R Z7500 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5010 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1353,Z6182,Z1353,Z1353⟩,⟨Z2229,Z6865,Z2229,Z2229⟩,⟨Z3205,(R Z7675 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R Z718 u80 80),Z5323,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1497 93),(R Z6356 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u40 Z2446 40),(R Z7114 u88 88),(R u40 Z2446 40),(R u40 Z2446 40)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R (R Z5695 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1821,Z6564,Z1821,Z1821⟩,⟨Z2670,(R (R Z7434 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z281,(R (R Z4910 u12 12) u76 76),Z281,Z281⟩,⟨Z1204,Z6052,Z1204,Z1204⟩,⟨(R u40 (R Z2056 u38 38) 40),(R (R Z6789 u16 16) u80 80),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7532,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z476,Z5078,Z476,Z476⟩,⟨Z1388,Z6228,Z1388,Z1388⟩,⟨(R Z2263 u60 60),(R (R Z6937 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7718,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z894,(R (R Z5360 u60 60) u124 124),Z894,Z894⟩,⟨(R u93 Z1529 93),(R Z6398 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4745 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u81 81),(R (R Z5854 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u40 Z1837 40),Z6636,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2749,(R (R Z7454 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4939 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1220,Z6094,Z1220,Z1220⟩,⟨Z2159,Z6812,Z2159,Z2159⟩,⟨Z2979,(R Z7575 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z512,Z5181,Z512,Z512⟩,⟨Z1412,Z6278,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z7017,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,Z7782,Z3357,Z3357⟩⟩,⟨⟨Z936,(R (R Z5415 u60 60) u124 124),Z936,Z936⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6440,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2532 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3694⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4795,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1143 u88 88),Z5974,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1869 u104 104),Z6690,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u102 Z2780 102),(R (R Z7479 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1321,Z6136,Z1321,Z1321⟩,⟨Z2191,Z6833,Z2191,Z2191⟩,⟨Z3045,(R Z7639 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5219 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z6321 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3462⟩,⟨⟨(R Z984 u81 81),(R (R Z5496 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1654 u88 88),(R Z6480 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2586 49),Z7377,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z990,(R (R Z5518 u60 60) u124 124),Z990,Z990⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z6490 u64 64) u88 88),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u49 Z2591 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z179,Z4808,Z179,Z179⟩,⟨Z1148,(R Z5984 u88 88),Z1148,Z1148⟩,⟨(R u102 Z1956 102),(R (R Z6716 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u39 Z2797 39),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u40 Z357 40),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1336,Z6152,Z1336,Z1336⟩,⟨Z2205,Z6841,Z2205,Z2205⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7648 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5244 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R Z7083 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,Z5592,Z1006,Z1006⟩,⟨Z1800,Z6536,Z1800,Z1800⟩,⟨(R Z2649 u60 60),(R (R Z7421 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4864,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,Z6024,Z1192,Z1192⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6773,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨(R u40 Z2850 40),(R Z7506 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z6192,Z1358,Z1358⟩,⟨Z2236,(R Z6873 u64 64),Z2236,Z2236⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7682 u88 88),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5330,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1502 29),Z6368,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7143,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),(R (R Z5735 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1826,Z6580,Z1826,Z1826⟩,⟨(R Z2679 u124 124),(R (R Z7441 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4921 u12 12) u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1209,Z6064,Z1209,Z1209⟩,⟨(R u109 Z2116 109),Z6797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z7546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,(R (R Z5099 u60 60) u124 124),Z495,Z495⟩,⟨Z1393,Z6244,Z1393,Z1393⟩,⟨Z2273,Z6948,Z2273,Z2273⟩,⟨Z3323,Z7734,Z3323,Z3323⟩⟩,⟨⟨Z920,Z5378,Z920,Z920⟩,⟨(R u93 Z1534 93),Z6412,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7235 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4765 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,Z5874,Z1108,Z1108⟩,⟨Z1852,(R Z6652 u64 64),Z1852,Z1852⟩,⟨Z2764,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z328,(R (R Z4947 u12 12) u76 76),Z328,Z328⟩,⟨(R u29 Z1255 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,(R Z6819 u88 88),Z2177,Z2177⟩,⟨Z2992,Z7591,Z2992,Z2992⟩⟩,⟨⟨Z550,Z5194,Z550,Z550⟩,⟨Z1424,(R (R Z6296 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z7059,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R Z7795 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z960 u17 17),(R (R Z5428 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1590 93),(R Z6452 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z994,(R (R Z5529 u60 60) u124 124),Z994,Z994⟩,⟨(R (R Z1737 u33 33) u38 38),Z6506,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2605 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4814,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1155,Z5992,Z1155,Z1155⟩,⟨(R u102 Z1968 102),Z6729,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7489 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z365,(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),Z365,Z365⟩,⟨Z1345,Z6162,Z1345,Z1345⟩,⟨Z2218,(R Z6847 u64 64),Z2218,Z2218⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7655 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5300 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7098,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1017,(R (R Z5635 u60 60) u124 124),Z1017,Z1017⟩,⟨(R (R Z1813 u97 97) u103 103),Z6548,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2653 u60 60),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z261,(R (R Z4895 u60 60) u124 124),Z261,Z261⟩,⟨(R Z1196 u88 88),Z6036,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R u39 Z2035 39) 40),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨(R u40 Z2859 40),(R Z7510 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1365,Z6200,Z1365,Z1365⟩,⟨Z2240,(R Z6880 u64 64),Z2240,Z2240⟩,⟨Z3305,(R Z7696 u64 64),Z3305,Z3305⟩⟩,⟨⟨Z768,Z5338,Z768,Z768⟩,⟨(R u29 Z1506 29),Z6380,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7157 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4736 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,(R (R Z5776 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u40 Z1830 40),Z6590,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2708 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4926 u12 12) u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1213,Z6076,Z1213,Z1213⟩,⟨(R Z2133 u97 97),Z6802,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2946,(R Z7567 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z505,(R (R Z5135 u60 60) u124 124),Z505,Z505⟩,⟨Z1400,Z6256,Z1400,Z1400⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6973 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3335,Z7755,Z3335,Z3335⟩⟩,⟨⟨Z926,(R (R Z5400 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1555 29),Z6424,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),(R Z7264 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3644⟩⟩,⟨⟨⟨Z139,Z4774,Z139,Z139⟩,⟨Z1119,Z5960,Z1119,Z1119⟩,⟨Z1859,Z6662,Z1859,Z1859⟩,⟨Z2773,(R (R Z7472 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z334,(R (R Z4952 u12 12) u76 76),Z334,Z334⟩,⟨(R u93 Z1292 93),Z6120,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,(R Z6824 u88 88),Z2183,Z2183⟩,⟨(R Z2996 u124 124),Z7612,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z556,Z5202,Z556,Z556⟩,⟨Z1444,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1444,Z1444⟩,⟨(R u109 Z2326 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,(R Z7822 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z969,Z5460,Z969,Z969⟩,⟨Z1617,(R Z6460 u88 88),Z1617,Z1617⟩,⟨(R u113 Z2557 113),(R Z7336 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,Z5547,Z998,Z998⟩,⟨Z1753,Z6516,Z1753,Z1753⟩,⟨(R u113 Z2615 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z192 u76 76),Z4821,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1167,Z6006,Z1167,Z1167⟩,⟨(R (R u102 Z1972 102) u104 104),Z6735,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7495,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z380,(R (R Z5006 u12 12) u76 76),Z380,Z380⟩,⟨Z1349,(R (R Z6176 u16 16) u80 80),Z1349,Z1349⟩,⟨Z2222,(R Z6855 u64 64),Z2222,Z2222⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7671 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z5316,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),Z6350,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),(R Z7107 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1024,(R (R Z5660 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1818,Z6558,Z1818,Z1818⟩,⟨Z2664,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z275,(R (R Z4905 u12 12) u76 76),Z275,Z275⟩,⟨Z1200,Z6046,Z1200,Z1200⟩,⟨(R u40 (R u39 Z2039 39) 40),(R (R Z6786 u16 16) u80 80),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨Z2877,Z7517,Z2877,Z2877⟩⟩,⟨⟨Z459,Z5057,Z459,Z459⟩,⟨Z1376,Z6218,Z1376,Z1376⟩,⟨Z2244,(R (R Z6932 u16 16) u80 80),Z2244,Z2244⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7704 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z5353,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1510 29),Z6392,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2499 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4740 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R Z6598 u64 64),Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,(R (R Z4935 u12 12) u76 76),Z300,Z300⟩,⟨Z1217,Z6088,Z1217,Z1217⟩,⟨Z2151,Z6808,Z2151,Z2151⟩,⟨(R Z2968 u60 60),(R Z7572 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z509 u76 76),Z5174,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1409,Z6270,Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z6990,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z7776,Z3352,Z3352⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5409 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1565 29),Z6434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z7290,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3684⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4788,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1139,Z5968,Z1139,Z1139⟩,⟨(R Z1866 u104 104),(R Z6670 u64 64),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u102 Z2777 102),(R (R Z7476 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4959 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1307,Z6130,Z1307,Z1307⟩,⟨Z2187,(R (R Z6828 u64 64) u88 88),Z2187,Z2187⟩,⟨(R u63 Z3018 63),(R Z7634 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z560 u76 76),Z5208,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z6312 u16 16) u80 80),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,(R Z7839 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z980,Z5469,Z980,Z980⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6472 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R Z7352 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3852,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5577,Z1002,Z1002⟩,⟨Z1765,Z6524,Z1765,Z1765⟩,⟨Z2628,(R (R Z7414 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z218,(R (R Z4846 u60 60) u124 124),Z218,Z218⟩,⟨Z1186,Z6016,Z1186,Z1186⟩,⟨(R (R u102 Z1976 102) u104 104),Z6742,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u40 Z2843 40),(R Z7501 u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5017 u12 12) u76 76),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1354,Z6184,Z1354,Z1354⟩,⟨Z2230,(R Z6868 u64 64),Z2230,Z2230⟩,⟨Z3207,(R (R Z7677 u64 64) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5324 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1498 93),Z6358,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7117 u64 64) u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,Z5696,Z1031,Z1031⟩,⟨Z1822,(R Z6566 u64 64),Z1822,Z1822⟩,⟨Z2673,(R (R Z7435 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4915 u12 12) u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1205,(R Z6054 u88 88),Z1205,Z1205⟩,⟨(R u45 Z2084 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7533,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z478,Z5083,Z478,Z478⟩,⟨Z1389,(R (R Z6236 u16 16) u80 80),Z1389,Z1389⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6939 u16 16) u80 80),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3316 u124 124),Z7719,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z904 u17 17),Z5367,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1530 93),(R Z6402 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),(R Z7203 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4747 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z5857 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1838,Z6638,Z1838,Z1838⟩,⟨Z2752,(R (R Z7455 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4941 u12 12) u76 76),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1221,Z6096,Z1221,Z1221⟩,⟨Z2162,Z6813,Z2162,Z2162⟩,⟨Z2982,(R (R Z7577 u64 64) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z524,(R (R Z5184 u60 60) u124 124),Z524,Z524⟩,⟨Z1413,Z6280,Z1413,Z1413⟩,⟨(R u109 Z2318 109),Z7022,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,Z7785,Z3359,Z3359⟩⟩,⟨⟨Z941,Z5420,Z941,Z941⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6442,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2549 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3697⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4796 u60 60) u124 124),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1144 u88 88),Z5976,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1870 u104 104),Z6692,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2782,(R (R Z7481 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4964 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,Z6142,Z1322,Z1322⟩,⟨Z2197,Z6834,Z2197,Z2197⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7641 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z564,Z5224,Z564,Z564⟩,⟨(R u29 Z1474 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3465⟩,⟨⟨(R Z985 u81 81),Z5499,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6482 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z7383,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z991,Z5521,Z991,Z991⟩,⟨(R (R Z1734 u33 33) u38 38),Z6494,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u113 Z2602 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z180,Z4809,Z180,Z180⟩,⟨Z1149,Z5986,Z1149,Z1149⟩,⟨(R u102 Z1957 102),Z6718,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7486 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z359,(R (R Z4980 u12 12) u76 76),Z359,Z359⟩,⟨Z1341,Z6154,Z1341,Z1341⟩,⟨Z2209,Z6842,Z2209,Z2209⟩,⟨(R Z3051 u127 127),(R (R Z7651 u64 64) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5245,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7086,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,(R (R Z5605 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1801,Z6542,Z1801,Z1801⟩,⟨(R Z2650 u60 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z244,(R (R Z4886 u60 60) u124 124),Z244,Z244⟩,⟨Z1193,(R Z6026 u64 64),Z1193,Z1193⟩,⟨(R u39 Z1993 39),Z6774,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u40 Z2852 40),(R Z7507 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z429,(R (R Z5040 u12 12) u76 76),Z429,Z429⟩,⟨Z1359,Z6194,Z1359,Z1359⟩,⟨Z2237,Z6874,Z2237,Z2237⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7684 u64 64) u88 88),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5334,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1503 29),Z6374,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2484 u80 80),(R Z7144 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4733 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1039,(R (R Z5740 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1827,Z6584,Z1827,Z1827⟩,⟨(R Z2680 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z287,(R (R Z4922 u12 12) u76 76),Z287,Z287⟩,⟨Z1210,Z6066,Z1210,Z1210⟩,⟨(R u109 Z2121 109),Z6799,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z7547,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,Z5100,Z502,Z502⟩,⟨Z1394,(R Z6246 u88 88),Z1394,Z1394⟩,⟨Z2279,Z6950,Z2279,Z2279⟩,⟨Z3327,Z7735,Z3327,Z3327⟩⟩,⟨⟨Z921,(R (R Z5379 u60 60) u124 124),Z921,Z921⟩,⟨(R u93 Z1535 93),Z6414,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z7243,Z2522,Z2522⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4768,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,Z5954,Z1111,Z1111⟩,⟨Z1853,Z6656,Z1853,Z1853⟩,⟨(R u102 Z2768 102),(R (R Z7468 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z329,(R (R Z4948 u12 12) u76 76),Z329,Z329⟩,⟨(R u93 Z1281 93),Z6114,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,(R Z6820 u88 88),Z2178,Z2178⟩,⟨(R Z2993 u124 124),(R Z7596 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z551,Z5196,Z551,Z551⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z6298 u16 16) u80 80),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2323 109),Z7061,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3408,(R Z7796 u64 64),Z3408,Z3408⟩⟩,⟨⟨(R Z962 u17 17),Z5429,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1591 93),(R Z6454 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,Z5538,Z995,Z995⟩,⟨(R u102 Z1749 102),Z6508,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2612 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4815,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1158,Z5994,Z1158,Z1158⟩,⟨(R u102 Z1969 102),(R Z6730 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2835 u127 127),Z7490,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z5000 u12 12) u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1346,Z6164,Z1346,Z1346⟩,⟨Z2219,Z6849,Z2219,Z2219⟩,⟨Z3158,(R (R Z7659 u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5307 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7101,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,(R (R Z5644 u60 60) u124 124),Z1018,Z1018⟩,⟨(R (R Z1814 u97 97) u103 103),Z6552,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2654 u60 60),(R (R (R Z7427 u16 16) u80 80) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4898 u60 60) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1197 u88 88),Z6038,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R (R Z6782 u16 16) u80 80),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨Z2867,(R (R Z7511 u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z6208,Z1368,Z1368⟩,⟨Z2241,(R Z6882 u64 64),Z2241,Z2241⟩,⟨Z3306,Z7698,Z3306,Z3306⟩⟩,⟨⟨(R Z771 u80 80),Z5340,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1507 29),Z6384,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z7158,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4737 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z5777,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1831 40),Z6592,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2713 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4927 u12 12) u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1214,Z6078,Z1214,Z1214⟩,⟨Z2136,Z6803,Z2136,Z2136⟩,⟨Z2952,(R Z7568 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R Z506 u76 76),Z5136,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1406,Z6258,Z1406,Z1406⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6975 u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3337,(R Z7758 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z927,Z5404,Z927,Z927⟩,⟨(R u29 Z1556 29),Z6426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z7278,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z4784,Z141,Z141⟩,⟨Z1127,Z5962,Z1127,Z1127⟩,⟨Z1860,Z6664,Z1860,Z1860⟩,⟨(R u102 Z2774 102),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z340,(R (R Z4954 u12 12) u76 76),Z340,Z340⟩,⟨(R u93 Z1293 93),(R Z6122 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,(R Z6825 u88 88),Z2184,Z2184⟩,⟨Z2997,Z7618,Z2997,Z2997⟩⟩,⟨⟨Z557,Z5204,Z557,Z557⟩,⟨Z1450,(R (R Z6306 u16 16) u80 80),Z1450,Z1450⟩,⟨(R u109 Z2328 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,(R Z7831 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z971,(R (R Z5461 u60 60) u124 124),Z971,Z971⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6466 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z7344,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3847,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z999,Z5568,Z999,Z999⟩,⟨(R u102 Z1755 102),Z6518,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2616 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z193 u76 76),Z4822,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1170,Z6008,Z1170,Z1170⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6736 u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7496,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5008 u12 12) u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1350,Z6178,Z1350,Z1350⟩,⟨Z2223,Z6863,Z2223,Z2223⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7673 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z5317,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z6352,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R Z7109 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R (R Z5669 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u40 Z1819 40),Z6560,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2666,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z276,(R (R Z4906 u12 12) u76 76),Z276,Z276⟩,⟨Z1202,Z6048,Z1202,Z1202⟩,⟨(R u40 (R u39 Z2040 39) 40),(R (R Z6787 u16 16) u80 80),(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7525,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z465,(R (R Z5070 u60 60) u124 124),Z465,Z465⟩,⟨Z1380,Z6220,Z1380,Z1380⟩,⟨Z2247,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2247,Z2247⟩,⟨(R (R Z3313 u124 124) u127 127),Z7714,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z776,Z5357,Z776,Z776⟩,⟨(R u93 Z1527 93),Z6394,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7191 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4741 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1835 40),Z6630,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2731,(R (R Z7451 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z308,(R (R Z4937 u12 12) u76 76),Z308,Z308⟩,⟨Z1218,Z6090,Z1218,Z1218⟩,⟨Z2152,Z6809,Z2152,Z2152⟩,⟨(R Z2970 u60 60),(R Z7573 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z510,(R (R Z5175 u60 60) u124 124),Z510,Z510⟩,⟨Z1410,Z6272,Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z7004,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,Z7778,Z3353,Z3353⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5412 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6436,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2530 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3691⟩⟩,⟨⟨⟨Z164,Z4789,Z164,Z164⟩,⟨Z1140,(R (R Z5970 u16 16) u80 80),Z1140,Z1140⟩,⟨(R Z1867 u104 104),Z6676,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2778,(R (R Z7477 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4960 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1310,Z6132,Z1310,Z1310⟩,⟨Z2188,Z6829,Z2188,Z2188⟩,⟨(R Z3023 u60 60),(R Z7637 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z561 u76 76),Z5209,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z6314 u16 16) u80 80),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3456,(R Z7841 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z981,(R (R Z5470 u60 60) u124 124),Z981,Z981⟩,⟨Z1639,(R Z6476 u88 88),Z1639,Z1639⟩,⟨(R u49 Z2578 49),Z7364,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R (R Z5578 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u39 Z1770 39),Z6528,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2640,(R (R Z7416 u16 16) u80 80),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z221 65),Z4855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,Z6018,Z1187,Z1187⟩,⟨(R u40 (R u39 Z1978 39) 40),Z6743,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨Z2844,(R Z7502 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1355,(R Z6186 u88 88),Z1355,Z1355⟩,⟨Z2232,Z6869,Z2232,Z2232⟩,⟨Z3208,(R Z7678 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z720 u80 80),Z5327,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1499 93),Z6360,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2467,(R Z7136 u64 64),Z2467,Z2467⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1035,(R (R Z5699 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u40 Z1823 40),Z6574,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2675 u124 124),(R (R Z7437 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4917 u12 12) u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1206,(R Z6056 u88 88),Z1206,Z1206⟩,⟨(R Z2107 u33 33),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2895 49),Z7534,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z483 u12 12),Z5084,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1390,Z6238,Z1390,Z1390⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6942 u16 16) u80 80),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3317,Z7721,Z3317,Z3317⟩⟩,⟨⟨(R Z905 u17 17),Z5369,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1531 93),(R Z6404 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z7210,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1099,(R (R Z5863 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1846,Z6640,Z1846,Z1846⟩,⟨(R Z2755 u38 38),(R (R Z7456 u16 16) u80 80),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4942 u12 12) u76 76),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1223,Z6106,Z1223,Z1223⟩,⟨Z2164,Z6814,Z2164,Z2164⟩,⟨Z2989,Z7582,Z2989,Z2989⟩⟩,⟨⟨Z525,(R (R Z5187 u60 60) u124 124),Z525,Z525⟩,⟨Z1414,Z6284,Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R Z7026 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3366,(R Z7786 u64 64),Z3366,Z3366⟩⟩,⟨⟨(R Z957 u17 17),Z5421,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1580 93),Z6444,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3706⟩⟩,⟨⟨⟨Z173,Z4799,Z173,Z173⟩,⟨(R Z1145 u88 88),Z5978,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,Z6694,Z1871,Z1871⟩,⟨Z2787,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z353,(R (R Z4967 u12 12) u76 76),Z353,Z353⟩,⟨Z1323,Z6144,Z1323,Z1323⟩,⟨Z2198,Z6835,Z2198,Z2198⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7643 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z618,Z5225,Z618,Z618⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6326 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2356 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨(R Z986 u81 81),(R (R Z5500 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6484 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7386,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33159 ok33159)
