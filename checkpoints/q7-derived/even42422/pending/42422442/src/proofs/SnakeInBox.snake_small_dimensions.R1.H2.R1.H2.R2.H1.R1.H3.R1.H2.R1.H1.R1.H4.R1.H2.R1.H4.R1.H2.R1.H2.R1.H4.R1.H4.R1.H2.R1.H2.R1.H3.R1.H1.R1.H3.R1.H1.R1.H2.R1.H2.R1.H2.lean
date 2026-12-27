import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s21193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11677319203) (lf 57349) (lf 57349)) (node (lf 91276186993368266130636814) (lf 16107044942) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 936861435992506508) (lf 16845684774) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129722695761)) (node (node (lf 4899282953) (lf 116559171977256) (lf 4899282953) (lf 4899282953)) (node (lf 6936804533563976614036) (lf 7896026214343152943150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843415) (lf 13959651408) (lf 1843415) (lf 1843415)) (lf 16443580601)) (node (node (lf 188435) (lf 1144019866924638272) (lf 188435) (lf 188435)) (node (lf 1564827) (lf 1130534357481406472) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 6789077437138304417806) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195173)) (node (node (lf 88859811120685952352403462) (lf 11543363628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1130500273425743892) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 16375513196) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 1597579) (lf 14228414548) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715618958) (lf 139654083887216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434569) (lf 16845766704) (lf 62127843434569) (lf 62127843434569)) (lf 7986896979)) (node (node (lf 9887652997285959254020) (lf 918841537910636588) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93696104703966975552176150) (lf 7896125303430559924288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 16375832692) (lf 1827019) (lf 1827019)) (lf 139105000128732)) (node (node (lf 1261038683465875464) (lf 117660831105102) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107765) (lf 828747552983023628) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 96767089967126) (lf 1990885) (lf 1990885)) (lf 3244337)) (node (node (lf 31338833174537) (lf 131953073193006) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 828747553654112278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175145161) (lf 3457387))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849709) (lf 954873077803057192) (lf 132503030849709) (lf 132503030849709)) (node (lf 102158438002440724053245970) (lf 936856485035114564) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980549845)) (node (node (lf 5301723143) (lf 1008901984982138926) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 9298122895628379537484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 6493992579054663139336) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 1288081174635397134) (lf 1144037461594194016) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362592303) (lf 10403020812) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 114360215797796) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 11611234443) (lf 12214452278) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 792723704772952100) (lf 57729259970569) (lf 57729259970569)) (lf 110016824881924623630630988) (lf 3277173))) (node (node (node (lf 4764852231) (lf 963877533110681628) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 1144052852273938472) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 1044943975603830854) (lf 65426781003799) (lf 65426781003799)) (lf 16577880279)) (node (node (lf 3557007381) (lf 1144021519816441908) (lf 3557007381) (lf 3557007381)) (node (lf 12953526453) (lf 747682759421771784) (lf 12953526453) (lf 12953526453)) (node (lf 8523620447) (lf 8560226073697495678984) (lf 8523620447) (lf 8523620447)) (lf 3244303)) (node (node (lf 1351717) (lf 11543085096) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 1044920335231418382) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449944167) (lf 127555697705016) (lf 7449944167) (lf 7449944167)) (lf 3211601)) (node (node (lf 90673421238059478307602444) (lf 116561655005256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638077641) (lf 1130504672680280102) (lf 15638077641) (lf 15638077641)) (lf 140203907735727) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12215148598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 123159530176596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139655) (lf 1130512369932877872) (lf 44535523139655) (lf 44535523139655)) (lf 13577312605488510795824)) (node (node (lf 109960357789828) (lf 131952334995496) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 900815588220796974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745097) (lf 1130534363923857512) (lf 1745097) (lf 1745097)) (lf 2056315)) (node (node (lf 5838921751) (lf 1080973874818842696) (lf 5838921751) (lf 5838921751)) (node (lf 2056371) (lf 10402988040) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 114358739402766) (lf 15101321425) (lf 15101321425)) (lf 3162407)) (node (node (lf 819750800901554310) (lf 131952938975276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943860034904130) (lf 936833944576983060) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9076870068535266164902) (lf 3514795))) (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (node (lf 35737416622125) (lf 7527046286976412385308) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 1130512370469748792) (lf 62128917192777) (lf 62128917192777)) (lf 9224480056519836713138)) (node (node (lf 112711552835723) (lf 1008900885470511148) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669491) (lf 963880277192065096) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 78074452492296) (lf 2056403) (lf 2056403)) (lf 2089087)) (node (node (lf 1269907) (lf 963886874261880899) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 891797947766325260) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 8560226081394077073430) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 26940786647049) (lf 105565196386356) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035937878814244998) (lf 936833944711200790) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449960523) (lf 3309933))) (node (node (node (lf 11074117765) (lf 774708756574732316) (lf 11074117765) (lf 11074117765)) (node (lf 131954281685164) (lf 1135017065582231592) (lf 131954281685164) (lf 131954281685164)) (node (lf 1744981) (lf 107762542280772) (lf 1744981) (lf 1744981)) (lf 16443416757)) (node (node (lf 9597698182) (lf 819754099167117364) (lf 9597698182) (lf 9597698182)) (node (lf 31339772813353) (lf 9372026969911710318676) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305037) (lf 6789149491433807593480) (lf 15101305037) (lf 15101305037)) (lf 3449251)) (node (node (lf 15033958556) (lf 1144052854756982908) (lf 15033958556) (lf 15033958556)) (node (lf 516151) (lf 747682759824424974) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 8560081975002093977638) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 1417261) (lf 131953610063926) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 882795697320525860) (lf 128106595147973) (lf 128106595147973)) (lf 69826572574767) (lf 3277175))) (node (node (node (lf 9597689991) (lf 1144000075715338268) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 1130534361642156102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114783927)) (node (node (lf 46732801187861) (lf 954863187500105782) (lf 46732801187861) (lf 46732801187861)) (node (lf 516147) (lf 828747552714588168) (lf 516147) (lf 516147)) (node (lf 778327) (lf 9127690248) (lf 778327) (lf 778327)) (lf 3391773)) (node (node (lf 88255274414894044026257412) (lf 13690830888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575609) (lf 1071941932995690510) (lf 12953575609) (lf 12953575609)) (node (lf 7986864231) (lf 8560226106682844512324) (lf 7986864231) (lf 7986864231)) (lf 3391829)) (node (node (lf 103915728511117) (lf 138551887888456) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560226109437932765320) (lf 1130512369261789222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9372026984762366017710) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (node (lf 131403519221927) (lf 123159664394326) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 1130531061630828592) (lf 43435743043599) (lf 43435743043599)) (lf 132506789224625)) (node (node (lf 1006739467) (lf 139648916504616) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 7896125296833490157620) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 130852286480492) (lf 761939) (lf 761939)) (lf 2072827)) (node (node (lf 117657878806662) (lf 954875282128011340) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227824150015983770) (lf 698139315498287116) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 101165002326036) (lf 843877) (lf 843877)) (lf 3326247)) (node (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 1098963531162615828) (lf 125907840344261) (lf 125907840344261)) (lf 13282160193960349040680) (lf 3260771))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 1080958476085461032) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 1130534360702631992) (lf 132506252353737) (lf 132506252353737)) (lf 68727329300533)) (node (node (lf 774704907278172292) (lf 1135014320024813612) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 8855401035659521736776) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 7674512142180183867400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544365527102)) (node (node (lf 1279072875734867980) (lf 1144030862041055299) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 6789149506826970382372) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 57727112224777) (lf 117659824472116) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 137998776500246) (lf 44535120453701) (lf 44535120453701)) (lf 68727060930667) (lf 3244399))) (node (node (node (lf 13221798021) (lf 864776894858919964) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 1080976068271767592) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 1098986071620747332) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2023543)) (node (node (lf 95667109314694) (lf 918833290969448500) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655849) (lf 1130480481410842632) (lf 3825655849) (lf 3825655849)) (node (lf 16980353237) (lf 6789194527430081380360) (lf 16980353237) (lf 16980353237)) (lf 3178761)) (node (node (lf 1335331) (lf 95667980976156) (lf 1335331) (lf 1335331)) (node (lf 1040447) (lf 828747553117241358) (lf 1040447) (lf 1040447)) (node (lf 6778560549) (lf 101166210285606) (lf 6778560549) (lf 6778560549)) (lf 3211591)) (node (node (lf 59926403964941) (lf 112163071557696) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638012103) (lf 90170356236324) (lf 15638012103) (lf 15638012103)) (lf 69826438291535) (lf 3375485))) (node (node (node (lf 10134610055) (lf 98966985670696) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 9298059827641410191404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650839) (lf 1044949473161969744) (lf 16577650839) (lf 16577650839)) (lf 140204310192311)) (node (node (lf 117110136348821) (lf 1135007169977540662) (lf 117110136348821) (lf 117110136348821)) (node (lf 11585104751533025017898) (lf 891797947497889800) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321431) (lf 6125057699778824273932) (lf 15101321431) (lf 15101321431)) (lf 3522845)) (node (node (lf 1026919682631049378) (lf 16107044904) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953526449) (lf 10403037198) (lf 12953526449) (lf 12953526449)) (node (lf 7986798631) (lf 8560226107782356140102) (lf 7986798631) (lf 7986798631)) (lf 3408215)) (node (node (lf 846771849111306380) (lf 117661435084876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 91269867864102) (lf 13758980235) (lf 13758980235)) (lf 1144045712696983726) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 13690830915) (lf 1335431) (lf 1335431)) (node (lf 7010555477762724118670) (lf 131956428636256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1130534360165761072) (lf 1712209) (lf 1712209)) (lf 132507124760752)) (node (node (lf 1155085) (lf 819749701120606252) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 918834384776822838) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810635) (lf 2056300) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 1543675913) (lf 1135019269370642508) (lf 1543675913) (lf 1543675913)) (node (lf 4362575901) (lf 738675560435449868) (lf 4362575901) (lf 4362575901)) (node (lf 942147) (lf 9932996628) (lf 942147) (lf 942147)) (lf 3457327)) (node (node (lf 57727112241189) (lf 11677581358) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 738675561106538518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282160193960214593576) (lf 3211625))) (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681343016) (lf 1135002771930857512) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 131956429430984) (lf 12349300792) (lf 131956429430984) (lf 131956429430984)) (lf 13724904574675183108148)) (node (node (lf 7527046286980775231620) (lf 819750800632234030) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7010591510958326464662) (lf 963882476215320652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 7674521149379438624776) (lf 8389402717) (lf 8389402717)) (lf 9408965512754617893054)) (node (node (lf 157234323701774) (lf 1080981571400237142) (lf 157234323701774) (lf 157234323701774)) (node (lf 16980091053) (lf 1071941932861472780) (lf 16980091053) (lf 16980091053)) (node (lf 1597603) (lf 8560081973902582349860) (lf 1597603) (lf 1597603)) (lf 3350935)) (node (node (lf 57728185999369) (lf 139650057355316) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 1130538756467507222) (lf 44535120453641) (lf 44535120453641)) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 2617319431) (lf 107212853329948) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 1080980466318344232) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 13154345028) (lf 134704470204565) (lf 134704470204565)) (lf 69826975162455)) (node (node (lf 7748434236364146507923) (lf 1008905283517022260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 1130484879457419272) (lf 4362543145) (lf 4362543145)) (node (lf 16980353181) (lf 7674728314962298044424) (lf 16980353181) (lf 16980353181)) (lf 3178765)) (node (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 891797947900542990) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 101166881374256) (lf 16443547845) (lf 16443547845)) (lf 3162443)) (node (node (lf 59926403915789) (lf 131954281152576) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 16845668388) (lf 114912455598217) (lf 114912455598217)) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 13355901063) (lf 109955995164712) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 9371864818334892130348) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255893) (lf 1098992668690514000) (lf 15101255893) (lf 15101255893)) (lf 2023657)) (node (node (lf 954862087049461892) (lf 963875879145463872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 1044920334828765192) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297)) (lf 3473695)) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 738675560972320788) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 127557308317776) (lf 15638257863) (lf 15638257863)) (lf 3391835)) (node (node (lf 61026184060967) (lf 139651667968076) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 1098969578946330662) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946225) (lf 1597480))))) (node (node (node (node (node (lf 90117) (lf 11678277678) (lf 90117) (lf 90117)) (node (lf 91277957880799342247591950) (lf 16912449614) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 990906280989769868) (lf 1130504673351368752) (lf 990906280989769868) (lf 990906280989769868)) (lf 62129722695729)) (node (node (lf 9740205152082650513412) (lf 116561319460904) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857885867424759972) (lf 9297978763947629002798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761481) (lf 16846028880) (lf 1761481) (lf 1761481)) (lf 2007225)) (node (node (lf 450583) (lf 918844288233209928) (lf 450583) (lf 450583)) (node (lf 2056383) (lf 1098963530357309448) (lf 2056383) (lf 2056383)) (node (lf 193520556818512) (lf 82472901722126) (lf 193520556818512) (lf 193520556818512)) (lf 3227941)) (node (node (lf 100617059360903) (lf 116559775957036) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 1130504671472320532) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 16509747308) (lf 16577781959) (lf 16577781959)) (lf 3408225))) (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 139654889193596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 882806692436803640) (lf 62128917192783) (lf 62128917192783)) (lf 16577880275)) (node (node (lf 9887797121270128132100) (lf 94568939372588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407757334) (lf 9298077853035035983936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 16846323828) (lf 2056415) (lf 2056415)) (lf 139105000128700)) (node (node (lf 153935386165268) (lf 131948912164899) (lf 153935386165268) (lf 153935386165268)) (node (lf 4094009373) (lf 1130504670935449612) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 101165136543766) (lf 1876163) (lf 1876163)) (lf 3309873)) (node (node (lf 57728185999399) (lf 138550143057966) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023044231) (lf 1130511268676403222) (lf 127008023044231) (lf 127008023044231)) (lf 1080992019110461640) (lf 3195245))) (node (node (node (lf 11074084997) (lf 17046683715) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607919) (lf 963880277192015912) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309199059) (lf 1130517868833275972) (lf 16309199059) (lf 16309199059)) (lf 16980549813)) (node (node (lf 5301985295) (lf 1135002774548742190) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 9298239989218691383372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 6789140484234552836104) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 15101075613) (lf 1144037459110920259) (lf 15101075613) (lf 15101075613)) (node (lf 532543) (lf 16845471756) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 127554355527716) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 11745452171) (lf 116560447045686) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 1130500274499485732) (lf 57729796874249) (lf 57729796874249)) (lf 110016382146554406048989228) (lf 3309941))) (node (node (node (lf 2617434119) (lf 1134992876326379548) (lf 2617434119) (lf 2617434119)) (node (lf 64324987412501) (lf 7527055302971760164908) (lf 64324987412501) (lf 64324987412501)) (node (lf 65427317907527) (lf 1130531063107223622) (lf 65427317907527) (lf 65427317907527)) (lf 16577880247)) (node (node (lf 5704491029) (lf 864791194952532022) (lf 5704491029) (lf 5704491029)) (node (lf 516157) (lf 1130494775062216712) (lf 516157) (lf 516157)) (node (lf 794719) (lf 936823496532164616) (lf 794719) (lf 794719)) (lf 3375385)) (node (node (lf 29140078370853) (lf 11677319208) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 1130531059349127182) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 12348915768) (lf 7986815079) (lf 7986815079)) (lf 3244369)) (node (node (lf 97318390292645) (lf 117661166649416) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399305) (lf 882796796832153638) (lf 14027399305) (lf 14027399305)) (lf 140203773485231) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 131955623329876) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028331806791) (lf 936845489918836784) (lf 61028331806791) (lf 61028331806791)) (lf 132507192074449)) (node (node (lf 109960357789828) (lf 131954482479144) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424645268) (lf 918829986730311726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843401) (lf 1130537662458789992) (lf 1843401) (lf 1843401)) (lf 1024123)) (node (node (lf 118209782145171) (lf 1135017070347386952) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 16845438984) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 82473304375316) (lf 1843421) (lf 1843421)) (lf 3211559)) (node (node (lf 1035927981531652258) (lf 138550008840236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 1044920335634071572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1908841) (lf 3162467))) (node (node (node (lf 872488965) (lf 14362001475) (lf 872488965) (lf 872488965)) (node (lf 62125695688749) (lf 783720896249823272) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226540220488) (lf 1044936279022436408) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2007157)) (node (node (lf 95118293049477) (lf 1080958479508570156) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 1080973869248528456) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 6124985639985762959368) (lf 1728667) (lf 1728667)) (lf 69826975227999)) (node (node (lf 1269899) (lf 1008922877850550356) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 1130512367516958732) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 114359276273686) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 57727649128485) (lf 109963242962996) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 1130517865746268182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 109412288176133265261412394) (lf 3342701))) (node (node (node (lf 13221601413) (lf 783715955829489692) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1144024264971190312) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 138001863508036) (lf 64327135158293) (lf 64327135158293)) (lf 139104664461525)) (node (node (lf 95667109314694) (lf 864790095440904244) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 9372081013107238862932) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 7674593206973476683784) (lf 16980386013) (lf 16980386013)) (lf 3482023)) (node (node (lf 15033958556) (lf 1144052852273938499) (lf 15033958556) (lf 15033958556)) (node (lf 8523341879) (lf 1130494775464869902) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 96768163708966) (lf 7315693605) (lf 7315693605)) (lf 3227973)) (node (node (lf 26941055131685) (lf 138550679928886) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399367) (lf 891802896575283236) (lf 14027399367) (lf 14027399367)) (lf 62129856700463) (lf 3449251))) (node (node (node (lf 10134560903) (lf 94560953106467) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 819749695416352812) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 1130537660177088582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16577781943)) (node (node (lf 117108525670547) (lf 963870386754863158) (lf 117108525670547) (lf 117108525670547)) (node (lf 516139) (lf 1130504670667014152) (lf 516139) (lf 516139)) (node (lf 8523604047) (lf 135249057988616) (lf 8523604047) (lf 8523604047)) (lf 3440925)) (node (node (lf 125906229502117) (lf 639016) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 1130534357884059662) (lf 12953575601) (lf 12953575601)) (node (lf 7449927751) (lf 936856481880997956) (lf 7449927751) (lf 7449927751)) (lf 3424597)) (node (node (lf 6936768500368374268044) (lf 139651399532616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 1130517866820010022) (lf 5302231115) (lf 5302231115)) (lf 1080995317913796782) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 13423108168) (lf 1597573) (lf 1597573)) (node (lf 131404458762415) (lf 131955757547606) (lf 131404458762415) (lf 131404458762415)) (node (lf 61028197556239) (lf 96767426002992) (lf 61028197556239) (lf 61028197556239)) (lf 132507124957392)) (node (node (lf 5033287691) (lf 783720904101576748) (lf 5033287691) (lf 5033287691)) (node (lf 65424767508519) (lf 8855355988668131672116) (lf 65424767508519) (lf 65424767508519)) (node (lf 778323) (lf 138004682096748) (lf 778323) (lf 778323)) (lf 2089211)) (node (node (lf 117659959222418) (lf 954875284275494988) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548349) (lf 666609718919331852) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 7305793440084505690132) (lf 876647) (lf 876647)) (lf 3391789)) (node (node (lf 26940786663461) (lf 105564793733166) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 1130537656821645332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 108807456308923179341512744) (lf 3309923))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 1409392645) (lf 1409392645)) (node (lf 62125695672361) (lf 1135001672419213352) (lf 62125695672361) (lf 62125695672361)) (node (lf 123159329734856) (lf 1098979474550980664) (lf 123159329734856) (lf 123159329734856)) (lf 68727329169461)) (node (node (lf 918820095354028164) (lf 1144008874291871788) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 100617327796375) (lf 8855446071655795523656) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 81372987424776) (lf 1810525) (lf 1810525)) (lf 1148555360443678910)) (node (node (lf 10478164998020038557708) (lf 1144030866671910996) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12685058205) (lf 1130531059214909452) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 8560036937906308562980) (lf 1925283) (lf 1925283)) (lf 3391803)) (node (node (lf 31339370061833) (lf 123157382692916) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259987013) (lf 1130534358420930582) (lf 57729259987013) (lf 57729259987013)) (lf 68726792478797) (lf 3285391))) (node (node (node (lf 1105927) (lf 900827138327379996) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 1135019264605519912) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 1130537660042870852) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 69826975260759)) (node (node (lf 1543675923) (lf 954862087988478004) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542185) (lf 698136016694919176) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 8560081958509419560968) (lf 14832803997) (lf 14832803997)) (lf 3211529)) (node (node (lf 303139) (lf 100066027552796) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 1130504671069667342) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 114360350015526) (lf 16443580645) (lf 16443580645)) (lf 3227975)) (node (node (lf 26941055082509) (lf 12885540928) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 1071946881670430756) (lf 13490512009) (lf 13490512009)) (lf 69826438094895) (lf 3391869))) (node (node (node (lf 11208351879) (lf 100066497314856) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 918828887218683948) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 1130531063778312272) (lf 122609976533143) (lf 122609976533143)) (lf 9372058511608756486326)) (node (node (lf 810733704834072708) (lf 1144014371850010678) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564861) (lf 1130512367248523272) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 6493992581253686394892) (lf 17114603743) (lf 17114603743)) (lf 3359007)) (node (node (lf 1026915284114751620) (lf 16912449576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 869299194305118384) (lf 16845488142) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 936857581392625734) (lf 6912794663) (lf 6912794663)) (lf 3424599)) (node (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 137999850242086) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 10469531676)))) (node (node (node (node (lf 1597575) (lf 13691805772) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 138553498501216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 1130537658700693552) (lf 53331750412365) (lf 53331750412365)) (lf 132506722107568)) (node (node (lf 42333143932939) (lf 900827139401121836) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424633159703) (lf 1135007169977630774) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 1130537662861443182) (lf 2056413) (lf 2056413)) (lf 14020088513050675347516)) (node (node (lf 3825393685) (lf 1144026466477916236) (lf 3825393685) (lf 3825393685)) (node (lf 8389140541) (lf 747682759690207244) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 90170020102166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506479)) (node (node (lf 31339370061863) (lf 116559910174766) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 747682760361295894) (lf 1630279) (lf 1630279)) (lf 132506789404873) (lf 3228009))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (node (lf 91882494649641645491191848) (lf 900818886352863272) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1728595) (lf 16845832248) (lf 1728595) (lf 1728595)) (lf 16443662549)) (node (node (lf 918828892453707908) (lf 918829992434565166) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651925158) (lf 1080976068271784012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 8559964864919107715080) (lf 6510321693) (lf 6510321693)) (lf 3162371)) (node (node (lf 157236471185422) (lf 1135024762163740739) (lf 157236471185422) (lf 157236471185422)) (node (lf 16980091037) (lf 1098963530625744908) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 96768029491236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425)) (node (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 10403102742) (lf 57729259986953) (lf 57729259986953)) (lf 62129722466349) (lf 3482023))) (node (node (node (lf 4764803079) (lf 954852741669879836) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 1135023662652096552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 16845930564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826975031351)) (node (node (lf 1220629) (lf 1135006073083625524) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 698140414741495816) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 107761266884616) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 1368227) (lf 123155772080156) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 1130512367651176462) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 114361021104176) (lf 16443547813) (lf 16443547813)) (lf 3293515)) (node (node (lf 90673421238059478307651620) (lf 139650862661696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 792724804284579878) (lf 15638012101) (lf 15638012101)) (lf 132507192090799) (lf 3506557))) (node (node (node (lf 13356032135) (lf 109964249595944) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 9371900847131911159852) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150857) (lf 1130537660848177232) (lf 14430150857) (lf 14430150857)) (lf 16577798329)) (node (node (lf 7822230220957683957892) (lf 1008911876090257472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 1130531058946473992) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 101164465455116) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490079)) (node (node (lf 30239724216359) (lf 100067101294636) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 1130493676355878932) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 13959528528) (lf 15638257831) (lf 15638257831)) (lf 3440987)) (node (node (lf 61026184060943) (lf 14227767374) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1130537658029604902) (lf 59928551661581) (lf 59928551661581)) (lf 62129856913489) (lf 11544059948))))) (node (node (node (node (node (lf 286725) (lf 13087653934) (lf 286725) (lf 286725)) (node (lf 91277957943850287122169870) (lf 17046683726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990904631520952460) (lf 882802294390292528) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129722499121)) (node (node (lf 9195012228) (lf 123156241842216) (lf 9195012228) (lf 9195012228)) (node (lf 9002857885867424759956) (lf 9371765740242601426990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239497) (lf 138004279427176) (lf 15101239497) (lf 15101239497)) (lf 1908921)) (node (node (lf 712727) (lf 109964249645128) (lf 712727) (lf 712727)) (node (lf 1466539) (lf 1130537656016338952) (lf 1466539) (lf 1466539)) (node (lf 193520556802128) (lf 96766553096206) (lf 193520556802128) (lf 193520556802128)) (lf 3309861)) (node (node (lf 127005875364007) (lf 117659287601196) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 891797948303196180) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 3440993))) (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 900805692213231644) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1130511270958104632) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243)) (node (node (lf 95118293049483) (lf 107213927071788) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957927) (lf 918844280381472840) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 16846340214) (lf 1826971) (lf 1826971)) (lf 139104999932092)) (node (node (lf 153935386165256) (lf 138551552344142) (lf 153935386165256) (lf 153935386165256)) (node (lf 8389107757) (lf 882790748511567884) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 7674728322658879438870) (lf 1876131) (lf 1876131)) (lf 3326259)) (node (node (lf 57727112241161) (lf 139649654702126) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789314) (lf 891797948437413910) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449976939) (lf 3244397))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607917) (lf 1008916274136809512) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309215443) (lf 1044942876092203076) (lf 16309215443) (lf 16309215443)) (lf 16443547861)) (node (node (lf 9961593105863866925062) (lf 1135014320159031342) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515577) (lf 1135023662652096590) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 90169080578056) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 1573020) (lf 1135039060579942512) (lf 1573020) (lf 1573020)) (node (lf 8523358271) (lf 1130485979371716622) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 11006738468) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 15772016811) (lf 117659958689846) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 828752501791981604) (lf 114912455614661) (lf 114912455614661)) (lf 1957999) (lf 3162487))) (node (node (node (lf 4764917767) (lf 1135014318951071772) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 7527082324569524437036) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 108862053908550) (lf 65426780905495) (lf 65426780905495)) (lf 17114783975)) (node (node (lf 5704687637) (lf 864791188510081078) (lf 5704687637) (lf 5704687637)) (node (lf 499755) (lf 792718755695558664) (lf 499755) (lf 499755)) (node (lf 6376054863) (lf 114358336749576) (lf 6376054863) (lf 6376054863)) (lf 3424537)) (node (node (lf 88255274378863047984037892) (lf 12214255656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 85221681496078) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047274567) (lf 7674737355146901635140) (lf 7047274567) (lf 7047274567)) (lf 3293523)) (node (node (lf 97318390292621) (lf 123158724870216) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 1130511269750145062) (lf 128107132035209) (lf 128107132035209)) (lf 140203773452463) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 12886237248) (lf 1138821) (lf 1138821)) (node (lf 131403519221931) (lf 138552693194836) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523106831) (lf 1130517867491098672) (lf 44535523106831) (lf 44535523106831)) (lf 132507192074417)) (node (node (lf 13422895238) (lf 138549404860456) (lf 13422895238) (lf 13422895238)) (node (lf 1499191) (lf 8855355985369596788782) (lf 1499191) (lf 1499191)) (node (lf 123159665344712) (lf 1130538761970434152) (lf 123159665344712) (lf 123159665344712)) (lf 1040507)) (node (node (lf 118209782145159) (lf 1144024269602144328) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 698136016963354636) (lf 2056363) (lf 2056363)) (node (lf 15101305041) (lf 6789149498030877360148) (lf 15101305041) (lf 15101305041)) (lf 3227943)) (node (node (lf 1035923583015338118) (lf 139649520484396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 137998642282516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129453998121) (lf 3195235))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622121) (lf 900814488306286632) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178579145) (lf 1130531062167699512) (lf 132505178579145) (lf 132505178579145)) (lf 68727329415253)) (node (node (lf 112710479093893) (lf 1080971124496269356) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505339063) (lf 1144024264971239496) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056395) (lf 7231790284410349322248) (lf 2056395) (lf 2056395)) (lf 14093884496544902529086)) (node (node (lf 1286173) (lf 1135023667417153620) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 936833944040112140) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 10067214358) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 31338833158153) (lf 12080234548) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 1044920335768289302) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943787) (lf 3162479))) (node (node (node (lf 11074183301) (lf 810737553593761820) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 954875276826345512) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 1071964473856475204) (lf 64327135043605) (lf 64327135043605)) (lf 139104664330421)) (node (node (lf 11678113930) (lf 900818892459933748) (lf 11678113930) (lf 11678113930)) (node (lf 35737953558569) (lf 85221278965768) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 8560036922513145774088) (lf 15101304989) (lf 15101304989)) (lf 3514795)) (node (node (lf 1835200) (lf 1144052856904466556) (lf 1835200) (lf 1835200)) (node (lf 516143) (lf 792718756098211854) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 7674674288259443916838) (lf 7852564549) (lf 7852564549)) (lf 3293509)) (node (node (lf 59926672416811) (lf 139650191573046) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035271) (lf 1130512369127571492) (lf 128107132035271) (lf 128107132035271)) (lf 69826438324303) (lf 3187075))) (node (node (node (lf 11208302727) (lf 94568939094056) (lf 11208302727) (lf 11208302727)) (node (lf 93089501971846011145191444) (lf 7822239236948668891180) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577650887) (lf 13288824902) (lf 16577650887) (lf 16577650887)) (lf 16577650871)) (node (node (lf 99516339626117) (lf 1008906383028650038) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007679) (lf 882790748243132424) (lf 1007679) (lf 1007679)) (node (lf 778319) (lf 6051198665889813790732) (lf 778319) (lf 778319)) (lf 3473693)) (node (node (lf 125906229436549) (lf 14362001448) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559225) (lf 1130537656418992142) (lf 12953559225) (lf 12953559225)) (node (lf 7449927719) (lf 114362363281476) (lf 7449927719) (lf 7449927719)) (lf 3539285)) (node (node (lf 846773498580123812) (lf 13690847308) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99740291179273090748661770) (lf 1044926383417786406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1144046262788374702) (lf 100066497421366)))) (node (node (node (node (lf 1138823) (lf 13423370312) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 138552827412566) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197523471) (lf 138000521330736) (lf 61028197523471) (lf 61028197523471)) (lf 132507124957360)) (node (node (lf 9597722763) (lf 878297596391964716) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508503) (lf 9298077846437966217268) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696389844770111562) (lf 138005084799084) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 2056435)) (node (node (lf 963870385950048390) (lf 1008918479804039244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 698140415009931276) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 7674728321559367811092) (lf 942183) (lf 942183)) (lf 3457325)) (node (node (lf 31338833174565) (lf 109962840309806) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 10403086356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282128667113555558440) (lf 3342691))) (node (node (node (lf 2483134469) (lf 16107044899) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 819750793317302312) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955422757064) (lf 1130537659237564472) (lf 131955422757064) (lf 131955422757064)) (lf 13724936101522781798484)) (node (node (lf 918828891447050372) (lf 1144021519279570988) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642742935) (lf 9298239987019668127816) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 7231799291609604079624) (lf 6510321749) (lf 6510321749)) (lf 1148555360443547838)) (node (node (lf 10537312397) (lf 1008923970718318659) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 85221547278348) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 91270471270436) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 57728186064937) (lf 131953475846196) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 1130537656955863062) (lf 40136939708425) (lf 40136939708425)) (lf 68726792478765) (lf 3309935))) (node (node (node (lf 1006706695) (lf 918820090991370268) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 1144026463994478632) (lf 16308936883) (lf 16308936883)) (node (lf 16443416773) (lf 1130538759554515012) (lf 16443416773) (lf 16443416773)) (lf 69826975260727)) (node (node (lf 3422740499) (lf 954870335466537012) (lf 3422740499) (lf 3422740499)) (node (lf 4362543157) (lf 1130481580922486792) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 7674674271766769500168) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 319523) (lf 109961632350236) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 882790748645785614) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 127554489745446) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 59926672416805) (lf 117660629778496) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 1130537657895387172) (lf 14027399365) (lf 14027399365)) (lf 110621361578709332567834670) (lf 3416479))) (node (node (node (lf 13355835527) (lf 105564055535656) (lf 13355835527) (lf 13355835527)) (node (lf 99517816152213) (lf 7822338316140471222316) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 138002668814416) (lf 135804116066455) (lf 135804116066455)) (lf 16577896681)) (node (node (lf 954848892909928580) (lf 900827140743299136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548467) (lf 936833943771676680) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 90169349013516) (lf 17114587351) (lf 17114587351)) (lf 3408159)) (node (node (lf 1026919682161262724) (lf 17046683688) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 698140415546802196) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 114362497499206) (lf 16040927463) (lf 16040927463)) (lf 3539287)) (node (node (lf 26941189349415) (lf 131955086458956) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 1071947981182058534) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946281) (lf 13087506460)))) (node (node (node (node (lf 1204363) (lf 1335374) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 139653010145376) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 1130538758212337712) (lf 62127843434573) (lf 62127843434573)) (lf 7986913395)) (node (node (lf 24740957888517) (lf 918828887084204067) (lf 24740957888517) (lf 24740957888517)) (node (lf 93694038668630720082395158) (lf 8265105215404137693238) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 1130538762373087342) (lf 1810587) (lf 1810587)) (lf 14020088513050675216444)) (node (node (lf 3825393673) (lf 1144026468625399884) (lf 3825393673) (lf 3825393673)) (node (lf 4094074925) (lf 1130494775330652172) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 91269531746326) (lf 1892581) (lf 1892581)) (lf 3178801)) (node (node (lf 26940786663433) (lf 117659421818926) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834058006599) (lf 1130494776001740822) (lf 47834058006599) (lf 47834058006599)) (lf 15638257865) (lf 3309929))) (node (node (node (lf 4630814725) (lf 16912449603) (lf 4630814725) (lf 4630814725)) (node (lf 11216124826914795126824) (lf 900819985864507432) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167571) (lf 891820488761327684) (lf 5839167571) (lf 5839167571)) (lf 16443662517)) (node (node (lf 1171471) (lf 918841538044854318) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 1144026463994495052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 82472499068936) (lf 6241820749) (lf 6241820749)) (lf 3187075)) (node (node (lf 157236471513110) (lf 1135024766928781398) (lf 157236471513110) (lf 157236471513110)) (node (lf 1564735) (lf 1130537656284774412) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8560118002699601379364) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 3154485291) (lf 109963377180726) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 16845553686) (lf 57729796874309) (lf 57729796874309)) (lf 68726792429613) (lf 3178869))) (node (node (node (lf 1543626759) (lf 954870333855924252) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 1135039055815114792) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 936857584546742342) (lf 1761367) (lf 1761367)) (lf 13798700558169410289718)) (node (node (lf 1946329107) (lf 1135006070465912884) (lf 1946329107) (lf 1946329107)) (node (lf 12416639157) (lf 1130485978969063432) (lf 12416639157) (lf 12416639157)) (node (lf 6510338135) (lf 7674737322161552801800) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 1400995) (lf 131951865233436) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 936833944174329870) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 127555160834096) (lf 15369543845) (lf 15369543845)) (lf 3457359)) (node (node (lf 90673421184014633310388236) (lf 112163608428616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490495625) (lf 1130500274633703462) (lf 13490495625) (lf 13490495625)) (lf 140203907735783) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 112155286634531) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915996881045) (lf 9297969756748374245422) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761493) (lf 1130538760359821392) (lf 1761493) (lf 1761493)) (lf 2023609)) (node (node (lf 954862087519248516) (lf 1080969474624847936) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564851) (lf 137997836976136) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 114358605185036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522847)) (node (node (lf 88859811084653856798556166) (lf 109962706092076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 747682760227078164) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 130855843250256) (lf 16577847527) (lf 16577847527)) (lf 3473755)) (node (node (lf 25841409253391) (lf 14362001486) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 1130538757541249062) (lf 114912724033677) (lf 114912724033677)) (lf 62129856913457) (lf 11543273516))))) (node (node (node (node (node (lf 90119) (lf 12080930868) (lf 90119) (lf 90119)) (node (lf 91277957943850287122137102) (lf 117661971955796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990906280989720716) (lf 1130511270421233712) (lf 990906280989720716) (lf 990906280989720716)) (lf 62129454063665)) (node (node (lf 109960357789828) (lf 131948911853603) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002839869819446395028) (lf 7527136368864564609070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843413) (lf 1071984265065775208) (lf 1843413) (lf 1843413)) (lf 135256306679992)) (node (node (lf 5838921751) (lf 1080973869248479267) (lf 5838921751) (lf 5838921751)) (node (lf 1466523) (lf 1130538755527983112) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 101164599672846) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 127005875298439) (lf 123156845821996) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412128261) (lf 1130512368053829652) (lf 46734412128261) (lf 46734412128261)) (lf 15503777959) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 14362001443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189365801) (lf 6641602571436743295004) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192781) (lf 891813891691561016) (lf 62128917192781) (lf 62128917192781)) (lf 16309182643)) (node (node (lf 112710479093899) (lf 954857689941966892) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107957911) (lf 8855355999663247949896) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 6493884492663606050824) (lf 1728715) (lf 1728715)) (lf 1139548161054572732)) (node (node (lf 1286299) (lf 139651063988302) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 1130511268005314572) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 8560172038198548529174) (lf 1925351) (lf 1925351)) (lf 3375413)) (node (node (lf 31339370061861) (lf 100067638165556) (lf 31339370061861) (lf 31339370061861)) (node (lf 963880284776317062) (lf 1130512368188047382) (lf 963880284776317062) (lf 963880284776317062)) (lf 7315742795) (lf 3260781))) (node (node (node (lf 10000375941) (lf 89620666974236) (lf 10000375941) (lf 10000375941)) (node (lf 131954281685166) (lf 1080973869248479272) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430134419) (lf 1130531062973005892) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 95667109314694) (lf 1144009973803499566) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953558581) (lf 9298239993616737894484) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 6494001586253917896712) (lf 8389369885) (lf 8389369885)) (lf 3416479)) (node (node (lf 1835164) (lf 1144046259834699888) (lf 1835164) (lf 1835164)) (node (lf 4228309039) (lf 738675560569667598) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 6789194543922755797030) (lf 7852630117) (lf 7852630117)) (lf 3178821)) (node (node (lf 8633859947400709554314) (lf 123157516910646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 1130504672546062372) (lf 13490512069) (lf 13490512069)) (lf 69826572574799) (lf 3252619))) (node (node (node (lf 4765048839) (lf 1144003926019784732) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 8855247897879028072492) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996332616565440534) (lf 138001997725766) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17114783959)) (node (node (lf 29139004465157) (lf 918834390481076278) (lf 29139004465157) (lf 29139004465157)) (node (lf 1007677) (lf 1130500272620437512) (lf 1007677) (lf 1007677)) (node (lf 8523604055) (lf 127552476479496) (lf 8523604055) (lf 8523604055)) (lf 3375389)) (node (node (lf 88255274414891845003001860) (lf 13422362664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047669808) (lf 137998239629326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047274535) (lf 108864805060676) (lf 7047274535) (lf 7047274535)) (lf 3375445)) (node (node (lf 97318390243469) (lf 131954818023496) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 891803996086911014) (lf 15638012041) (lf 15638012041)) (lf 1144046262788374758) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 12885450816) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 139652204838996) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028331806735) (lf 1044931880975925296) (lf 61028331806735) (lf 61028331806735)) (lf 132507191877809)) (node (node (lf 13422895236) (lf 138551552344104) (lf 13422895236) (lf 13422895236)) (node (lf 31339772796967) (lf 1080959575597367342) (lf 31339772796967) (lf 31339772796967)) (node (lf 778333) (lf 16846225512) (lf 778333) (lf 778333)) (lf 1007723)) (node (node (lf 100065692762246) (lf 112163272900684) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056347) (lf 1130481581190922252) (lf 2056347) (lf 2056347)) (node (lf 1843409) (lf 6789194534027151147028) (lf 1843409) (lf 1843409)) (lf 3309863)) (node (node (lf 1035927981061849222) (lf 98967723868206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 1130534358286712852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13282160193960349040712) (lf 3228003))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 918828887084204072) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353741) (lf 138001058201656) (lf 132506252353741) (lf 132506252353741)) (lf 68727329415221)) (node (node (lf 112711552966797) (lf 1135001675037114412) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 8855392028460266979400) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 7305577260705321746440) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 1279072875734867988) (lf 1144030864524427348) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 16980123837) (lf 1130517865075179532) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 6494001601647080685604) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 57728185999397) (lf 116560312827956) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 1130531059885998102) (lf 1646665) (lf 1646665)) (lf 1126030764498567338) (lf 3211631))) (node (node (node (lf 13221666949) (lf 819744752848519196) (lf 13221666949) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 963882476215304232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879364) (lf 1130534361507938372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9298262528114529304756)) (node (node (lf 11678113926) (lf 900827139937992756) (lf 11678113926) (lf 11678113926)) (node (lf 4362543159) (lf 698134917183275016) (lf 4362543159) (lf 4362543159)) (node (lf 14832804045) (lf 91268592222216) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 15033958556) (lf 94568469331996) (lf 15033958556) (lf 15033958556)) (node (lf 8523341871) (lf 1130500273023090702) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 8560118003799113007142) (lf 7852564517) (lf 7852564517)) (lf 3162439)) (node (node (lf 24741897609229) (lf 109964048269376) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 1044925283906158628) (lf 114912455614601) (lf 114912455614601)) (lf 69826438324271) (lf 3219847))) (node (node (node (lf 13355786375) (lf 107213926793256) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 9371765739143089799212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 16845946950) (lf 14430036119) (lf 14430036119)) (lf 140204310421687)) (node (node (lf 117108525670533) (lf 1135007172595253302) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 1130511267736879112) (lf 417835) (lf 417835)) (node (lf 1040479) (lf 6493920523659648335884) (lf 1040479) (lf 1040479)) (lf 3490077)) (node (node (lf 810742502000967812) (lf 15033172008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559217) (lf 1130538755930636302) (lf 12953559217) (lf 12953559217)) (node (lf 7986798663) (lf 127556503011396) (lf 7986798663) (lf 7986798663)) (lf 3359063)) (node (node (lf 846773498580123788) (lf 116561923440716) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15772262603) (lf 1130531060959739942) (lf 15772262603) (lf 15772262603)) (lf 1144046262788341934) (lf 131954482479139)))) (node (node (node (node (lf 1204359) (lf 13691543628) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 139652339056726) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1071953478740197424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1085498367650955440)) (node (node (lf 7453250302387237781643) (lf 810742501865848876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 900819986267308086) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 1269868) (lf 1827037) (lf 1827037)) (lf 2056427)) (node (node (lf 117659959222406) (lf 1080976073842098252) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575917) (lf 1130485979237498892) (lf 4362575917) (lf 4362575917)) (node (lf 942187) (lf 7674737328758622568468) (lf 942187) (lf 942187)) (lf 3440943)) (node (node (lf 22542605918217) (lf 112161863598126) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 16845537300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282160193960348811304) (lf 3178857))) (node (node (node (lf 4630618117) (lf 16107462768) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446953) (lf 900815587817930792) (lf 62126769446953) (lf 62126769446953)) (node (lf 131956429430988) (lf 1130538758749208632) (lf 131956429430988) (lf 131956429430988)) (lf 13724936101522781798452)) (node (node (lf 918828892453707914) (lf 810743601377476654) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968320663) (lf 9372026963314640552008) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 7305586267904576503816) (lf 6510321741) (lf 6510321741)) (lf 1148555359906676926)) (node (node (lf 8117414155484147122316) (lf 1008923977362178134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 137998105411596) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 6789194542823244169252) (lf 1990819) (lf 1990819)) (lf 3522875)) (node (node (lf 57727649128457) (lf 138550545711156) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 1107970730551590934) (lf 57729796874311) (lf 57729796874311)) (lf 68727060930637) (lf 3408241))) (node (node (node (lf 1543577607) (lf 918841536836894748) (lf 1543577607) (lf 1543577607)) (node (lf 12282388627) (lf 131948912164904) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 13154607172) (lf 14295802005) (lf 14295802005)) (lf 65428660084791)) (node (node (lf 10134659219) (lf 963869282075697204) (lf 10134659219) (lf 10134659219)) (node (lf 3825639465) (lf 698139315229851656) (lf 3825639465) (lf 3825639465)) (node (lf 14832738461) (lf 101164197019656) (lf 14832738461) (lf 14832738461)) (lf 3326217)) (node (node (lf 417827) (lf 116558702215196) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 1130511268139532302) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 8560118009296671146032) (lf 15638241445) (lf 15638241445)) (lf 3342663)) (node (node (lf 59926672416781) (lf 123158187999296) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 11007123492) (lf 128107132035269) (lf 128107132035269)) (lf 110620845065368920025317422) (lf 3441021))) (node (node (node (lf 11208417415) (lf 109955994943523) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 8265060173910305767468) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1130534362313244752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023669)) (node (node (lf 954862087519248530) (lf 918839882200670272) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548459) (lf 1130517864806744072) (lf 1548459) (lf 1548459)) (node (lf 139653010940118) (lf 6494001588452941152268) (lf 139653010940118) (lf 139653010940118)) (lf 3440927)) (node (node (lf 8412526040113556504708) (lf 95669054717996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1130485979774369812) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 127556637229126) (lf 16577798375) (lf 16577798375)) (lf 3359067)) (node (node (lf 26941189316623) (lf 138552156323916) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1130534359494672422) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946257) (lf 1335336)))) (node (node (node (node (lf 1335435) (lf 1597518) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 138554572243056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412361) (lf 11812429872) (lf 53331750412361) (lf 53331750412361)) (lf 7852679219)) (node (node (lf 42334217805837) (lf 918828892922937388) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 9372080996614564446262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 16846274670) (lf 1827027) (lf 1827027)) (lf 14020088513050138345532)) (node (node (lf 3825377289) (lf 116561319460942) (lf 3825377289) (lf 3825377289)) (node (lf 4094074909) (lf 792718755963994124) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 6789194535126662774806) (lf 1925349) (lf 1925349)) (lf 3211569)) (node (node (lf 57727649128487) (lf 123156980039726) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217785703672605851654) (lf 1130500273559961622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175145189) (lf 3342697))) (node (node (node (lf 9463472261) (lf 16913031292) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 918844280247222312) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 1130512371275055172) (lf 5704933395) (lf 5704933395)) (lf 139104664576213)) (node (node (lf 5301723147) (lf 954858789453594670) (lf 5301723147) (lf 5301723147)) (node (lf 9076626847213796245654) (lf 8855401037858544992332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 6125057697579801018376) (lf 8389369941) (lf 8389369941)) (lf 3227907)) (node (node (lf 157236471513102) (lf 1144031961552699459) (lf 157236471513102) (lf 157236471513102)) (node (lf 4362592311) (lf 1130538755796418572) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 101166076067876) (lf 7315726437) (lf 7315726437)) (lf 3473729)) (node (node (lf 11745468587) (lf 112162400469046) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 747687708499165220) (lf 44535120437257) (lf 44535120437257)) (lf 68726792233005) (lf 3195253))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579237) (lf 1144046255204073512) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 1130517868967493702) (lf 65426781003847) (lf 65426781003847)) (lf 17114783987)) (node (node (lf 29139004465171) (lf 1144013272338382900) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 738675560167014408) (lf 12953526455) (lf 12953526455)) (node (lf 6510338127) (lf 108860778528776) (lf 6510338127) (lf 6510338127)) (lf 3162383)) (node (node (lf 1466531) (lf 138548935098396) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 1130517865209397262) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 114361557975096) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 90673421238059478307651596) (lf 13422411848) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 828753601303609382) (lf 128106595131529) (lf 128106595131529)) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 1122313) (lf 112163272884264) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 819750794927980590) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255881) (lf 13959913552) (lf 15101255881) (lf 15101255881)) (lf 2007273)) (node (node (lf 1237015) (lf 1135012667535679552) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 1071941932593037320) (lf 1564843) (lf 1564843)) (node (lf 193520556818524) (lf 6051207674188580175886) (lf 193520556818524) (lf 193520556818524)) (lf 3178789)) (node (node (lf 88859811120682653817520134) (lf 112161729380396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 1130494775867523092) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 135253889826896) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 61026049777679) (lf 15033172046) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989769924) (lf 11141341222) (lf 990906280989769924) (lf 990906280989769924)) (lf 62129856716849) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p21193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39442c942b182b60ac23b4c7d50ed10e361ba838c9c9305540bf40bb82aa39dc0ff80ba9b6f056c6db47cb82aa39223b9c7730f961dea6dbc2af1b6d370e2a185610bfa164a158c58505611e7e03d8dc28daf1b5c3cf85929d131e7c36b4e878c06164a3d7c7110a361ce43ca43d180f20f4223ac37f00f211d41d5478d8b4a175c28d87af0f9e1e326f6c4e11bd93a1630685a29d0704b4740c35f02891e8e3e787a29cff153422686388dbf1f3436f47b18f8e1ec273ec1d70a920fec3aa4e7b8e1208f272ec55508ae3972398c7e10e620bc273cc331051139de2b58415073d39d61488e5e9ce701040434e7182b636da737c66d057d37860ad8de0872f0df41cb4e6d8082021270fc03f01091c2670f87089c9b00fc043457182aa15c23aac5a50b850f462bc837f07a23932387c3770536119472f870f0ea9197e32f853a9cd70dc4123474d8f9e1e3428d418f82b6063a360c6c10e991f163e687c49cd31d542eb877f0f6938c60aa80590ae315c471842b18562063a733c37500620e32732c28d022939761be8e5c9cc71ba437a4e25838a0c423a4ce250e9139860aa8571053605fa72ec04f1cb9397e0aa857302fd39761ed83969cb707cc06840bb8eaa1c3c0be4047826a011c05d4e598016006c2ac8455072d07a609a800b002e115c07a41e583d20794188470f8efe1c3a72ac7551caa163a72bc4a107fd39563bf879c9ca716541cf8e519c321e5a724c1f902f91bce03d86f28bdf0df42f746d585363922232c56f08ca0e8217ec77f0da90b062c1806f07550afe15f82fd058138360a98e0c9c9305547244e4f82aa0a4c0d1817f1c42165a370c7c70dc1393623783aa9c97002c0884e498ace018c0bf43a586fe0e921d4c07507510a2e333866902250a1e14582f5050d391e34684e106a21abc722cd85027936de03d8db69c87126c24b835b0d69045e01f8085002a02d2089c117002e044a6f1c6691bc539060ac804902dd38fe1a184e31bfd1c563dd8714855b15942ca41778aba05da154c2ad05520c4271ec359057138ee06b81108f3f1ce43cf416582a600d40ec81649c7302540634e37812a02d26fcc3551bf138d63f5873785e21d1439b47e5853e1f94397c7cb0e5d110e22186288f7f1f3c3df4e33812a03223a7c05b0e9d38c6149817e9c5f006429d4e2d8ae60e7e1bb839e9c570ddc03383a08f831ecc3e04e2984a20c42713c15b0b0214ea368c5ed0da11c0604187011c4b1f3c36947218f8e1c82711c59302fa38862f687969c3f1f3438e474f86ee0e7c041874f0f9a1b4270ec3c3076e2bca70dc1bf04312e4e61a826517251dae3e5876a8fa70df41ee8045072d188e29d86950c4612c2363c7d30d8e1e0c27f438b86ea0e2a70cc7cd0e9d385e1498a3c9c2b054c0b2469b8d161a6a709c06b010d38461ba8543077a0e2a707c1bf0621383613285450072059a05dc0d701e902de05b800d017537fe6ff84fe9c171a4c27a86710d69382635982b10441381e1a48103027938161a680c3027d37662d0842d0c35192e1a08dd88c7f192c31f853a9c070c942df869e9c0314046ffc3651bfb1e1c3c487408d4b1a4c19784cb0d4937ee2798df69bf306fc11f821e8f6f130c2db87b69bef1a4c1ab86b69beb11a46f9c6c90ded03f626a86a481ef090c30a408f81ee003c07e408d811e002c0464393809e0e4a6f8c01d002e03226f7c6930cbe1ad424f86289bdb14043588deb8fbe1e02372c7cb0dc937a62ab85a29bcf17f42b085969bcb056c6f2470786fe1c1a6f2c2af031d378e1ad86b29bc315ec0c74ddf82b615ec0c64ddd865a051a6edc2510575376618d83648d731a4c35c43a786fe0e9a3e1c37d02b2014401347ad8f9a1eb2360c6c10f852da65b58b690961375e6e887989bab157402883949ba71dfc3a64dd18f9e1c021d3c46f07960e9a1e6c3cd0af2372a383c46f07960eaa362c6c50e0d025e09580969b9f0dfc1d34dcb86fe0ea2379c37f1b9503be07786f29b9b171410f46cb8d961be26e5c587075106460ad81909b93035c08740ef8fc21e02075c0ef01d6009a6e3c12d028d0eb61bf83ac9b8b36d42804dc386fe161c1d64dc18e961b763e386dc8f4b1f1c3d24dbf899636f619a8dbb8d221a926dcc7cf0e9136de2c3818e8edf1f843b7475d8dd21e0a365c6cb0eb91c4e3ea87129b6b362c3c146c98d921dca6d9c32b1b3d1ace34986b29b631d243e787989b5f04ac064472b8e561f2c3eb4dad8d921cbc14f4dab837e086a297c5290a5e179a28fc51d0a3e179a6d4c5050fb5369e04c8d9e9b4b364c2dc87d90c121ee636587b89b270c8c6c94da385860c141114da182ba057c1884d9f837e07ba366c68d0b8e1b326cec69106721a9a3a1c68b0e85366e39e86e98faa1ba2538c31b062e29c2394c7d50e5136661c083830961365e21e84529b2b10f42344d93898e16e434f4d9184a2363e0df833106213636263812e8f17362c39e4743898e1a722f7c559072d17b63e68708819f17b429385ee819b033400a80ce8d9f1b3c3a146bd8d7a1e2c28d47198f761c623dbc6090d3e1edc6c5c7d50fa5362639d8d878fc21bca6c2c7e90df71e2437d47df8fc21f7a366c34509d61ac41b287df0fc21cea282c6cd0ddd140e21184df0a01123e25d8319025d0d9e282848f0a050cfe167833f06cd) (ReplayFast.packedGroup 6 0x1a9a79ac4d91e69077e18b822903bd199e1ae82218cce13d435a421d84420bfc10e477b896e37143bd41df837a077a7a0c5e11e793cfe2798f3d86ba1ada0c5c58503153cee22380d89e630cbc6dd47d79e621f5a79cc35109de1ac2787c0db1e1d3736261869e8e3702f46e642058e36081279bc6690d691c6e37d871a840305ec1004f35867636ea177c4c30ef509be17781cb04dd3cce31982709e631dac2294f1189d63c42797c3210c661a72796c3391b753cae19c8f1c9e5313b41a88f109e4f17243584f2584a20a12791c4a108053c863c5869e84e30c84138869c9e3f1cbc37b4f1d899636ea78dc58103153c663a687509e2f1f7c3584f15832e3522789c6f10ed93c462e386b09e1f18ac142441787d6105a786c073004d3c2e36584169e13174c358472b81c204ba138c72b04e13c1e32d86ae9e0b09843984133863a12f404f80e902653c0e2ba85a29e0305e410d4eff8ab605c277ec04d02dd3bee07f865105793be62ab81709def01e46e74ef5834e3b32779c57302f91c063808ecc838f071c1884ef180e2044210bc21701a13bbe03a8e949cfb113473e404b8aba0f5402547c780e61f1a776c25d02cd3bae02481729dc315747704ed9809a3b6213fc2fd1dcd05d6026855b04fe05d273ac3c71ce911ce23983ac9dd3151476643998aba01441cc452184b614840ba41c78b5a071a773c02b00aa020a772c0d704f203e2771c27b02e93b8602883969dbf1b5c0414edd8a1e0dc40a74edb83fe101a728c5610bf6102c728478f8a1e123222cc04f08b1012e025878e8f9715b43e54ed98aae3b5e13c81748b5f099c2a7816687af0f5c2d143ef87de16ba76ac25105793b4e2b6805903fe020c368817c9da3161c0c641e383c60c42767c6bb0db2028a728ce51073d3b3601a81d31c293b2e1f380431c253b2603182911c9112563b584949d8f156c0ba4ec5807a0ecc0b38dd705593b0e128835905793b0628e8dca9d7f010c0454ebd8662367a75dc55702e538d62ae81748d5b38d43564eb987c6023275bc6110b453ad60368e1e9d6715740b94eb183ce05ca24cc0430109101e2b381a502f910062008499080d39962f68eb11cbe007473247578ae6019c0fc840b0ead3ac62b980670bda396c0be47c7842e1f1a757c35306e53ab601b83f71c113aae27f8ea98e661e0a704c42b0ec21d7c6dc8e191c113a9e12882809d4b1e642c74e559caa0e7a729c5650a86394a6e0c549012200dc0eb80a31b820e2a751c3f51c213a861ad83109d3f13e40a34e9b8a7e180472a4e8d89f20532743c53f0c02163a742c5410b291f5601b87d49cfb15341c64e7588ae0e5a727c1f702f9002600480c49a7b011403780868f9b01b404446e18f9a34f4698819f1a6d002637080088b3301b43e44597846a1b32288c5990a22165a2f7c7970b1d116622c85ee87e301bc6e7409787e2025a5e6cbcb179a12c26d1c3591b4538261c58511073d380e33f845a9b4b1f842a1803b0f3236e41c64d938aca0e7a699c05f03ee159c0be47e18a86164a3eac3f71c211d5e3ab8e2c8f9f15042cc47578eae1c440be47cd8f9a34e40cd8d328f9b068c0da8d2e8f9308443e3c58103191eee2c383aa8f6f159c72747b38d161eda3d0c35b1c111e563458da48bfb159c2fe47938a7e3a1a3c8c5671d1902ee2b580ba8f1f0df474d478980d202123c3c5751d091dfe2fc8e7c8e1f019c387446586ee11923bec0671ce91dee3458e0282d3054c0b4416782a6059a1c4c37507110e3e1ba838e830305540c043a186ee0e820bec15502f91ab634686ac8d5f1a3435747458d16364a34ec68b0d391a7e345869e8d631a3435846fd8e8a1bf2378c7450de11ce63c48786849f1ce412746c38e721b0a220c77f08811c963bf87248b571eec2d547338faa1cca35fc7d50d7d1cd63f087348e5b1f8439647798f661f223b1c7c70ec51b6e3e786da87db1f341f646bb8f9a1aea2d5c7a10b55146e3ca851a8eef1e4c28d47658f22146a3adc78f0a3512563bd84948eb31df424a47358eee1252399c779092911063b2844087db1d641f647258eb60fb2178c73505e11afe39982f0849f1c9412740098d7e002235dc6bb00111b0e36180089d3b15cc033840d073d39de0308e7680d701ac70f4e5f80ce397a1d4c37f075105de0ac817688871a5422141658a960592716c0671c5903f634880fc9c0b13b47024e0d835e38321c9c37d07250e9e03c83a69bcb01dc6f2470780f21c1a6f4c57b1bd1036609480d88c531a5431441c782ba071a35ac6930d691ade34986b6831b056c0c6418b82b6062a09bc127026d05d60ac817482e305640b8417382b205ca0c4c15b03110e661be83988b5f1a5c2d746a38d221a8a350c6910d410eae1bf83aa84b7057c12d416f82b205ba353c6910d4d1d0e1938742872b0df41ca44758b0611d2705c35b1c1537561be8dd49b3b13546ce4e9b87fa0e5274cc30505fe0aea745c0270a5606320bfc56702aa3a2c0bf4e978bea163a2fec19f0bf93a562bf8dca85830f4c1bf846d05813a4e03580849b230d646c846ef8dde0bc43c487349d2301b415847118e721c42743c1b51d0d045622e81149d1f0a941884e2380d2021a2fec15503f217f47114e219c42164a3b9c04507ba384a234c4950ee611a2746c1a30ae23a2e71085949ca3)) (q (ReplayFast.packedGroup 6 0xf24777421783a606a42a58ecd0e0a0bf40688395005204ac1e685db0e023b9c02d805916b2085c5f345db85f219fc0eb830b03de31b41da85db18a2013c5c88685023e30ca2edc60b0d0a127417c86a702c212bc18382831872047c13385db14ca10140278b948da7075c17c830b03de12bc24e840312fd1ae65ae8eef18b9176e53385b714d10f463a4808283a7074c0eb807f05f20c2c0f783d118ca25821e8c1d701a20e5417c830b03de12bc094849d095604ac3e1804d0aae10141e885db02e21a9c22d86b9033a2f8c5be8bf907f6113453a46b9945e28cc59285b70c1628c22edc1d717be308c0ce87b087a3075c0d983d083a7075c068839505f20c2c0f784af0252127409585db0366074c3e1840507a33d3c51741d38f8e2d1c04881b303ae00a41e886d30db6028c1fd81d28bb703442ba839505f20c2c0f7812902561f1c0c6818f0f521f0c77c86b90bb637a416e83af16a2308c44fc3fb1b811ea63428bc48e1b0fe44bf46b980260be4183804d0aae3be471386b90c7a0a1235cc30709560ac435c46c58f52374c1c546b982e218a21ebc3d700a2011456f43d795da010c5e4423b87f625fa068c30b060203446d7821e83a72f240278b790252047c08c8bc517320abc08740d187ae08ec06886b905f20c2c0f783950e1a074c362489589c60b921e8c029095e129424e84ab112a020c02d8057179a0f445cc4895823e04745bc8b99009e0f445e483b517951eae74480828d8b04ac3628a2a8d732b7c63281b7031a15ec5e740d184760f5c0688c65035206ac0c6857b15f1034635c82f9061607bc1ca83d70e1a074c2fc81650e061c8444a812b01a22dc235cc23b05f20c2c0f7839507ae1c340e98b19159e06a417c830b03de04ac58f8a2a84770be418581ef072a0f5c38681d30d722c6411d81ab03262cc46ef8b1a8477152c2fc8029024e3854381872107b22c340fd8e8104751ae624e84af072a011420282f9061607bc1eb870d0bf2074c09586b90f56059438187a50e421dfc44a80c716a922560fd823c8f5701140958bc907f6298c362c1fb018e2d1a35cc0450d8a2f241fd8a6303f21ae45df46c5808a06ac0c986c507f631146ef8be28d8b064c2a580410bf2169401481271452170c3d586c50d7205a40708b7c8e1b074c257849d16722f4c44a8aff008a101462683fb145e06ac0c9870c912b06a44b047b187f628ba1ebc39505f20c2c0f784af0252127409587c3008610141eb8c4d16722bfc1fd81d7145e06740db870d97ea377c64343d7893a12bc09581290f8610141ca804d00860be418581ef0b4a17e43868acf16220f5c58d818d0abe15ec59881b716410f5e0ce83d68e1b04ac0eb870d07f6298c35c80d1113d1ae653184a5060206342c286b914f2174c539470d83ae2bb43868be3031a15ec62281b712c11c360fc819d145515b623682bc87af04ac0fc856d00b205f438687b10bae03445868415081e2ca408c8b2d074e2c521cac2f9061607bc46283d705f20c2c0f78129060204ac1ca88bd03a6225410d815b0ffe009a44ac1d30256225459a8c9103f6031c5b24b35912a04ac06881290256227c0ad802706fa396a58fc1fb01a22c320e9c1d316762cd245ec39507ae0be418581ef095e04a4180849d025610141be802702b6086c1ec889f112a074c5f88b3483a7074c0eb8bd0913f227c0fd81f717e9227e25784a5093a12ac5a481f916d10f6609580d0872b0f5c17c830b03de12bc0948301093a04ac6098b1f182e2f041ca81d9080a0df4013815b04362f6c44a81ff01a22d321ebc2f9061607bc2578129093a04ac45e8c13163e31245e081d9072a100c202837d004e056c5ed852d0a4a21b40cc8c0f0c160f5a1cacbc103b204a4095889f07f20fec6058c0506fa009c0ad852517b60e541ec8ae5032e21b2624cb1f182612bc094849d025605643e18027080a30141fd881a97e32c6c5868b1903ee075444a48c5825204ac72748bd97e20be418581ef1e9a04a40958c4903aa075c58c8159004e075c095812903aa2c643e1849d095e101458d830b060236bc10c8b0d118a07dc2df88bc918b2c6c18582f90602127410c8b0d03ee36ec4624e4f82e60564291802698930be418581ef1e9a2fc4624849d095e10146d78e4e9e930d0c1b1489f825204ac44f88a1004d2c967a483f907ea2c927a4cb2d07f63102727c30b02520c040958219112a396c01388a31c9e227a72dc8a51142393e0618b5507f62c32632cc65032606a45704c65977e067456f4c4985f20c2c0f7812b02520df401388a3060236bc7a4889501862dc25f8c2f9061607bc7a6812902562cd45f88c49004e05645e881d3032621b2624c2f9061607bc7a68bf1166a04ac1be837f1892319401b857300ce396c5e881d30aa2064c70a8e4f0dfd396e29181729c9f17b4727817d1cb62d927a6c1290256056c0138c971e9a1274257837d080a07544508b4106fa3d3e1fd8c569e9b148c7a681d70ffd3d360b98b18912b04a409588951126009a59dc1d516312c8609581290f862c94021804d159e2c441e08da5089a2cec2ad811f02e22c8209dc105027505c613d81709e97027c0984f4982ba056c10c4f4789761caa7a2c37d07020ffa6b4c0ef06cd0b9609f81e181de13fa0eec1e105ca0772670cd6919c20ed46b84f438676) (q (ReplayFast.packedGroup 6 0x354466781ad1a692e16128866905752de603b87c896d30d541b94b61837e08646d580bd0b8a2d841e2418b9e36062c3594b6586be05325b0cd851e712d76081829e95e3134c5784b5989de381a5aac4c307f21a7a2f7c6bd0bdd2cc6662819919cd05ae128816b1b221a545984b5186361a725a6c64314512cc61288d9106b21a5c0c241df83be0c5c3898b30969313ac7844b47917a3bec09e4073848206fc1ae85e105d201cc2c28daa966b0d1459a471b9e721c6c1e24b3b8d3e36a432f4b39892e3c8a0e9c1d31b2105ae198816b0c8e0a0a59ac7d10fba1ec45724b11815e2c42598c73d06c92ca612587309643131c193812f1b521d0a58dc07703192c661ad82510b422c6c6f186691632382c2ec85dd05760af43608e27004a044258fcd9b06c92a760828a9c84ab0954314454b8a96298a58dc2550c7a37ba129c253004d2c663238686962b0cc46c78da104aa14ea102ce05069a0812588c4d7026d01ce10d8073043d2c360248eba80e701cc0c74b0384aa0c4257fc38f1c0d09ce04283e883c70cc413981e295f309cc1884af181e204da574c5e50a752b96367836295c30cdc56fc0af03dd2b5e0248eb095a70424274813c959f0cc407880af026d19ae2db8dcc830b14ec3358185057518b6316874c8cd7198c335853a959b0ec47564a8b8d1a37b21d0c567074109be18e826e94f30edc7284a778aa23b1253ac3b31ca5054e324815294e70d3c793470189ba365236cc5610e011b5e2a086d88a9f153c36b43cd80b60f3209dc4e902751cae26a84048d1f0c7c39545ab80b23b6a220c37b0881093e34785aa82af055c127472586f21c92534c323118922f627788bc8f970d2c3e54665866a199232fc3270cbd299e0338ef282e3156c0b84a65897e3cba531c03b1cf911ce2bf8472809f013c73a4a33833e34ca232c06508c928c60288eb294570cbc78e4a2989b23d0a3ddc07b0f7505de0288176944f3ca46f58502929f12dc2138500918b13147a5415384a203c40a948bd86a21aba44fc327098e1ba46c5812f1e1e1d0a44ec4bf01c60c9c09747cb89ce3c1a3e1c4f306b61ad23d8c4ef1b0e1f7c09e82950d5d1ea624d81368e47137425d84fe8e3f37d409e470d89d2041409e470589fe37ac35746658c861a8a04ac21b043e0254786465f898e04c2174c35d0bc21aca151c6650cbd0a8615182e9054117562d285d4880f016420347018a7e3a5a36dc57f0bcd1b662b185948daf09ac0b3417d9c4205f2369c29102fd02ee03380ba8da301cc71946c1803638ba0b4c40b02d11aee35d83b5077e317235dcc3d0772310235cc5430715176e6e2869e8b4f31945ed8bc1032e2b922b5c7c10c7112ae2558adf15c20654574454b8d8239fa255c4ab035a06845df44ab97be065c5e2443f98562f3c0ca8bec87db0fb40d781a3177d0fb65e2819917bd0f662be85ea87af156c77143cd876a0e7a01fc03f01650f2610a80cc878b13bc09f43a18a7e06942c94395898e0c9c34f438f9b120d8a185c07b1da10c1e0fc8e7b0f950a263058f02847717fc205842a83a7049c0a44191824e051a0b4c56b0e9d054e16e82848257016c1d040dd8c821a9a051c1ff1515001e60f8007192d028604880a2800f0be418581ef072a001c5a081d7095e127406e80a108061c3457a40d187622bc2050c00705f20c2c0f7839501a203745668b4103ae00a42578127093a1064050838506ea15241fd8405113a28a42878daf14ee2b4c27184bb09fa024444f878101460ebc36c86dd1d2a1d2c578838f02561aec21f87350b4e10441f640a185f20c2c0f7839501a2001c06e8b4103ae00a41eb8aed02a6013c56b816907aa3a545788377025636bc5698091014104ae095806101922b4a0b4c54b03ae05940b48ef5035609ac5748af90d022c0a050c0a115ad03765a084af093a011420280dd0137049c04d40dd808a075c592897e8137143c0a34007968203441ca802905f20c2c0f780070136064406e81d31b5e2d820e9c05b0c0614fc0db83bb0aca3b7a06ec05b06ee075c014809103a608ec6228051009e2f3c5c5815303520594050c6ff0e061aec36e80dd014108ee1da889e83a7180c29f81b70776159436b8ee6832300a40e981d718c2180c0db82890e161c7c11e81f30476013c5c283d916b234cc5f38119023e16040c88ba5055e309a11dc4af093a101411d8c3c851314fc2578129094a1274255812b1b7237440b28bcd0f8630f410bc3fb07820e2a0e9c4af093a15fc6e583af078a10140e98daf042d074e0eb889f03a631140f98603036e08f477382fd0e45085e0eb823b16a9074e02a889f188a074c0db81f7080e1b4477341d3831a2f8a04dc00703ae0e5417c830b03de12bc24e84030da60fe45928c7100a2180c0db8d4102a63ba437f87030e4208f40f983d916ba01541e6400783ae03441ca802905f20c2c0f784af024e127418381d302c2054c2a581a91d9a1bfc33f82170806001c1bb805b0e020ed41dc8c4118f2013c1448b8904d6289c532809b01ba1aea003c4af093a100c0d4854b1d9a1c0c36e86ff02a6075c01482f9061607bc1e483af000e0f36014812712fe253c3fe83f9164a026c02786bb01ba2e22003c00700aa028c1fc86b8879306a42a58ecd0e0a0bf438186dd03ae1c04773800701460fe45928b5d18ba) (ReplayFast.packedGroup 6 0xb2c6264f1f87c6393269cc27b1a713c6e2ff830697132e240d0819519893c5e0ca8d4a9e2b0ebc0464f0f87be023275bc1e7146138ae02c819d01052c360f38b0c87cb0f9475b477f8ae638aa362c3fb006e1b143bf4ce9835a33a2786cb1f091d332e0ca8cca8d470cbc3514f0982060d240f04e63888a398c09e4f078d1e398c3864f03849a039a616c23518a1255e18d82350b723c846284641985a12cc35084bb096a255c3208c2c9df70cbc07e4ef986ba1aca2bcc579074937ae6f583669deb137427f4b858902051a3ebca650c661f5a0a0c35102812d2616e8b8496330b7458c454f869e2d220a9c33302a500e601c854e9ccb0c7c7a3447380f211ca643c0711cc9025664380949c130ec470445db8972176a758c4e11d6213fa768c46f1da13bce192869c90cb12e425d88649dd70c8c0984e8b82b63a2a60bc457182d3ba6374889c9dcf381c4e64ee388aa0a1276fcda905dd3b6e1a1870c9c7701dc71d4ed180f20eaa077c0ef0a013b362c3853a9d8f0d445454eb19e2e1e025f3c1591d610e461f4837d072214ea13bcbe704ee30445738ec5834a2f72598c34515150a3e598828e985b12e425d895e95e30ccc578412581020492212c81b084a2052598cb31036606dc6164eb3863204c2758c15d03d93ab625c84b51259309e18d8c269d431de432e49ef896e12d44f74e998aa6155c1414e978aaa0e5a74acd8918a11c1627087049d13135c1ff4c3398661e0273fc25106b60ae273ec34306c939ee4c88ad3133939d625c84b713ed37d63748a6898172c9464b466f86b619bc6fa4af980de3afa077c0ef0279078627181e1027909de13b8af897171a4c1288ea08d5b2e2c3568e75033206c46054e75998606946984aa3897212dc5514e5b9b0e381a129c333024e368412983108f170c6c3c58b509a931404077813e85cb138c1a182e48c7718ec6a44e5394d2366c62846ed813e16ec3768a68887710ec23b4e51893a3cc2727c163046634ea5aec5bb013e077254ecd8f0e890a9618882a50431189e0818a9c838f0d245ae40c78c4e031c29d401d803a095c0e3400d801a002c06440c78d8200840634e459be2096a71ac25b06210a7e1a4829e96230cdc5884139820604e26f6c3591bd938ce77e84a68e6f0b5c69f425f863a073c133825f0e6d38be77f86a29c4b19b40884d8d86a6363206ec32f01b9188e2c186229b2f03946cb4b5d8dee1cbc5ae4e21837a0c7435f4b5d849a0b2c5ae47139b1619aa130c7130d7e09840ed4e15867203f2313c01f0032031a223c627088e096a103c23f06aa0cac1034cc786a2331a6fac25905751c6e6c387df0e3509c631984bf01ca09c26f7c3210cd52b961938ae49b5f2fe42e14ae58fc61fac3e58ae49b1b0b7c1b940dd89a20372073c10701cd098e3e886e7063e363413187428247041409148c59b0e1f7c1e28f39017a2312395c37d0702333439548c58b8a088a3f2c32f0d4d1cb62bc853a8ddf093437788c482730d243968d87053a04e40bc80bd04311f2e1938dae8d87072c39840e78696196c3f287ca81bf037c07386c28e6f1cdc3ee869a86c30d0c1b0444384b218ec221420b84163a626f6cd870fbe2d1c182871a840f06fc6d387e30dea1c6a101c20705d6080a6f4c4391a811916322863b15d1374e6c68d3f04d61d0a6e6c31f098203a40974dcb898e03a47994da78dd2369a38dc3510e352b4e1a48ad29b4f369c32f4dc586963c426e0c0511c6936be3748d8b1b1a09a43a1429f821213a414f8f1f02792da61218b689b57058c69f4d8f8fb614143474d61801e005c0424d498c8a14ea69cc0491d8d2ba62f18ae89a6715140b34cd382063482667cd8516b1312609a8c48802b005400580b4999b008400980b0999313bc1a8813c8f630d443d843c586a20f12253c4cf080a129c22d4cc786c636245ac4c918422378a0b6c1c3014e025a076c0ed02da0a1a643c15d02b6086a63ccf1f05391b4610f86d1043531c61408c3d02e518f612886470c7a0612632c6971c4919863ef86610d1a0d246c387df078a0a6405e87310376087a630c35506520dca14cc34b09de22f414c813c96071a545814c5d843e08642c0818e98a30c5c1b24c4d8dee1b940914c49987a3bac1404c458fa21a7a5a3c4ef06a2361c3ef8b4698830d6c79b4c3d8502156c142415782ae146a609c1bd182530ce6c3813a98571b940904c27868a0d92611c49b095a0ffa60fc66905791e2e3c58364982f133c1ff4c138b960812607c35706e506be0d78d489817332465f81af19991bb6376871503b9301621e871f89d21c7a5fac4c117e92f9e5f38d391e2a334a5f3cbe7034a06c46974bf98f4a1e6a5fac0e3025d2fc6034806d04312fb60c7821897cf33040cc8cc697c73cd40a34bdf81c6365a5edc355047e0dca5e9c52b0a62179a020ce6d0082005c07a4bd18b0217a2330c5c51e7111161938d8c84ab1114330863d04a92f3e1a884ef1c8a3ce25e6c3e501192f2e1d98cdc96c30d445b04bc982322e5a5e2cd8716b12cee19384c716752cc61478aeb036a2bea147cae7180606e460841fd851e07f23d4cb31199d078e19881e303ce09e43d44acf89a62b3a5e0cc3b191e06e45854b9189d20d443e581091c892e2e6b086ad9712068c0d08ce684eb09d418841fd868e0a4c0fe86ac9713)))) (q (q (ReplayFast.packedGroup 6 0x128c254818d08ee03fc32886910d26120c23e84810d0e2adc55a8a47155e2acc1628de50d5612fc27d8c01191e328c3c281a5089a30aa0c6c55b0a7a0a240c08c8f0b4a15bc1bb86930b1e1e5c70c87ad08ca39dc21a86bd0c3a2ed45b680710bde194c55b85d514be0f8c0f98b05031a06945fd45ef956204ac1f18b04886b15bc2c787991b72001448386b909160fcc21b43e18bea16943f789471272194c2f7428987c20a221d1c1a11c610a262fc87a7051218441d184348513155c14481810d2e0c3434a830302b229fc43d853b184215ec10d875b180129fe53f857b150330040ce8c2094ff155c0c086970d2a056440a853a8f4f155c1448c9e8eb707e451b45f9979a2c2a2c6c58d07720ed4621458d95ee0ec457743a3895a126c586840483033c540c083af07463b847ac43a39e2a06047ac858d1cba0e8a2c6c3a3093612a42c68dc11c05163617d83090c921a1414243a38b1a3c540c083af05f60c247a98afb18c628c46e08dd51dc20ee45678c730746115422b8edd050916360c08f150eaa0ebc6ea858d0a1e17e23aacf5d15e60ecc57745f983023c542c683af05f60c243aa8af3076617e4577475583023c542c683af05f60c241e083bb187e17e65188dc11dc20e8c567845508ae053c1b882848b1b387457b83bb18bd15ae1eb8dd48747012c5184181875e060457c83a28a331cb40ac855d1d9a2fbc5188c11033a17e21ebc4ad09363adc20141819f0e06041d783c30a3216442c681b9034a0f5c3798be487af0dfc34b84ad061e128c24d815900a228c42ae8dc10f26375477081c91d9a188c12e857f07e611245f98be117fa2fdc1eb875517f61e9c30e856a8b230dfc34b84ad061e128c24d815918b628c42ae8dc10f26375477081c91d9a188c12e855f0afe0fcc22485910eb631dc64e84551936187431c87bd0bda1b541d38bb28eb71e4c2af875b0f833d6c64c475b9baa0fcc51881c90f321e5c3d185ed0eb61ebe2d285f50b851d6e63a84a306fe056424d8697095a0c3c2ae86231b061b541d38bb08b232fcc5fb85a50bea36bc7ad451983020ebc62d8ee108aa3dd21d1c72d15f60e8c29f8afc87471d6c28c818115de1e4c2bf8b0102b215747668ae3075e3b84224855f1b8209743968afb07461e9c3d18f610f821e642c881a30c722bac13d8b048eb705640c08aef0aba3b3457181550f2615fc58084a306fe126c34b84ad061e188c583855f075e3b841d18afd0f4a16943ad861d08aa2c121d1c7930afe2c046ea83f3146207243968afb15fa3d843aa418186fe1a5c18684ad0d2a0c3c251830309361a4c184815906ea3e1c2a183c11d823b34311853b0abe15fc75f805300f201d403783a315ba0b0c1118ad515c62c1c580829b03fe05545408a7f150a06042e686530f5d3afe7c383c1075e3afc5854a3596022b8c186830304362b9c0cf8a349d833e1c1de83c1075e1c4457c8af68e23156c28e854306ea0c0c18483a91d82014c03c807b00de2b745718afd160a2b542b38eef160216940ff8711160e19f415c87ba8e23055430e829b0a361c440c04f87991e1cb60ac85570e5928d60fc8a349ddf1a5c349857f1dde3d7e30785e68f771a5434985831ebd15b6738856d0f753e160188ea29d9b1a5c34a837f1d993e0e1bf8c6e8b831e8c31685c0856f11c415b4f818b6600143a64ee39dc2115c7714f7f8c0e17ec60c449580620eec2b2805b0d12047c7a18a750f321e5c6dc8e191eee1ae409584bd087a114c1f584e509293df67a18db11eed0ade34a86930b0a0adc3394ee5809a3b927bdc3c10d062fec33e8bfd0dae1e643ce8db905fa3ddc224803114c62dfc026827901f2035c5ce805780ae020a77bc4a306fa05642ae849b0d2e12b4187862317fa0f0c34183c71dee2fec5bf86d7005a1e7417e811901062e74029846f1b9d3de61d98a629eef150c1e08e6680970c3417d804a9eeb14fc7b9c54119293dc660e861d18353bbe34b830d06061a4c2bf8eef043217c2025c04b03dd17e60e4879300b230442bf8c89190a17e41834f6f9be23bc2396c6970d2a0dfc3964f6d87e638de02481e71c6d3dae2a18c5a9ed31e4c2bf8f691dee047c5c74f698bea3bdc10bc11f171900ae015853f042d3d9e1fd838a9ecb04745d84f6380b21e427b0c5f515f91b4e02c837f0d2e1a5434981590f2614ec29e8f611ec63d7c3698bb89ec704745d74f618d2a1a4c7b08f5f19193d8634a8693078231547afc46d0ce53d761dd83c1187d3d6e29f85f50b213d666378f5798b60ed45854f558892123277bc55d009d379e2378ef68e3b08f438e87210bda1e6c53385910a822fea3e7c6970d2615fc2f847938d2e1a540ac837d0aba14ea36dc6970d261e4c5f08c250ace370c3f08c310be61b6a3c9c37f0d2e1a540ac87930a76157c2bf87cf1bce313a3e7c5430b291e4e2ad87930ace2fcc5fd86030f9d1e4e3c98e8519293d4e6318c47076a2bea7a8c5430a82314a0fbc19f00ce05f202fc05f033e07dc0be406d80da3afa7a7c23112cd3d361708b689e97109c2db85da9e8f3d1c50f85bf13e93d1e2dd85b913ed3d0e2a183b305593cde2b385949e670ec41fa8549073e00041c54a8b84f239020bec56702f917262e48a8a9e5f0d0c2718e009827030c6094f27864a16e42ed46b586ae1ad2791c1031c0e) (q (ReplayFast.packedGroup 6 0x32640158557008e0fd451f887f0b3a14ea015cc99005600ec06d80291846060424d86910952045c2ad845b02d215940ba8c7b089a296c52685b71b4905d67518db1051105a66398c8b07ea1134526411799321524015803b0052308c1bb81810d2e1a54348869302b2045c0b48c7307ea294c43f887d14aa0e2c52885b10a761d1c2fb855f0bda322435e8e270afa2fbc64686551cbd05a608b8c990052308c02383f50c02294208bcc99005600ec01481810be6323c08b8ad70c35045e2a485650b261e646dc8ea3006e2cba034c489090e2912015c047172e05d401584490052308c0c08069022e05a41fa83891b721e6464782898aca18043f0416980d211240b48489011905a657e8f7d1909045e2a1854d191501a62248175073601a40b481170a9a32520b4ced90302128c1818693061212a41f38ecb149619e423b82bd148628f4082865b1771045e0c08afd00b600c41e88e6680d306041fa8489147d01360f38116805700ac023c029190500de01b8f6680572e5c14483f507ee00ac023855703021a5c34a8159166e2b5c60a804d0a7615ec2ba8bf300cb1d5c649404d87ce21ea023c55703021a5c34a815915fa00c40b48c930aea1fe429d402b87ee0fd40c0802b009a29041c3808d008e2ccc568805b0f563d0a023cc2f15fa04740238bb0809b0134014839b07d201946b080f480cb0fdc026808500a601a409a8b33161e103453a402b82ea00a41cd81810d2209e464a806500560fa2144c029184625a210bc3f5171906362e685c7110e18b452c4029842e063429e802903020abc1f18289161630ec2a085651d0a1e643cb8db91c320f32144c2af07c614f41448bc0879b316c34483cc855f085c29e828918760abc0d183e117810abe287802903021a443498a491496291425c83510e09063610b8f6b0a7a00a40c08689055e1e643cb8db90bda38643558c3518a617bc1e68b05031a2ed43be856e879b15940188e67023a04ac1e6838b087a13941f584bd08d11aae014867719490abe2b2818119460abc2ca43e187c23002157c53d00520abc33b8c36855f06e40d182af07c219dc58345ef8372068c582856f87c22fea29ec0290cfa3292157ceb915c5083e3a88db90bdd0626355859280cb29245208633147500ae02182791ac203e2014c75b00ca00a42f9856f05120ddc0c0868307c6316c0158afb160a150c2c787990f2e36e470c8f7908ca2b6456e84951dca11243c8402b805201943ad8c5b0ade0a240c08189092a09e429e820f120e1e643cb8db91c32399c23284491dca023c5d8802b026a2c5a107c4950a7a09e40188181190a083c5d784650ea236e4733838b08920fec04781351665083e2448ee4831300a40328c5b0512323c018805b0d0615bc0c08543120e1e643cb879d1b72386417e8465010606040d281b70f1e298c5da8bfb1836379415780770b0214740c48c9b041e32523c7c1b7034a06045bb8b7f1702379415780770b0214740c48b8f171a083e56b820f1cee00ac587475b80ca00a462d86830be615bc14481810eb6063410b85430f4e112477287cd160a241c3cb8e190f1d241e2f987ef8302163a3c7c56f0f1d1f3622485430be615bc226858f0f2e386456c878f825611743c747a7842e0a242f9875b031a1a0c2b783770302126c2548791092a116c4f047918a86060428e8de50c6a2c1464a8bfb1cce36c41d046358a8618742c787991b721efc7bb838d071218d47c08afc8eb7323c25181810ca212a41cd84770ade150c2c787990f2e36e470c84650eb6143c7aa8f768eb7023456e4065842e316c01480650a8617cc2b7818118761d6c0dc858f0f2e386423287911615019661d81810ade17cc3f087971c3211942a1875b0f221e7417e80651cee2ef45b98b0b025611747b74791831a1e42032c181193e2ef4600818d0f8e2c2c032803101051e461f08b9c8eb7019c3c8406580b601940308ad5031a2d12301cb67189601842a18e5483ef1a5c349821117a1063602183e31c2500a60c6828903021a5c3498c8f193e316c2a18c990052308430180cf0bce07cc2c081f7180100a664c86930a3e150c0c0802915ae2d0c1fd86b90e8e36e470c879908ca0ab45de875b0f4e2de460047a7834a3a4c585475b8d2e1a5400980431c4e1aae58585f9834a3002014c029006e05cc21ac1e71685063610b818d0bea32620c6c289031a147410b856f0ca2060421a8f510d0e163c3cc8db9092a17be6518c5b1ef22e5a24ac04d1dad10d61cd8289031a085c32885c50b1215bc0c0862b02ea1a0c62d8b971876150c01d858f0f321e5c6dc8e19071611945de807719320fec5a18f1f1782125458543e180860f8c3e642178512323a0c6c2890d2e1a540ac818d0a761b042f78c8f0ade0ddc0c08693042e14fc1f042178d0605d421a8afd042e30ba21ac013086917be0ac86950d2e14ec1448c8f0d2606041bb856f1ea232641f0c5f507c2120c484443587c6022a0c6c289031a32642fa8c8e831b0a242ad853d0ade06040c68c85189632542c787990f2e36e470c8f7908ca39dc5c68bb116ce035c0388ef1093211740958afc831b0a242ad853d0ade0ddc0c085a5031a311c629858f0c3a1e643cb874d1c320554483888708ca39dc5f283e317462d5c6f28b1b041e0a3a0c6c2890ab6194420c839b0302) (ReplayFast.packedGroup 6 0x14fc3ea874b1b721e943cc858f0a26159c2e18ae303ae01ec3e48ae680eb00dc0c0804715f62bbc2b0807515ce025456887d51b721e647434095806e2bbc1fa85c50832308c0c0830d06062b5c71b851d15aa103c5528483075a01ec5718223014501d601b804715de0fd41ba8afb0ac214fc2fb85c506fe10646118181061a0c0c3488309095208940fb86c50c2e2a345688a51158602dc10d8049051e01d46db82b1012a1a0c06c8b07160a09e431a8633152502de52882250b8a0c34181821f06162a340fd82ae808f01bc24c40418db22fe43d74037819e3e1c62d8c83006e000c6378047161500de06780371906326429f80b70082327a036c1a502d1010634b86930afe17c42f3806d03e617cc0208189036e3b120c4c1811ef605a602c817c816f00dc6418c990a7e0f2c02683cb0b1606041818309186206e405b87070ada0ae45d98bf7147a0a5436940b78b0e160c5fb8f63193901b634b86930afe3d7a01bcc83193214fc2c581810b4a15840b4806d031206d401b8c0715ce300c1478375041e04745cf8693079611bc525887708ea290c3a68653183900de6418169036a06240368c990a7e06043488b0b041e36e41e580b7037229242c88031006e1ae42df8435145902de64c853f03020bec1848c25006200dc35c80b71645083e2b085f50a7e06043cc8593074206e40208be0836b06240368561193217d429f8181036a1e643cb8db90bda30843418041041e2bbc582803714c62b4410a8ad8841f1a0c6dc8c990a7e060410785ab17ca2fec01b8a63163a2dfc10ac1e71515083e64c85c51b720864341853f0302085411e8155034a083c203423d97ca2d2c01b80751c722c7210cc53f03020c3418181f30446101c5f2803700622c747b686b8842b14fc5fd821503e6101a10acc5316da00dc03a8e391679083e0f985610b4a19f46dc853f041e18743a683cb10f1083e62a8b6f006e01d471c8b3e836b326429f87ee831301b42b08c990bea14fc0018181187e30245798189041e060401b8b2b03ce34e47208c6b04f2298c5c34189806215842fa853f03020bec1848c2903721f843cc8db9006e1ae459580b787e6079c05b8c491c8101b6001804718dd010e02185c503020c34181806d1c462fa45ad822303fe26520b4cc83019e011c64180cf0ac232642fa853f030205a457781b70b261e5c2f6818900822f920c4c1f9080d05a664180cf0ac232642fa853f03021b140c4816915a234e458281b5041f36e475241b58302298c56c849507961c420b4c1810bea1a443498031036e370c3cc879b1b721c840b44189830208942c5828f1b861e5c3d68c83019e158464c85f50b4a0c3418181b503ee17542eb83cb031107de0f981f906162b8a0dac1811b861e6c39087991b7232642fa86910d2600c40b4c1690d7106262e285d30de6086c51b416992e625d42df896b0ba608f2067c00318dd03163a48e2a809b1bcc7774047879e2be2020c3cb0de500ee01d8a2f10d616cc35e403b8b6a16fc43e86bc8057150c531854b1b72145475240038006011a014c6970aea1a4c2f3400398b600ac0c086970d2a1a4c0ac82890052155c2ba86c10a76004c75d85e7061a0bec2f9860d03de32641fa8c2100062dcc3e38a811c3e2c2a014cc5b00760fd464282890052316c01d83f7008215941fa80c50be600ac0c0804d081a180a014c28918b600ec1fa83f7005600a461181810d2e1a4c1f08c85166e2fcc0f38ad71c6e068c720855b16ce30bc13c820f02d103163498c85166e031428f8ad680770a2462d802918460e6c0c0803b03123214067806118221814553817507d1033e6428693036a085406741b583ee2fbc2a481810d262d8c28f8e9d15ae1d445998db9006d062601d802918460e6c0c08219154e0fa40218789005200ec6118219051206d4349851f15762b5c2068189161d08663008c98836b00ec14480c58082018634b830d06061a4c2f380cf0b020862001c54900c210342158e090ec21d7c00187a31b72386436f8f33018a144c11385c2809b15940c08b67055e2d3c2c081b7036a2b545a98e911bca2dbc5a28e9b08c9010601587c700822f740db817515c5010601581a5033e05d4573403b870e0a2462d802b0052308c0c086970d26186c1f08c8f0076010471b8b1d034a05d4568404196962c3c0d2804d15a900ee2a1839b081a05a4552875107d236e435c8389007611245cb8b43026a01021c3c5f30052186c64781898d261a5c14483e118b60e1c3ea8db90f3206221f0c2110b0217c20c4cc5b0a8615940c08b7302ea06221c3c061081a2b32157cb63169e067c5a54289993e00a462d8c2308160a241f08387190a17ec55d80291846316c1cd828908160f840c08387190a17ec55583e907ee2cdc0268eb5055d0f860148c2318b60a2430943d187ee243a144c40b0d2e1a540ac8557051214ec48783cd87ea3262144c557081606042bd8289070e0abc56b8b3707ee167455242af861a0c0c10d82ae870f0fd42fb8aba855f2fcc60a85ff03f22a3a144c57b0aae060434b830d0d2a0c0c0ac85f30b360a241fa83f717e62cdc56b8c15043607e4544428995762a94487859b0a7505d6021878882d301842068d92822f38642f6837702aa397c3bf86570cb61af453085b314a900ae62d80291846060434b869502b2))) (q (ReplayFast.packedGroup 6 0xdf434b84ad061e128c181849b0612056401d804315e62bac3968ecd0c4615fc57d8ae305762c1c1498a348087001400087930086161c6374043807600140008a3103921e4c021851918c630246148be90aea06cc02c8f1b18d1010e01d80050006162c1478001146207243c98c67182a30bc5f9857f1ed201641838c92807700140018419000215ac1e38c66800b1064000800507ae0e64244856a800b00043c980050d2e0df434a855d1c4e15ec001803b051e324c0218f7f0832102c30b8a568087000c642403b96161a5c000837d0d2a15740028e270f2615ec6e0827b1842323c0db8c9f00b6000c7b98a78800b00140018c210c0e17fc649800100921e4a002c0010f260604002803b18222f742ba8c19081638b43a98763008e10aa01dc18100021e4c002803b0006010c024c5751909010e02d80010f26157c0c0804317de2fdc205839f0ea61d8c11d804787e60f6c6ea4043800606040ce806480770c341818ae715c62bec2ba821b1602102c0fc8a890b362a3a002c181000a00ec5738ae31602067c3ab403b8b1600040018dc10302015401d8065182900ee0018bf2800b000c0028bf3000237042c5805500b61e4c2be8003005a30840c0803b1c5500b6000855d030200b46c18b8d0f6e1254617403b830200de17e879d0a21001600087930afa17141bb80030abe370412e8a31039215740c0868915ce2b8c5838155033e019c3db8aeb04f612545828ad90c3a1b5c2a0871d0f321e5c0fa87bf0e9a386431b86390efe38b425f844b08c6102412787588007000c5858005000200dc3c98181008e00ec2c0817500c217cc0218b5b18c630245f4853f00bd010e01d8001006e05d43c9857d0b0200140c08043081a2d2c5b782af0e1e1dcc5a2404380021e4c01d857d0b02011c02881811d260c0c2518693061212a423b82c307ba01b201dc037000a106401d8617008605d403a8a008087011c634800107ba2be40214005800200dc00187930abe06042c5872d0aea15ec0028f0f009101d6206840b16d501b65548aad17222a5a024caf315ce2c0457185a5081607e47348e2c806f000420c856b00060f7458540058c0a17dc60885751831000e20c80010f26000c1ed80050b0200dc0248eb707ae01d403685f9191d01d63008c8e80db29441fc8b428093012430080010f26370400183db000a160402a803712e1012600080370f2600142c0800307b6012202ac07f061a0c3c181828f036e09da024cc1117de18140ce8970806f0004001841909120e641eb8dd8800b000400183c707b610640028eb707ae00ec3098036807718042fb8c88806f2d0c01883f9157500c664f840b18dd00160008003078e10641ed807f0f26157c5188181061a0bec0f78617000a18144b881b7033a2fbc2c2828f1a72318c6458c89191a0ddc02d85470816169430e839f12463c62002c00100060f6c20c861714620c3417d81ef078e01fc3c9855f1b820604187830318123064608837700b6102c2d285f70a7e29e41cf8923051e09dc3a88d390b0a3dc43a6400380023b84243800105f63b8422a8dc1061212b420c8dd5182e0a145188acf05c2053a000c0cf0002161c03d86f309060eb2000c003019e1cb400080370302001401886010a7e00ec6038be500b201b42fe81f30f9e313a01dc0370006060400080cf0e5a001401886011f0a36e43cc83a117ba06dc7bd86da8063311c6088bef006215241fa80c507150016067872d191e000c00080370832308c0c086970d26180429f800517ca159c0d28059074201b43cb81f30bda392401d83f9164e2b5c71b851d16ae16ac2f88c4e80770a3406780370832308c0c08693147e29543dd8c550cb6120c52740058302000400180370c023e146dc879907423002001c0cf0e5a0dfc00081810d2e1a540ac8c4b190a00c40028c930afe14ec2ad8c9500062fcc2b381a500b2020c17e879d1d09000e0ac86950d2e033c1bf8005192615fc29d855b192a000462580310e5a32140c0807b0f921f1c0018b6700aa020c17e879d00e9001662580cf0e5a32142a18375006e10640c086910d2605642e285fb0ac202545f98ecd0ab6325400280030c2e1f845238a5f14ba1e643cf8a5708f60632002cc4b006e033c3968c850bf6056404a8bf31d9a156c64a807b1ce2161c185803b07ee2cdc024818103ce05bc1d6825d08de11b476182790009025601b803b18960fdc59b80cf0e5a32142a18001006210646118181034a016476985fd16ce38dc60a403b9896033c3968c85000200c401b8e111b721e642a1803b0302025479b8bf2812b150c01d80cf000206040ac8ecd0ab6325403ac6d71b0619f415b8f65185d00ee0678001006e060400181b9034a30bc5f9867d00f61f246c18c930ac617ec2c74003982a033c3968001036e3212000c00300021cb463740018002033a015c40f16b50006000804715f9001601582168003011c03a837f006e106461181810d2e1a540ac8afb16022bbc29f86010afe0dd41fa853b0ab62c1404a8ad101463a1c3cc87971b721efc3e28ea314c60e24002800115b2170428b80b715c6036457381e71c82097413c863715d6068c01d40d9833e05f40f987ce816f15fc738807b051a0eb422e846d0cba2c1a051cafb0ace158c5718b0700f61f24158828f0c36294204ac3f50c02) (q (ReplayFast.packedGroup 6 0x20b417a880b1ad22b4a17ac3570cd20b7c15e82f507110e6613c88390846207a1c6c4bb06323cba1c5c4b906363cba1c4c5310a5619a46f182df1b1a0afc10885ea870f1c4c39e4385808620fa033c37f06fa019c67083b307763362033c37f06fa35940338d70870704140f0427984f20c3e1af8e8c83ef0d740fb43079bfa0d8a161cdf50f050ade70a872a8563106c28042af90b2010c49242ab897212dc48c427b81ca3c8a13cc27b102209e441f829589f22f8a147c5010f020a266c3818c850b010c3fa4279903e09e440d83eb06ae088441684df09f20dfc00d8013010a1fe41428433102a0e740408cdc850b0d5c110882d0912209421e84b90d163aa427e4279903e14e4298852b06fe006c0098535050a10b413c428586ae0884416837f004a006c0098087102a0e743fc80810222041465b427b8a7214c4295837f0036004c29a84190476207c20f881504f31684042839084ef049c26b8d98849f0df41c184cf08b508f61708372847708ec40d408385b6020a11dc41b103d08e625d84b710ad086e35687f88433184421c421789aa3d1210acdcd1e26114a107c2d506c506261c0837d031108160de80c3040907de2f0821e83eb0b6c75741b5865206d20f7c4d51b79079e128835b183d078e348812709b23662097cd9b025d06e66b683fb19f906d612882db050903661a982b8800b0094009837d000a366409382f918ae1a9c06c80f5036a2e5206cc12701b206420dbc127004a006c0888bbb036e010c082893c836f041443040d980da121406c41b5889a24b4021885c800b0df462d800105f60c240128013000a112422681b5172e03e4141800117b20dfc637837d18b614ac00d82dd0d0a323c0c781b714ed00161be8c5b0a9a00045ec837f18de006c00983830372116c24481e303ce00144678db904ce1e6461d8685191e0ab40d8808b1615079e1bf8c6f06fa006c00980871ead078e0008bd905f60c2412e82830d0a39cc6478b0b036229da0dcc00117b20bec184852b003606d446a828305ba1a146478883031e06de0cc8c00836b00045ec80250026097413580f9172d068e1c083831942328c258418d903e3814402418989ae02bc202418186b62d220bfcf39108905f629585230b4505d620e881a82df28ac0a24169824e13340234155847e36ca08bc91d05de22d206cc90b0086214a067c0cf122e16fc45640cf8b6e16e445040c586aa386a05bc709047102560ec80948147006c01080c8812b0fec45040838652303a03fc839107e16e43ff40438086371c036c06906fe0e041c1804b0a0e142c1d88c6d18de12c2034c37d0a0e142c62d8c571b31019e1e08bca80a30144222405f9dbe29a202cc01b0026021a02ac3291e99010e021883300aa012e28785070a1631fc6418d98808701541b3805f00b2010c1be87830dd2362c02584450cbe1d0c06d80990c56129c412405f8086017c3c186e91b16197c1fd839480bf01541b3405980aa0d9c02188150f06012c244891280872054244882500aa010c40a84c7106601642808ee90f05016626e84df09062482021c0590a1a010a02cc37d1ad9015640a8055098e0c9c02c84830916122449b892b087a2fd407186eb0ed6114202cc4c700ce016402f4067898e020c02fc7830906017a02ac81500aa1064033806d00d2131c03f8783010710641be86e90cbe0264200881a80ff13fc02f84df08f6247a036c419090a01844894069925624542678f4480cf2054263804b0f06122c241883300bf017c27f4065868a0d8a030c4c91e89017e26f84dd1241016619386e91b162d5432f405587ee0fd459d40519b520e52025c6e91b1611142268742809318ac06d8b20808f1a4c2798d9880870df462b8c5b0a123662020c2ab1d1d00de19285b909721a7a016c3df0aaa1e1a002c03d0719000e26587e4800300046e082fb0612000c00283d51dc5000e0018c83000200dc34b837d0d2a15747138c9f030200046e0827b07aa37541f9804114620724016404180021e4c01b857b000628c4020804b18e500de00180011462010c02580370d0a31ca01bc037000600045188043009631f46e0827b18f618745f5855d181a1e4c2af825d030215040cf8f370f321e5c3df85ed1c3218e451986d508922d7c5d58ee10fa60f1c57b8c5f025611746434043806e00046e0827b0d0a010402183d5007600046e0827b006e1a14020804307aa000c3c98385008e16247ba85f90b21011e64c80011b8209ec01b86850082010c60080590d0a010429f85c500020f547708dc1061e0c0c51881e303021a4434981a51492292c51284c700d205fc1a58eb08087000400187930abe370412e81810d221a4c63d8beb0ad60f5c63a8c7d0a8218741ee83c707322bdc62f8449034a18e408b87bc808300046e0830f060628c40f180031dba31ca01bc0010f2615dc64780010f2615f40028c9f00020f546ea8dc104f628c40e48181006d00ee0468b0a806f0fcc016cca31932150402040059906000e000800307ba0232001c003000a00b4633872d190900b6002800318ce1064000802d078e15aa016c15900021574766858b008600ec6e080551dee00043c9857f1efe370402181590aba3b342c5805509460df424d8697095a0c3c31180030302016401680370105010e0018afc8077001400087930aba) (ReplayFast.packedGroup 6 0x1b402580b3120a141c0188d988167028c2458832800b00140a240a389f200140a6407f8ca21c0203ac315041d01961728e3f03f63ac2023c31900c900ae1a88d690e1900961a9802480430b6c6ed401b869e1722002c04702ea011c03a802b106600140c484e300fe1e046c380050086006c01080c91bf2063203fc23b0a0101d6002802b10660aac0c48864808f00ac5f14005805600140a3402585b63b52002c00500271364798400580fe004c00d8075008e10b404380430a46009401080050c2a03dc74581730435001600d8075008e001413b84db005620cc0598ead065a1064021852b004218446c680c90a02063c3c0821d051101fe03a802b106602cc75680470832010c27185010f02361c21985a101ee063203ac0cb06aa00ac02380b310660bd405d800504ee010c1c0837d09ae101420c84db1d5a140403a86d1060a028c10e87831b161e0409a832d0a56006c009818f05be31c45a382b680eb01fc03a40cb8176011c01580b31066001413b84db1d5a106414740bb805610dc0234075805620cc29180470832006c00983711ac605cc042807519d23512059c0b3024e00142698d99005620cc023843704f210cc23d84f6816b0d4438640b38166134c1968dba8167134c0238419005620cc1c0837d080a04d4127862b06ce1e0c6c587ff107e12e477940958f52065c0d88d5481131b8404481a70356064c6a74089847206540d7407590de222c2718f27111d019e1ab86b280c30c8c5fa404780c20e740234061808e0e041be8e88808f00ac4198047084a011c1bf801b00260df40308d731ad6022467183b510290186023804300ea184c033806080eb010c03a8619008e05f203ac0470a56148c2d180750cfe1a8a03ac0130a4605cc6a0801b008e022403a821680c3226c48185bb1211011e2918013008e01840b98d4080c3011c0308095008e02ca030c01306fa008479a8d7b017206e40308cfc8167033c6bd409586fe006c009837d04e6011c009852302e635041d7804306fe006c01086190486377c06583e71aea35f46a98d09017601d61218ddf19ca065c6a94047805608ec419400581463e0c5b984a3008e106424d86910d2600ac4198075124e249445284e1097213ec3c18d8b1de618ac00240758086105464f404789360e041be83ff008d01a627084b9064a0166363869e808f010c1bf802b1066004c1be8021016a011c6338c93189631d459b840b07a1011e0098021016a0004348837d008e01646a08c43012a2cba030c1d91141016620d881a808f249448785bf114900ae285850700561a447288d988057143c02181430036008428380c9008e3664157802b00ea31dc20a8b5e8057010c1bf8c690056317a023c04708fe06da023c059102a0dfc1be86bb15ea03445764043822e20cc0218143008e018408b88330086133409381a31b320dfc1be8c5b18de320c1d8848b11e9011e03081171066010c266812703463664023843102fe23d2030c061022e20cc021816900da122c48640618166068c08b8833008613342e2850f00da012c03480050c5601843e887df1e71018618d869b16a20fd425f80611206121448941a3822e141c41940b38086045c41980b3022e20cc240848b0a0e24f448581171066010c266812706fe009400d801306fa36640bf8111010e04141e3417f808e0dfc00d801306fa182c04383ac8167141c0f14005800a068a021c1171066010c023842f00c1010e152817f0166010a0bfc1170a1e20ca059c7f5028a045c419804700260df4010850b0a0e02cc1868c0b1b3205fc04f87fe82ff0df40bf8b3707ea2c9a186c2450036001c6cc82fb061a00040f542a5822e20cc283850b0d220f6c6cc404390ae010c48c42859a6234dc0ce8cc28473351c0cc8d56842f21fc44785bf10dd05fe2878b2d165e142c2838d98822f17140bf83d507ae045c40d82851021045e10b804704860d5411c83d7190613e40c883d509c205fc13c85c5003600841cd80c91e6a0cb41558b690a020a94707811687af05fc11d406780b2019a1eac04704f221121e5c085171108e60238279047221120fac32903e908e60bf823908321714763438583aa33d211cc2ab1e6a08e20cfcd3b1a86067c69a42b7929a23845328932850b12dc5984217808e09e4298852b0be105fe1428217008e3cd413c85c509c605fc25c883e82ff14043c087df02fd0a1615b8174842f0e041be8419042e3a240bac285107d011e1ea804708320184023883902ea207a023c38517a6004c01083cb02d2011c05883d6808f132c02383db85f236ea1e5c3cb02990f3e21b8d7a87970f3c1c28bd3079628ac1ea43cb999a0f2c1ebc69309e6142c1c0837d1b32101464b80cf819e251445885bb12310f560a383cf97a605a41e5c2f51065086e1b8821a854b0cb4093852b00360c141528bec870b2f4c34985310a56006c0108385024e0cdc1e583570bd606fc11f837301920a9462e43cb97a60e140b4814c870b1fd402585310a5617ac1c28021002602cc0aa814e808f132c02343859c2a0e121e3c58d174d0eb63aa8f5287430c8c0eb8130822f1e043c187df1b163ce408b894c873f000418682fb047e07b2062c23f01890e761be8ccd08010e6e11c8ec687333b6c6c48f4887130ca411e42f587320c3c13c8025003620441ab82210222))))) (q (q (q (ReplayFast.packedGroup 6 0xe44468881031221ca01cc15b02ba057c0ac85a7062200d401c8b7a834f008c00880f3003202140d7885b108e061c0d341af8022006404280e10fee069e0ad815905ae0a1468781931a19068e2638f0681b3056c0af80d8831f1204403880d010e20ec190806d105106361268270831309346e54173868605cc532418781c6039442640878a1e122c0088019010e061c29684810756121c2928397004603e40ad8159031a23340c480e3109a28a4341867f0d5a21c20c6c50f0916004400c80870a5a12041d584870a4a0e5c0728813031306240c68d17077e344a0c6c3b5077234520c4ccaf195a0ec46584187890e20820c2c2370d9905fe61d8da082e71f743678074823f0b2c16788ca8137056c00880190046049c07a80f302e6043c0bf8185109a040c5d08b9b16ea0a4c08f80e3176e2b6c46982c1013619e42448ba517522eb41db88cc830b008c00c8173021e30e40ad8159030a09945cc8291177d06165be829116e905fe011801902e6043c008812701ea03cc42788c901c22dd40828b8511d505ce180815b0032008c0af817281eb0044011815f02b20a0c140864901e905f644b80e1109105d6462873a82e70ae471282ba81570d6411140a586b206fc09383370622095c6cf80a50156009a0b5c41d082d05a60b489e70846277a0b4c429083e28020b3cf4712fe26242db898a82cb0224436412f871e04f2095c1c507dd047608f811d1a15045e6c48e04822b0c6c790836481ef138425a86c714c903be27986b481d70c64097804681af313409e403f898203a410a402d820a3012014c02d0aea171400f815f0022149429983e501ae00a401f80eb06de1004189822504920ce440e8837102e20ec20e87b281d70be40f28249065a02c201fc15d02be007c188849d024e12bc64b83ff007e2c9440b40d78426091c1ab85e880df149c16e82510a52147403740d18cd21f0a067c31b046e39f2065c4b509fd02ee21e84dd08cd02ce27180ee800b001412940a3800a18ea050c0050c79023e0028ae880f700143224079800a2c5203bc00502d501c600282a280df00140c2405b800a03aa02cc0051c4d015e002863e80a7001429d4027800a009a027c4b909c20162026c4bf0fad00f61678cc68077000401d8bc717aa09a45bd403b9726099c1358b828073064c0d48ae2806b00045ee8bc3032e2b9a017c02f00f2323a017c03518de023458583bb00022f6401c8545055a0eec02d800117b200bc3d5403980022f640d8803a806b00045ec803500f2323c0cc8070806b014c051803d00ae00d464183c31a7a2c2a01ac053006a2e5c01c8dd10f3201dc652804d193e158c3e0403580022f6401e804f08ae14741c98c9907e601bc5a1803503b205941d4870316e61b74050406f807a115c1c9805707fa320c1e18b0b00de393202bc00117b2151401e8077194a014c256849b00ae01ec5de80b300722e5c22b8393080607a472681351616023c0178eec81671bfc6e885ed0f321b5436b8c011946056c2ac8ecc807300045ec80390d06328a03dc03d00ee3294029800117b23b4428e8683009e328c5cb86d71bae00e202bc08d16160e9c5de8bc9007a01dc6528459009e115c651851d07261b5c1d483fd0f3a2dcc13f8b42807b01dc652805318b601ec0468b0b01661a14647803d074e2ef201ec0bb00022f6401e80568177158c0008bd90aa20bf43ce85948167320c03d8c5b18460f3451f407b98b601e464783c1007501e6342805280ef19f402940718de63002029cc3b011a2c2c03b8c8f00a601c46378475019d01c60008bd90a8a06b401783bb055a1e646e8807a80a700045ec8077191e151403880531876023458581ad194a158c03c86f318de0eec156811d023e1e5c5de8b971c32035c08a812a80f301dc6528687191e30ec0008bd9011a2c2c0d68c01074602cc38583c11ba2316c7068459172d01de03b8679194901de0388053187600045ec808d161606b4017867f194616bc37f85ed07463784600407180e201dc6378587011a2c2c61d811d1da22ef203bc00500e2056c34b869500f2323c2bd80770a7501e661d808d161601e4067407b8176059a03cc56500022f642a2808d16160eec0298c3b035a0ab408f8797172e386406b812b08ba0442038c28d187600045ec808d161606b401783030612300415d82b908ea032a029cc3b00022f640468b0b035a00bc181830900a60a34038807b18020ae403c80cb98de397c3858dd10b5e328c33a80bb1a66323a03dc053187600045ec808d161606b401786970d2a1a4c03d8187030631bc3608077191e0eec2b28a4b146e010c3a74077987600045ec808d161606b417d83090aa6155474c8ca31eae099c51d407186060c2415d80770579014e61d808d1616014c03b80ce80a7014c65280710f7631ba038cc010ae6014c6528c3b00022f640468b0b035a00bc34a86930cee328c2d786ff0bda299c7648bbd00e211c45b9867303fe15f464f40539802014c61d800117b2023458581ad005e15c43858dd10b5e328c068807918de032c05940d19876023458580cf823a2ef2065ce591ead02ee0008bd904ce19dc65140b386060c2432882bb1c2d028e3428c8e80db0b541cc404b8d223944188400f801e392a021c54f1b0a3812018c251168d0016021837f014620cc0028127099a) (ReplayFast.packedGroup 6 0x20bc01ac1430161008e01a814f004602e40be8029015e231c448817b11e502be40482930522391a014c371187205fa011c029006a012c11280af004602e40ad801100320564471837106de06840fe8872804708940258035017200a4057880d0032008c1b8836f034205f40878c3905222eea057c83b1d020d0c06384c3102e02bc0f840c79d021e2c31581f1026a03ec01c4029829a031c0ad815906e20dac1b781a1094a1adc3fb84ab07da00a421f40b9818e39ac0ad80190046057c05c835b0425031e01a8245101a031c3498035009608947408127066e368419e883b06360d9439d8d870335031e4208035048a203402582251076200c325873b0fbe153c40e40b181ea00e201ac04b0a6614b4292815b0a6e031c0a7837106d60dbc10b883b0ff6200c3458325069a01240d0817f1b422104600812903fe202401a8bce80931a2c3fd801102b2007c0938bd7187202c43f88b41009206e4403421796e22dcc6d0414f8096089441d880d1006192c39d8d87029d08560428b0a84270aec15c8671022105fe1b5836f02fd05d60ba8c26841f012c41d81a1192e16e41a687fb047e200a0fec085095507c60ae8159066e07c20cdc803029f381440e404b829e3c740a7815d02be05341b5804a829f0dbc19d819b029d07ee18d803c83f3135435341e9856a0acc188400980ba024400441e784ae3cea0f2c66304b20af20f1c2411b3d047e08f8e6481430b7405041b7845206da036c31500d9077e1158c1283b30b2c78141d786562f6a010c3530041075616e81e6828313bc0a041cb80022f620e2c31d04c106e60ec825e825307fc0fe401d82520072050c359014106de1a081de80ef0b7403b41b384b218a20d8c357044106be0df8ae083570c1c27f41998ff608940cc81a786562f9a0d0c15d02be1a4c1ab8310833320343fd82251d020cdc5f34193878a07ec79c418982b606240c98d4b033235720c9c193035635520cfc3191e19066e6df80388157056c0ae80aa831f12e408a418788460e320bec15b06560dac6008bff1b410546318862f0a3504ce0af815906620a0208fc6e90f061c8a07dc15f02b239e201fc43d007d01260af81590506012414040f389e63d0206cc4e31c0d02e642088030086207204fc4e3013712e427f408989721e2a01dc11f11920b54471400780760b8400382f302be0564141867f00760b840ad815901121fda045c15b02b234ec78b8d58810f058c69d403b8076001c1ab8840807700ec0038355010e022c3fd87f702b60564113817b1a5e058c403408b800e0d4c404408791260d4c1aa88b9116e1a3400c8023021e040c04386f51991021e1a9835511720b2c126831d067a1ca435f826f06d2347a01dc00706aa0d4c1ab833d0076021c457894911b623bc04588c2810f021c003835506a60d5c19e868b09c6026c46f88b311e6231c19081bd049a1afc37a8e068137001c1aa809b116e0d4c1aa88b90032008c087810305960da4691409b810e138c25c800706a60cf40a880190046026c3578f390c3a15a42e788070c62043c04f87ed0eca0e0c750409f82b6027c6a5829b1a41027e0ad81f90206347204dc00706a6333c40440878072001c1aa835306ae0cf4454894111da230404588d8807718ac5148011003e001c17986a709aa02e4259802301ba03ec1aa835306ae0cf4043803b11be23cc463891b10ce24bc18e824d037a04cc04f80e90dce2c4c398403b8046004407d809b11922344426809f00763baa04dc31d0d1a026c42d88bf11d224440de86ee81370c743468159013622e4473884f037a04cc04f80e90dce3c14676409b863a1a340ac824d0116212c45d8dcd01d2027c3738ced0d8633ba045c24d0d1a388437a8b58810f001c1a983571166225c44c88a71092373401dcbc50dcd00d607f80d8800f001c01d803510d900ee003803b0072021c16f80350d121a44349815910e22234448888510e60c8425c824d06962f6461081cb03aa1cc46224087800e0bec1b9403b800e0bec11e403582b6056401a8c0103262f6201ac15b013600d2003c15d02be001c1978086800f00ec0ae801902be0db4003403b81e6063c0be808b007622aa0b2c6b10bee140201dc8af065a21242638329112e056401c88a900761e0c28188a2811705942d0808a82cb056c0ac816482fb061c0c7408b8022006404540078622049c0be8006830f0cb40c3817d02b2066c1c28cf9033705640ec81d71a7505f6008801f016103ce0c3818f06da0ca40be886d01e6225a0bec32d0022007c3fb817d0162066a0bec15b02b207640eb817c8337056c0ac819f03aa0a140cd8cf0833f056c0ac8cf7194e065c679418f82ba057c043c0870621061e64b81871b4106260ad8159033d05f66608285034234ba079c36d065a0ca40ad815901e60b5c1428cd1032e351a079c15b02b203cc142819b036632fa079c023002203cc0ad8163032606a40be8caa830f0cb419487f11076201c2638d8f0729026e00880190109021e0088019003e049c05880068077362c37483210f96374a01cc0870a4a00440ae80230a6e057c0c7814301e6121c327803906e20dbc1b5809b06221a4c01d88df11a6236c426835109de061c73180ff020603644644039900e121c0118011031e050c07980870032069c162836906da0b7c04287f101c2)) (q (ReplayFast.packedGroup 6 0x27541c581150f16309c2a3873b1b0e1f7c1e286af0d6218742b48157881e1e32008ca1712b23a7c5088011029336fc50a40d58d9a27f2008c011130a097441380d513aa0154099ca130e8a1f443ef8f2913f9035603d84c7064613bc1a8868d18a204543c5873b0b7a16d403c8d870fbe1cc466486af0d62035414c861f0ad2055a094c2c3129d006616e82e1138a00644ea401183e613bc1a88827066225b409789d506320d9439d873d1b0e1f7c3748cc9078a1ac40948011142204cc509818513f904ce79582411b4e2852008c07b071a123c20780108253197c7598a15098a13044f88129140d04be11f82e118c104b611b896c81eb03d4087cf35142903d61a1831b01a2271408182cf019604ba00fc01f13f9032e27689fc8157050c50840a38dea1f8c45e8cc90ca203fc0124095848a3632018c35305b600c203dc07b014612ec27180950156032c27f868b05da1e043c181e11b0e1ba407f810f11fe04143478e07127623744788671004902ae04a80a3026601ec25d894b0d16032a04ac1590156028c271813300f612ec0968095019613fc17387830dd205240d88bf5126102ae05184e300f612ec27f87830dd202ac268815b1cca03d20adc07b014612ec06582ed070502ae03d80a30976032c17683830cca02aa0acc07b014612ec09680950196052426883750fca115462c414f8cda0092099c0a309c201ec25d837b06f21a34755403589a200d435040c78c9206d205cc6870b3e06cc01440ad80b61a1c2cf8443005102ae49488d7014601ec6e680e90dd61dac05c40a7814e02b4013407b80f6028c055868d026502ae03d80a3015620f477d80c6822f37ac79440c790321a3425b80ca81730dd41bd84b508a101ee3f9807b012a3cd4063810f022e02e449a81b111f504ce25c80ca822f24ec0d888fe821f0d7c05540c78fe63cd4063894a81970dec1bc84e31d55031e04a89430173138c1bc837b0d1612e43998783013501ee082807a815702540a6407b81460ddc1bd84dd08ce1dd437e80cb027a0bb403d84b7097202ac42888551df6218a055c0ab11fe23dc19d80fc81570cb440c80fd1079029634186a68147025441840a182f60a8204ac0c70266050c051809510be02944344095812a028426080b906ea0dec1bc868d0e6a1d9c05540958172028c063893f020a025205cc0a3018e13bc274893e814704cc0a180b8812b0284260813306ea0dec1bb846700f61dc434587691296025422740a1818e043c08b88f909d2028c48080a10eea1bf470380d111c9045e0518143108602e6352883d018e02e441540fb847e07d205cc0ef0ca213a4345837b06ee0de4082846b0ee21ccc26387f28147031c087837b06ee028c47c84e706a2041408b870c81470d4405184ef0171028e07d80c7014503ee09980c701f6029449440fb81ba03ec263883c81f71a34063837b06f213bc1a887330dea1c3441540c7829e05642628479021e0dd41bd83791046038c22887670eda1bc444e8bf5107a0b9c07d80c682b3053c23c837506f6206441184c101c611443b686f1113a018441e8e150ff9053e3f981430267043c407407b86f60ddc03d41298c9a367208bcdf308cd043e24080cb105503ee277873481eb36f446b40cb89d202846f98eda8193194414f407b80f61dc423340c7901e1a9442140b98e1a1bdc36480a081630c6c7a440af8eea1bf456940ab81c61142052c4e901421dd437e80b48147050c42f40a186f60ddc0828466812b18ac001408f865238a2045c9f70836280a042cd870fbe064a03dc37906f61cca026ca65009a1f6c2498739019501e617581d1039a2c7c0984077846a061a038c7410e721cec3ef834509c212e40b2818e800b0014052406f800a01ba031c0050721016e00280a280af00140504053800a023a025c00500f501260028076807700140384039800a016a01ac00500ad00a60028052804f0014013402380c63982003c5d3040900160028023034e001a011c0230fee0664118880c80471fdc00281890d0a022a00fc1170c9500667038d89067d004606980330011001601480110046089400c801f000a0c6c420881d184e0d14275873b0fbe1ac42e280c9015600f4404400580460014121880c8053008c002815d02b617841ae82230032007c0644011809620ea002c04b10760014011815b02ba00d401c8011101a21041b5823f118a1fec3e88036802300d40ad80110032056447e837100520f2c4444039806a008c41b880d06e20dbc0d0823f041e012201ac30f000b008c025815b002200640ac882f006a00141b8836f034208fc04284ab192e223443685b911110016011835d0d262034008815d0032007c7408005007100d6420882f0fee00ec01a880d02b6056469a80110032021416c8cc51a7e06943428d42807720bc01a8023015e056c008801902be056403c80951aa22e247498e6d1c7a04cc01d409582b6004400c8159010a1a1404a4079804602bc0ad8011003205640ca819700f20d640588085012a1a0433d803901f633ac6e48cbd05362022058c01919ae39b4099803880f3065c01a8023015e02c40088019010a14cc2968525161201e401c40b18046012c112815b0022006418181cb180202c40cb82148163056c0ae888d02ea21d2057c249006b0dc41b780348047053c1b8836f0046) (q (ReplayFast.packedGroup 6 0x138420d83eb1c0a030c2e98f0a803f071c703401188463c9a004c0111e6a002400883391e3a01c2008c0cb142a004402e8a11003e03d40a189d4803f00244ac804913aa0d0c0418a13003e267403b803313f901de19386f51b0e1ba46c5873b088a197c3a1836506c609a404c82251d7a26c2019c00906860724413813f027a02fc06080330e7a033c4b6401f845e007a024c959001200441958077133a08fc6d386f5009101de4ac832703e601dc37a86e917ea281c242896d13fa03344f1808d01860204654404981a20122041c959064e0044079899d069a02244ea80911b0e1cec04183648123004407980771339022600880f3133a131c004832b06ae09141b989fd1c0a1bd4374868f05c226c202ec05d142901de70289fc80671ba46c5803280bb12e400480111d3e0cdc03b899d037e27f402e89d506860c6c0438a1308463d2c70089f1044a2b82043c1bf06ba178412086d103c50176008835d00120cdc0938693037e0c4412589fd097208fc0eb82c500ba284c2818781027236344e2405d86ba1a4c18882e903ee017431282a91c8901de25c8076810708b44b64077869a27f401ac0c3112900260048035142a0cec03b8f1d142100d63458985006a275418b83430012004403b8a110106284c11a8c2d0b72255c39e873f097e362c3dc8a070d36021c4ce8f3f13fa1714304842101d1021e0de81b7038a026457889b0810701dc508803513aa261400880f30122267203bc0351d1901866da82b0806b002479a80090286284427180351426261450a85b9064a176c21189fc806b00240878009006a2674121808680bb03cc50882430106017201ac9fd09da00247028d870f02050c04d8a108013032c04489d5068601844ac89850022209c0558a13185a1cec39e8d870dd204fc09e80d5133a00245088f1d1e7e0cd42f185e51362373401a8a06801301ec1a18c2d0e7a1ba411a864100ee067c77580d3013a002206ac9850156284c0ef89fc815702244ea8985002227f4055899d01e6052a055c34304523a54702408980c225644c280110d4a284427186410d4a284477d89f113fa29a43ae82b080c325644c28a1500c2275406584c70686255c5098323002202444ce80f3142202246ff40918452007a030c959130a285426380cb00c226c40488a9d1425024650a895900c226c400889fd015626740798a110122131c3c084fe81571a2c1a68e050dea361c1318e20812327f46c38e0501a901864ac8011012202ac50987450fb6141406f8a111bf617144fe879500c2108450380e9890a278a06fc7450fb61ce4263850313f902ae4ac801113fa02ac06ac99d01e6051a055c3290d160c8c0f9834d037a381406180cd0dea341435f83710496227a048c011044a00646c380830093381c4e24011942e00444ce804313f900ce03d8327098e1114098866b01a600cc767404786a21a346c387df05321cc2008ca170022012479a80468093285c0088a1500922614023822501aa021e0a18a1109720cb46c6805d9e122712024ca15142e00440238225009226c4190805d1426021c09689d4810f06fc1aa871b0fa219ac07089f080bb285450b8011009226c41908047044a021c4ea805d037e0d441ac871b12da1cec1698362810f02440554049825e275418d8047024e012402ec03d1389011e02e89d5008e02244c24047808e285404389b100ba27544ac82251c2a27c426280df140e134479640df81d2373407586e7058a0b1c6f689c4810f011c3328a14808f256402e89d506320894277835101be26140df808713622b9435885c5022a369c3e582f3008e1c6c39d411586a21bd439e83c506c602f4163821f06b2271206fc05d01ab2754044c23112d9021e18c84ef06a20cc46d3896d0fc61bd439e86af19920d8c32880ff058a0b3476189c480bb256402e8a151456051a038ce9f142101761aa8225064e081c4c280190cc2271416f8dec8033131c37387d107420e52008ca170022017400c810f104e07cc4d889d500e228441a8831506ca1cf46c589b114ca121c503407180f613bc1a8831506ca1cec3ef86b10d5e15a46c383c50112063c038838b0c5e18c40ab401980ba004450b80190d220cb44d880d5130a021c4b68e2f02c60dc439b40878d2203544c2832d136225b4717808681ab0d541968127037e08fc5b081d70082035200cc05d0156285402e8a170972037c00c8a1281c306fc11f8ae081bf090c1968b6905be03564e2811319a5024612184b906aa13bc0df81af0e3627c43c082b113f9017600889b1142e13bc1a8882712b20c7c74f8a1101c227541b2873b0e7a361c3ef86e919920f1435786b11b9a01742b48a070122285406f80d51425037e27783510fbe1ac42e28f2b130a394c4f880fd025610bc30982f305ee00d42bd88c4812301ec18f83650e7a1ba4263878b022a197c22285a50122037c0a840e19d3e28444ac80111362285c0708a2b1429038610389850266131c1aa84ef06a2090c070868f1cc61b9c081871b138a0bdc6c6414982c6393c1b88d3e8033289c4fe4011942e00440ac8a11029213bc0a189d5184e0c6c01e873b138a0d641288019168d05660088a1702b22d3450a415982b2284c0ad89d500e2309a0adc12f130a00dc3e88d8b1b0e028c5ac89c482b301ec25c81f309de0d4441385f300aa) (ReplayFast.packedGroup 6 0x160028e9f1d1a0cb4044801b00123cd425b84dd09fe1e0c6c587811b0e01bc09d8f09017a022c09c842702ce13e41e7408b896e13fc3c18d8b011604c409982430bc21e845b44005800a12dc05b8f09137502de002808901f602dc74f8f35096e021c0ab84dd096e0e0c78482e31e96272a043c32b010d03ee002801b001212dc26e84ff0f02361c0378e7a800b022434984f9000a042c07d81d2821712dc00d8123000a0cc404482db016e027474f8f3509ba12dc1c1806f05c6268c7a589a0800b022425b801b02163a7c7468693000a002405e84dd186613fa085c01b0216002408784b70245043e25b8095021e0b5c037898e821712dc00d810b024700240378992821713e404a82df086e04546af40b780360022011c6210045022674680b70112006c74f800909ba12dc08589b9169a1b1c096410b8112006c74f800909ba12dc27f87830ed2362c094812c811312dc00d8e9f0012137427f87830ed2048c510810b09ba12dc0448a23025303745148a0f0c56365a091c0950091043606d8122821726e4024806f01f62692076c01b00f2002205bc01b001212dc03c408b8836022c177898080f30d441c1406f869a0e0a014c34500320c6c59a804700f20e5200cc73b00323142013c66d06b2049c19982dd00de094412a8155021a3194014810b00ae30f407680270506070c05b40818b8e2f3a03dc3430101006e27c801b029901066c58036803701ec00d8e9f13da010400989f6813f027c060cdb5006d006e74f832d0036090c03d8d8d006700cc78489be814b37746c6407b80f6006c060842709c613d425b8f41014a13fa075c1b10299030603d84f9029a138c25b85010f02361c70384f500363d0405280c102521dec07580131c16254a075ce0b139503060068e0b12f50296705812a80f701ec0528e9f1e6a138c3c18d8b0f021f7c006812d02723ca421380ea814b3a7c00684b709f2138c05280c10a0226040a684e300360d54121832d1b1a3cd404582ef0fa2361c77382ef0fa20c9433089c0814b3a7c00d84f9029a138c3c08d871c0e1e0c6c5800d04860cb45b48d8d12f60bbc4e584d90149055616e8ec281430284537415189c609ea095c7811b0e381c4e440a1944e29aa03dc4e3096e13fa034c24b1b5900d616880a08037006c4cb8e8d006600d2020c07b002227d201ac01b069a01a401a804080d3010c4f64041957a3c24020401b82a204ac14a801b0836280c50282ef0fa2382c6c380d91381006e0a881c90256106c14a8a03003601a20a8c12b083600344c04139943e0bbc4c4412b801a0a540958133934625dc3bd84df133104c64bd877b139504b651182ef131904ae14a800d06ce1e046c38e0509c603ae4c0877b1405031679884d91d3d030625b82b0816f09f4075403b8a4e00ea008c4df0021023e1a9808e810b0c5c2cb4083801a0022037c35900dd01ee006897e80c32a0c0ea8a7c8083382c54c4023888201ea00dc9ed0b7e2602006c4f91d1a006c0068017847e0cac0df8138801b3a3400b80950036005c74684f9032201540118df1001a0d5411f81bf06560e7c0f685210621008e00d80171d1a00cc195812b09f2064411f835506e606fc6fc80c50bbe021426d804900c213fa00bce8d003613e40c8823f06560d541b981bf03e60d7c0e48017026610dc08a8c831ab60c4402082a9054e354c0988d7f1a5602dc01140179d1a006c27c8191047e0cac1aa837303620b8400b8df1010502161aa82e1025a3794738867d08ed020e1aa823f037e0cac0aa839f01821b42030c71b0f0101364d280c31409006e23e804d1d1a006c12284f9028e020c17f8ae10cca03cc19e81f502a2012475885c50c32120c219404d89f2051c00d8e8d002603cc0a884e3048a0cac6c6804d02b205741b984ff05fe1e0457080851ab21ec4030415d81e605440268159069e3ac42e286851d1a006c122861482b73c244e041599346266c074898e80c303cc03089ca82a306c4746401b82a2385474681b10035054623e8e8d0362120c0a841579e1227220a8c0f302a2138c0b483670f02361c3ef8e05140229cc50240499e12273200dc033022a006a019c9ef01ba39d200dc1510092006c500803313e905464d08999144e2692024ca21140a01244fc413995be051a099c1bf17e206fc099813881ab035469141318262356a002c23f018a060c002414b892e395a09fc10b03cd04f609e8cd5032e353209ec1ad199504e624c81ea8197125c2508404802f0d541958df9018a005c297851f18ca016200bc355037e31746fc8017019504ce5f88e1e8263354c0ce8ce4821b060c0868e6e825b12a42238310825713d47a04119884626d208ac1150846106c4fa41159402109c4f6410f92e225ac4b1804912d103d62718d4880c326fc4e189a71382018453240e5940626b407489fa809b283c4dc80e51446283c02689b880fb023403e40f3897212d450640eb800209d2074c0e50099037e165818c807700ec2ee806681ab046468840d38306368a065c52f04b503062978e34817f19743bc80be80f701ec3bb40bf80f61d92055c2451bb102561958094813b0914607409b8692040c0718e62812309040d7408986423d2a041c245071102061678afe80ef1944038c0251c76008202ec0c31a05012627685cb01863814365816a8067)))) (q (q (ReplayFast.packedGroup 6 0x360748982800b3a3400680771d3e004c002803b00ae02cc4da897909c63c9c4db4005818a001400684f9002e06c4004825d1d3e0cb400284d7001a02e401d84f900b6018c25c80e91dea1e0c6c58037014e260c4b08f09009625ea031c98b12e60b5c0a4405b943e25c44c484b905ae058c7848d3f05be2722006c0051df60034012804d007626dc4da80a5013e03e2006c00500b6003400480630972001408f806f1dea25444b1878516220b5c372810c80c70034004811f09ba268c4af8973020a0d3458882d70175016e01d81b10012016c25c8063097201bc77a80c112ed018e03789a080b700ec04b8a1e80770d5c27c8e9f007606c402d8073012a0334089818b000a02ac035848c80b73a7c196805b05d217841218b690cf6185202dce9f036200241968f3500ae13e4002805b00c6029401240638226018c08489a280c70334045807c80b7016c03140a5936e01d625c806e80970b7c6f18669014a01d402582110d0e12240468219027902e67208efd026d01d662084a100ea12246f440979316268c0ef8a0281170d3470280c30dea1bec3b4808b12c225944b9831d037a093434582f08117097409589cb12f6022c002810505ae058c4e18d01023633fa03ec999138204ac4b5405b9bc60b7c6c6860d00b501ae04b80ab162200e41d2807c80c70d5c01d81b11bc6310416f86691b1a1764307860d093e02e40948b39091a11cc58d806b0cde018a090c1a9024104ae164809d869a0272094ced503ca193c2ac814a80430ca401040b781a202da091c347024502a62608bde811712fc045403b8a3a00ea026c25d0099006e12e801a812f02a404b40658682019208dc17702e2390471940f5931a03d44c4411981b6398a088c5a90bae1c943da4011940a28840088a2281eb289c4c040f389720d34061841f01e902ce08c89ac814f108c4c040a1814e04da044ca27140501fe648818080af13e40a6805704ba013403bc00509f2005a02bce8d00ae097402a804c80c30d4401640579d1a3a7c04484f9014200240828057143e12e403c83831dea3c2417187810f0627243b78d8b02a602cc34e8ac90c5601da02bce9f0142002402b84b900f20e0c77a8f0905c61e043c1876f1b1600dc34e862b00c2054c4bd4061820a13e403080b3036a29ec03f807080c329b40308a6a80af3a7c05080090112015c0a9848901e60d9c3c08d8701b2272a079c42913d1015e079810504ba01341aa8333024e13e403c8ef51e121e043b789cb04a202cc6328acb00ae01de38080770369028674f808904ba01340d8847d004e02840888156814304a425c8f0902360282094c0f31e122a7c5138a9a80a70d74029820d160504760078c70823700444e04115820a002207dcc6500ad035606a80fa806300c4501404d80363a3401284f9000a07bc03784b9096a04541a9804d0166031c08d4115820a01bc00281ef08ba044c25c80cd022a340a059c3290d2602dc05940d79a420dc4691404d81b60d3426e845d00de041424880d70e3e0b143288ed51c76376a00dc00900363a32018c41f13d1006e01281b100363bec08e84b9069a138c44a84ff025200c40264129869a2254061815a824706f411382008067153c3f187e70fd21c6437d8032823b280c0218a2282372b140218aca822b030c5014111897212d4563410f8186280205dc0db01ad02ce0ea8c410302008425281e880c310f408284b509c6108c27e80b30f021e0c1768d870ede1ccc05d813a804b263c74680610049042e25c811080c33a34002810b03de0b8427c81b1016e044c00481051a46042403082d11471042e0858025800a043c25c8f090049044603c89a4804b138c25c84ff0f02361c4d283510e0a332432880ff004a2642085c4f9028e044425c86930652049c784810b13210446002810f83de268a085c021011d02de70580b6806300c43c0410989723c244c840d5823a035207dccbd19ae046c65940bb882202ea04bc1c1012d03e6041897881db108c50140ad96522d1a02dc6691bc61a1c2ec85dd00b501d67208074813b09340bd8ad3021231e2019c3510d1a06f42e980c30d7e00cc104407582ee1012019c2970281001e1148006802b1c5c3978034800b3a3400a8005006500567468059002a3a7c1998127171601d4010c2db0cd236346f1820b0b5a008203ac01500b2006c27c80b6802b3a340628e9f00b2001400d8015015a01d407c801b000a016474f801500ea02b477a87811b0e001476d89d080eb02b45608aa115222afc25c834300ea1d0439c809c815b002473a832d09f231043348d8d1bc60f2408a84371afe045427c84371902342426e81051a5611cc6ba845f1d5610444f6401580b2001400d801501da02b407cc4b9154601b454a40ad9dea1e046c3866905d202b2076cac115422a4425c831b0686138c16a81aa802b3a7c02c801b09f20cb416f8b69002902b676d806f150d02762818ab880b30a5473a80ed000a27e200ec32b0139005619683570d2619a46f182df012a016472185d90bba0074056800f022203e400a813680b30d5c3348de318820b7c05285d90bba1834307849f057e079405680b90616166402c848d0ab20fa205bc6691bc62c6416e85d90bba02b4246408b8c66365a002c30f000901ce2f08de300e500861ec85eb0b020082044cb4d1d3d) (q (ReplayFast.packedGroup 6 0x12c0a1803f12b900d6240804a802f26d4025801701a20b740238a2101fe0414004866d1d8626840218a00802f272402880351442005c4b84035809636fc50f803503f6276200bc03513b2012c6df8a1f0cce00e44d08d870e76005a028c04b1b7e287c01a89d9063600242748105008e01ec4e44047806a01444ec403580b203fc025803500a6011c51080090226332403881b5018e1bd40a1862b14161da4054895c80b300d4510835109de012c02c805f0286257202fc04b1b7e287c73180e3090e282a02cc103020a27240a7800880a7194407f803514420d44277804b1b7e287c0238009022600b45058143018e04644ae4047806a288466486f50dd2012c6df8a1f0286257444e8046806b012c077828b006901460288a211992361c39d804b1b7e287c05882d912e10146068804a806b012c2798df70b8a0d5c02889a1069a00d44e48e0b04a20b6c0fa82b9001208940bc870d0df21c640878202806b012c0778651020600e437b872f006a25c2028c04b028625743528a1f06ae0ca44b88a0109da01440fa837313920b14081803901361bdc50586e5024a12144f34051809625c4077865106ae13cc6fb83290d260dc4108820d1cfe27241a4810300720b445d086f700d20c42023c479141500e670384ed140100c61a982df06520944038811d1da900060268371000200ac0188c970072016c168804f06aa0ca412880fb050500e60158047007208fc01b8371000236aa023c04700a2008c1b8800106520a041258ea7009e0a1c0188c9706aa191c11080530012032477c405180020dc4143862b06523a9c0278031047e00dc321800d064a1a6c5e287d0808f19941b880db00620004006805101e204d401d84bf047e00dc19283551a7e33ec34f81cf0fa2362c6c380590046011c051804e80b3088403f800915a6013a018c23f006e090c02580590b723bec006400186e208fc0008eff048600c4020c037009601642dc800d065e07e2018c001007208fc77f8efd1ac634641348d8080030004121823f00be012c0158037001a16e40208031192e358c168804f011e054c105807f004e00ec328802300c20022020c05f001a090c025823f006e28c40008161044a16e464b8325072a1f443ec87df0e2a07740ed8b5d013206ec020808f0802032c02784190f2a17140128dc51e7a008a02fc22502c20ca4121804b047e00dc07e8f3500821bb4018405b80720b5c015405982ce28ac02080370b76012a009c0590026003202cc05900b60cb4027803901be00ec26982cb020606c4089802b00be00dc05c81631a35017e01581b10012021c04e804c80b7013c01c80df00760b2c126802301ce11f40044059809e040c025805900460204012405980720094025804f0596040c190824d0362044c02c86e30e4e1f446f7802b0082016c06d826d0242035a02dcb1101ae08cc01b405989da396a02bc04b001a16dc0204051801a0144018404587be01141cb4005800a189a027c005138d0136002899e8097001450c4049800a275a020c00513e500ee0028a08807300144d94037800a261a018c00512b500ae002896e804b00144ff4023800a287200dc00513c9005e18d822d05b20d82008c4e7068a1a34263801900be361c3ef8cc9078a22f479c865908c21cd404984130221003650d80059d3e001427c814d001a015c00b80c5136e12e4121832d1e1236344d34005802212e40068057000a26e400d89b4802313e45b28011001a015c4d480dd136d0046008800d00ae26d44d784b5003500460068057000a26e2006c30f001a008c25c801100f20024074847d09723c244e1400d802e00347468243065a3632011ce8d001a031400b800500b202444c5831d04860d54008868d06a2008c4e582cb049a036408186f50dee2f3c35f872f0b8a06ec780829c80470044746832d001a031400b800500b20094121802b0012008c3c0836708f600c2012c017048603145068151004900ae0ec80259b1a272a011c7df1b0e135c1e28cc91e7222f405e80ff0b8a19440b680d3007204fc050400d9d1a0044270800500b2005c00684b9064213fc02787831b16038434e86310c5e138425c84ff0f06362c3c087df004600dc2da8835140201e47848f39117a174405f400d801a3a3400880dd143e03b408b8a02801b3a34008800500b2005c01280e90642282c02785b901c20032012c01106a200940b483670f021f7c01584b514163c444fd402b80220a540448a1e804b004401284830011009603c8105096a2f3c50585c713f5008e00280f48023004400b8e8d04860cb401184b9000a363402440119d1a008c34c80051442004425c800500b2005c77a80e10f0601044c64023800a01644ed8efb1445006e51389ac8023001400880831319005e14a804b002e00ac012844909c600144d189a5100225dc00d868b09720c841a88999009e22540f087051d6216d42de81010ad2104c0118eaa80570a5400b80830037001408589a2802f0a54025802b0036020c1a684e3091201343468043002e26044d6831d037a019427f8f0913a61e044e082df007501360028a23140a03cc4f5402b852a012c244804d00de00ac25c8030809b001403a8a2280970a54025804d00b600944cd80f71345016e02180e4809700145078a23009a03a44dc403b86a602b200bc4b91405) (ReplayFast.packedGroup 5 0x1a008c3b3000d00361d8800680130f0c00340058aaa0112001c481000305340a38011000a0b6c1a98333000600041b940038006002407580510045000e0a3810509d21174008800505b60ccc09381530076004c0118351199200b437a86fb0ca2362c3f480711e4a18ac0068003012a00c2006c011028e2d34006800502a600ec25f8a731de60134097803680272e2c05b8020800b013c0098009015e0012009c04f002606c40248be3001a0c6c025807a800b013c5f1800d08ba041c0028651002a004c0a3801106660d5c170806702260dcc00080250792017200ac017009100160278107000a00ec6ca84e500490016027810708ba2f8c008814d05c2044c0028d2d0006003400881470b72015c5678036800b0534009814700220ccc5b4801d006e0094002804f009a030c00a802a8027008c0a68be3001a00440278019007612fc5ac86f51b16004c01b83251de61a7c315804100aa01340198024802700440978012803311f45c88008802300440a6401380a20132008c013028e0cb46c6800103e6004c16f8025019a030c02d8d06800f001c0088a2b0035004600f801112aa00644f4889d13c1007e243801a8033006c3738d87003e0064004401f95a602d44de80d113d50066240801a8023001c0a1801a800f273c003803f13d2014c5b2400793d600bc4be8345000e277c27586af0fd61b3c7a78c50800f1944021802f003e0d143468b6512fa277c2758007132a009c4aa84c7003200440148d870fbe00244de83c519921ac427880bd082603fc2e28da30e6a1bcc21d402796ca00bc0238a710d5200e44d5803d137a009c02f4039808600e45b24043808e27a2017c04716ca27a4017803982e627840368038805f011c4f4831b03920d7c277807b137a00bc4ca804313bd011e0238b64803f007c030897d00b2259c11b831b0d9a277a00fc96716ca277400f804713d1016670a89e8805f0a344be89ab139e26f40178d91024e3a0c4aa4047868a016418a82d506c61cec6c3870d008d018604289de80bf27ac004805f05b2259a02fc3510e1a361c39d80b113d201666df89aa802f0c6c00b403f9e6a1a640b7803e80a71a64240800901a226f416789e906360e62028c0430049012e2768024807f2f8c00640138026051a00ac0150245007e18d801e806b0f4c1f8401f870e033a00bc4e900f5000e00b80350012000c03689d8800700d400484e9002e012c0018a2101de194400f80d11391000e01a80090006287c00b8351007e068c4ae403f8286012a001c003007e0512023c481001100fe19d8f1d009500e623c80088007005c01a800901ba012c001862b1416))) (q (ReplayFast.packedGroup 3 0x452006c003001e007c0108e97004e00346f38773002900366f380110056003400d8d768023379c6b680111af1005e0118025000e00246924013811a004a00ac0190052005400b8ce6803335e46ba801919c9005600a8028805735b46b380151add00460088d748017373c1d2851d001500a66bb800919bd008e65c8cb5003632ea000c00109160232009c0230025009e28780008027004c6b640259a52007469340238046003400b8cda8047337c00e8d66802733940098d748017002c1cb4021890e000200fc48b0001001e1e08006803b0efc003401b877a001a00cc3bb000d005e1dc8006802b0edc0034013876a) (q (ReplayFast.packedGroup 2 0x6c673400999b600246b740058002007c013868500090006006800f00010036006801f1bcd004600180348003007c001800d0002004401a8027002d003600f8001004e004a002c08d002900060008005004e006400f8014800b008472e8005001a035200cc0030042007c00540118006007c2bc400f8006) (ReplayFast.packedGroup 1 0x9c0008685003e000c0108005002200246bc8ce5000e002c6b64009801a002c004400d803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21193 : (runProg 6 (evenMask 217) (s21193,get4 s21193 0) p21193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h64 h72 h76 h79 h80 h84 h103 h108 h118 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s21193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3993 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1169,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1169,Z1169⟩,⟨(R Z1973 u118 118),(R (R Z6448 u64 64) u128 128),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2852⟩,⟨⟨(R u12 Z161 12),(R Z4286 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1354,Z5526,Z1354,Z1354⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6627 u64 64) u128 128),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4551,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1491 93),Z6016,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7057,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3489⟩,⟨⟨Z962,(R (R (R Z4805 u8 8) u72 72) u103 103),Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6188,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R (R (R Z7847 u64 64) u118 118) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4022 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1199,(R (R Z4900 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2036,(R (R Z6492 u64 64) u128 128),Z2036,Z2036⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z268 u8 8),Z4336,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1384,Z5719,Z1384,Z1384⟩,⟨(R u109 Z2319 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4628 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1507 29),Z6058,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),(R (R Z7342 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3547⟩,⟨⟨Z997,(R (R Z4822 u8 8) u72 72),Z997,Z997⟩,⟨Z1789,Z6250,Z1789,Z1789⟩,(R u124 Z2671 124),Z3806⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4046 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1231,(R Z5375 u84 84),Z1231,Z1231⟩,⟨Z2107,Z6538,Z2107,Z2107⟩,(R u124 Z2984 124)⟩,⟨⟨(R u15 Z318 15),Z4402,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1411,Z5805,Z1411,Z1411⟩,⟨(R u45 Z2336 45),Z6794,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3326⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4706,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1555 29),(R (R Z6098 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z6354,Z1834,Z1834⟩,Z2755,Z3847⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4168,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1316,(R Z5417 u84 84),Z1316,Z1316⟩,⟨Z2205,Z6578,Z2205,Z2205⟩,(R u124 Z3028 124)⟩,⟨⟨(R u12 Z471 12),Z4468,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u124 Z1452 124),Z5978,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2385 45),Z6857,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3385⟩,⟨⟨Z883,(R (R (R Z4784 u8 8) u72 72) u84 84),Z883,Z883⟩,⟨(R Z1627 u16 16),Z6146,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2576 49),(R (R Z7722 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3690⟩,⟨⟨Z1121,(R (R Z4861 u8 8) u72 72),Z1121,Z1121⟩,⟨(R u108 Z1861 108),Z6408,(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2822,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4002 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1174,(R (R Z4884 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1978,Z6460,Z1978,Z1978⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4298 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1358,(R Z5543 u103 103),Z1358,Z1358⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6660,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3105⟩,⟨⟨(R u15 Z531 15),Z4576,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1495 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2470 80),(R (R Z7151 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3498⟩,⟨⟨(R Z983 u84 84),(R (R Z4809 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1733,Z6202,Z1733,Z1733⟩,Z2626,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4026 u8 8) u72 72),Z35,Z35⟩,⟨Z1203,Z5093,Z1203,Z1203⟩,⟨Z2047,Z6500,Z2047,Z2047⟩,Z2942⟩,⟨⟨Z283,Z4350,Z283,Z283⟩,⟨Z1390,(R Z5762 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2323 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3211⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4651,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z6066,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z7371,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨Z1001,(R (R Z4827 u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1814 u103 103),Z6262,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2693 49),Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5380 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2136,(R Z6550 u118 118),Z2136,Z2136⟩,(R u124 Z2988 124)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4422,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1415,Z5849,Z1415,Z1415⟩,⟨(R u109 Z2357 109),Z6807,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3333⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4730,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6118,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2528 49),Z7572,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩,⟨⟨Z1095,(R (R Z4845 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1847,Z6362,Z1847,Z1847⟩,Z2796,Z3855⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4187,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,Z5441,Z1323,Z1323⟩,⟨(R Z2212 u44 44),Z6588,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3032 124)⟩,⟨⟨Z478,Z4486,Z478,Z478⟩,⟨(R u29 Z1473 29),Z5986,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R (R Z6877 u64 64) u118 118) u128 128),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3452⟩,⟨⟨Z908,(R (R (R Z4790 u8 8) u72 72) u84 84),Z908,Z908⟩,⟨(R u80 Z1638 80),Z6154,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2586 49),Z7742,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3708⟩,⟨⟨Z1135,(R (R Z4866 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1867,Z6416,Z1867,Z1867⟩,Z2835,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4008 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,(R (R Z4889 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1990,Z6472,Z1990,Z1990⟩,Z2885⟩,⟨⟨(R u1 Z195 1),(R Z4310 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1368,Z5619,Z1368,Z1368⟩,⟨(R u45 Z2298 45),(R Z6674 u118 118),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4594,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),Z6034,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩,⟨⟨Z988,(R (R Z4814 u8 8) u72 72),Z988,Z988⟩,⟨Z1750,Z6222,Z1750,Z1750⟩,(R Z2650 u60 60),Z3771⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4031 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1212,(R Z5323 u84 84),Z1212,Z1212⟩,⟨Z2073,Z6520,Z2073,Z2073⟩,Z2964⟩,⟨⟨(R Z294 u72 72),Z4364,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1395,Z5775,Z1395,Z1395⟩,⟨(R u109 Z2328 109),Z6756,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4671,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z7490,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩,⟨⟨Z1005,(R (R Z4832 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1819,(R Z6276 u118 118),Z1819,Z1819⟩,Z2736,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R Z5386 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),Z6558,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2999⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4434,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u12 Z1421 12),Z5956,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2361 109),Z6818,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3351⟩,⟨⟨Z830,(R (R Z4754 u8 8) u72 72),Z830,Z830⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6126,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2532 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3644⟩,⟨⟨Z1105,(R (R Z4850 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u108 Z1852 108),(R Z6382 u118 118),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2804,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4262 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,Z5471,Z1330,Z1330⟩,⟨(R u108 Z2225 108),Z6606,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3044⟩,⟨⟨Z504,Z4507,Z504,Z504⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5994,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2409 109),Z6946,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3458⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4795 u8 8) u72 72) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u80 Z1649 80),(R (R Z6166 u64 64) u128 128),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2590 49),Z7770,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3718⟩,⟨⟨(R Z1146 u118 118),(R (R Z4870 u8 8) u72 72),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u109 Z1906 109),(R Z6430 u118 118),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2839 u103 103),(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4015 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1195,(R (R Z4894 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2030,Z6480,Z2030,Z2030⟩,(R (R Z2890 u118 118) u128 128)⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨Z1376,(R Z5672 u103 103),Z1376,Z1376⟩,⟨(R u109 Z2315 109),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨(R u12 Z567 12),Z4616,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),Z6046,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2502 49),(R (R (R Z7286 u64 64) u118 118) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3540⟩,⟨⟨Z993,(R (R (R Z4818 u8 8) u72 72) u103 103),Z993,Z993⟩,⟨Z1763,Z6238,Z1763,Z1763⟩,(R Z2654 u60 60),Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4036 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1222 u8 8),(R Z5338 u84 84),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6530 u64 64) u128 128),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R Z2970 u60 60)⟩,⟨⟨Z298,Z4374,Z298,Z298⟩,⟨Z1407,(R Z5790 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2332 45),Z6771,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3263⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4680,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1535 93),Z6086,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2520 113),Z7506,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3613⟩,⟨⟨Z1009,(R (R Z4837 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1825,Z6288,Z1825,Z1825⟩,Z2749,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4160 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1293 93),(R Z5399 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R (R Z6567 u64 64) u128 128),Z2182,Z2182⟩,Z3016⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨(R u12 Z1430 12),Z5964,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2365 109),Z6840,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4762 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z6134,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3661⟩,⟨⟨Z1114,(R (R Z4855 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1857,(R (R Z6400 u64 64) u128 128),Z1857,Z1857⟩,Z2815,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4275 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,Z5480,Z1347,Z1347⟩,⟨(R u108 Z2269 108),Z6618,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R Z509 u76 76),Z4531,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),Z6006,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R Z6981 u64 64) u128 128),Z2435,Z2435⟩,Z3464⟩,⟨⟨Z936,(R (R Z4800 u8 8) u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6178,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3735⟩,⟨⟨Z1155,(R (R Z4875 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1940,Z6438,Z1940,Z1940⟩,Z2844,(R (R (R Z3988 u8 8) u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3994 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1171,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1171,Z1171⟩,⟨(R Z1974 u118 118),Z6452,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2853⟩,⟨⟨(R Z164 u8 8),(R Z4288 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1355,Z5530,Z1355,Z1355⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6628 u64 64) u128 128),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4556,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1492 93),Z6018,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7067 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3491⟩,⟨⟨Z979,(R (R Z4806 u8 8) u72 72),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R (R Z7848 u64 64) u118 118) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4023 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,(R (R Z4903 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2038,Z6494,Z2038,Z2038⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z270 u8 8),(R Z4338 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1385,Z5723,Z1385,Z1385⟩,⟨(R u109 Z2320 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4633 u103 103),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1508 29),Z6060,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),(R (R Z7352 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3550⟩,⟨⟨Z998,(R (R Z4824 u8 8) u72 72),Z998,Z998⟩,⟨Z1811,Z6256,Z1811,Z1811⟩,(R Z2677 u84 84),Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4047 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1236,(R Z5376 u84 84),Z1236,Z1236⟩,⟨(R u109 Z2115 109),Z6540,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u15 Z320 15),Z4414,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1412,Z5812,Z1412,Z1412⟩,⟨(R u45 Z2337 45),Z6795,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩,⟨⟨(R u80 Z819 80),Z4707,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z6100 u64 64) u128 128),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2525 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩,⟨⟨(R u93 Z1082 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z6356,Z1837,Z1837⟩,Z2757,Z3848⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4183,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1317,Z5422,Z1317,Z1317⟩,⟨Z2206,Z6580,Z2206,Z2206⟩,(R u124 Z3029 124)⟩,⟨⟨(R u12 Z472 12),Z4470,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1468 29),Z5980,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6858 u118 118),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3432⟩,⟨⟨Z894,(R (R (R Z4785 u8 8) u72 72) u84 84),Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z6148,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R (R (R Z7726 u64 64) u118 118) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3691⟩,⟨⟨Z1122,(R (R Z4862 u8 8) u72 72),Z1122,Z1122⟩,⟨(R u108 Z1862 108),Z6410,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2828,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4004 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1175,(R (R Z4885 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1983,Z6462,Z1983,Z1983⟩,Z2872⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4300 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1359,(R Z5551 u103 103),Z1359,Z1359⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6664,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z554,Z4584,Z554,Z554⟩,⟨(R u93 Z1496 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z7187 u64 64) u128 128),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3500⟩,⟨⟨(R Z984 u84 84),(R (R Z4811 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1735,Z6210,Z1735,Z1735⟩,Z2628,Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4027 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1205,(R Z5313 u84 84),Z1205,Z1205⟩,⟨(R Z2053 u8 8),Z6510,(R Z2053 u8 8),(R Z2053 u8 8)⟩,Z2946⟩,⟨⟨Z290,Z4354,Z290,Z290⟩,⟨Z1391,(R Z5764 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2324 109),Z6751,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3228⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4656,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z6068,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨Z1002,(R (R Z4828 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1815,Z6264,Z1815,Z1815⟩,Z2705,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R Z5381 u84 84),Z1254,Z1254⟩,⟨Z2146,(R Z6552 u118 118),Z2146,Z2146⟩,Z2989⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4426,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1416 12),Z5852,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2358 109),Z6810,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3335⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4731,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1566 29),Z6120,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩,⟨⟨Z1096,(R (R Z4847 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u108 Z1849 108),Z6366,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2797,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4253 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,(R Z5446 u103 103),Z1327,Z1327⟩,⟨Z2215,Z6592,Z2215,Z2215⟩,(R u124 Z3034 124)⟩,⟨⟨Z492,Z4490,Z492,Z492⟩,⟨(R u29 Z1474 29),Z5988,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2396 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3454⟩,⟨⟨Z927,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z927,Z927⟩,⟨(R u80 Z1640 80),Z6156,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2587 49),(R Z7743 u118 118),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3710⟩,⟨⟨Z1142,(R (R Z4867 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u45 Z1873 45),Z6420,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2836 u103 103),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4010 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1183,(R (R Z4890 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1993,(R Z6474 u118 118),Z1993,Z1993⟩,(R (R Z2887 u118 118) u128 128)⟩,⟨⟨(R u1 Z207 1),Z4314,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1369,Z5621,Z1369,Z1369⟩,⟨(R u45 Z2302 45),(R Z6676 u118 118),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4596,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1500,Z6035,Z1500,Z1500⟩,⟨(R u49 Z2495 49),Z7248,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3528⟩,⟨⟨Z990,(R (R Z4815 u8 8) u72 72),Z990,Z990⟩,⟨Z1760,Z6224,Z1760,Z1760⟩,Z2651,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4032 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1214,(R Z5325 u84 84),Z1214,Z1214⟩,⟨(R (R Z2078 u72 72) u103 103),Z6522,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2965⟩,⟨⟨(R Z295 u72 72),Z4366,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1400,Z5779,Z1400,Z1400⟩,⟨Z2329,(R (R Z6763 u64 64) u128 128),Z2329,Z2329⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z696 u13 13),Z4672,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1532 93),Z6080,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),Z7495,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩,⟨⟨Z1006,(R (R Z4833 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1821,Z6280,Z1821,Z1821⟩,Z2742,Z3823⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,⟨(R u93 Z1286 93),(R Z5388 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),Z6560,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3011⟩,⟨⟨(R u1 Z408 1),Z4442,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1424,Z5958,Z1424,Z1424⟩,⟨(R u109 Z2362 109),Z6823,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4756 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z6128,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3645⟩,⟨⟨Z1107,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1107,Z1107⟩,⟨(R u108 Z1853 108),Z6386,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2807,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4266 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,(R Z5473 u103 103),Z1335,Z1335⟩,⟨Z2233,Z6608,Z2233,Z2233⟩,Z3051⟩,⟨⟨(R Z506 u76 76),Z4510,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),Z5996,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z6947,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3460⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4797 u8 8) u72 72) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1654 u128 128),(R (R Z6168 u64 64) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2591 49),(R Z7771 u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3719⟩,⟨⟨Z1148,(R (R Z4871 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1924,(R Z6432 u118 118),Z1924,Z1924⟩,Z2840,(R (R Z3979 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4016 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1196,(R (R Z4896 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2032,Z6484,Z2032,Z2032⟩,(R (R Z2892 u118 118) u128 128)⟩,⟨⟨Z256,Z4332,Z256,Z256⟩,⟨Z1380,(R Z5685 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z6692,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u12 Z568 12),Z4618,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),Z6050,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3542⟩,⟨⟨Z994,(R (R Z4819 u8 8) u72 72),Z994,Z994⟩,⟨Z1765,Z6242,Z1765,Z1765⟩,Z2660,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4042 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1223,(R Z5342 u84 84),Z1223,Z1223⟩,⟨Z2083,(R (R Z6532 u64 64) u128 128),Z2083,Z2083⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z299 u72 72),Z4386,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1408,(R Z5792 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2333 45),Z6773,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3317⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4687,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1536 93),Z6090,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2521 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3614⟩,⟨⟨Z1042,(R (R Z4838 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1828,(R (R Z6290 u64 64) u128 128),Z1828,Z1828⟩,Z2750,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4162,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R Z5401 u84 84),Z1304,Z1304⟩,⟨Z2187,(R (R Z6568 u64 64) u128 128),Z2187,Z2187⟩,Z3018⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨Z1440,Z5966,Z1440,Z1440⟩,⟨Z2382,(R (R Z6847 u64 64) u128 128),Z2382,Z2382⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4763 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z6136,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3668⟩,⟨⟨Z1117,(R (R Z4858 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u108 Z1858 108),Z6402,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2817,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4276 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,Z5493,Z1348,Z1348⟩,⟨(R u108 Z2270 108),Z6620,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u124 Z3087 124)⟩,⟨⟨Z510,Z4535,Z510,Z510⟩,⟨(R u93 Z1488 93),Z6008,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6991 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3465⟩,⟨⟨Z941,(R (R Z4801 u8 8) u72 72),Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6180,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R (R (R Z7811 u64 64) u118 118) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3737⟩,⟨⟨Z1158,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1158,Z1158⟩,⟨Z1943,Z6440,Z1943,Z1943⟩,Z2846,(R (R Z3990 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3996 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1172,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1172,Z1172⟩,⟨(R Z1975 u118 118),Z6454,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2856⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4294 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1356,Z5531,Z1356,Z1356⟩,⟨(R u108 Z2279 108),(R Z6656 u118 118),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4560 u103 103),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1493 93),Z6020,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7117 u64 64) u128 128),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3495⟩,⟨⟨Z980,(R (R Z4807 u8 8) u72 72),Z980,Z980⟩,⟨Z1712,Z6198,Z1712,Z1712⟩,(R u113 Z2616 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4024 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,(R Z5078 u84 84),Z1201,Z1201⟩,⟨Z2041,Z6496,Z2041,Z2041⟩,(R u113 Z2934 113)⟩,⟨⟨Z281,(R Z4340 u103 103),Z281,Z281⟩,⟨Z1388,(R Z5753 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2321 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4644 u103 103),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1509 29),Z6062,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),Z7354,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3561⟩,⟨⟨Z999,(R (R Z4825 u8 8) u72 72),Z999,Z999⟩,⟨(R Z1812 u103 103),Z6258,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2682 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4048 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1242,(R Z5377 u84 84),Z1242,Z1242⟩,⟨(R u109 Z2121 109),Z6546,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z323 u8 8),Z4416,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1413,(R Z5821 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2338 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4716,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1557 29),Z6108,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z7560 u64 64) u118 118) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩,⟨⟨(R u93 Z1083 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6358,Z1845,Z1845⟩,Z2787,Z3850⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4184,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,Z5434,Z1321,Z1321⟩,⟨Z2209,(R Z6582 u118 118),Z2209,Z2209⟩,(R u124 Z3030 124)⟩,⟨⟨(R u12 Z475 12),Z4471,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1470 29),Z5982,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2393 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3434⟩,⟨⟨Z906,(R (R (R Z4787 u8 8) u72 72) u84 84),Z906,Z906⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6150 u118 118),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),Z7733,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3704⟩,⟨⟨Z1124,(R (R Z4863 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1863,Z6412,Z1863,Z1863⟩,Z2831,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4006 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1178,(R (R Z4887 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1984,Z6464,Z1984,Z1984⟩,Z2873⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4306 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1360,Z5555,Z1360,Z1360⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6668,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z558,Z4588,Z558,Z558⟩,⟨(R u93 Z1497 93),Z6030,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2476 80),Z7216,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3501⟩,⟨⟨(R Z985 u84 84),(R (R Z4812 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1736,(R Z6216 u118 118),Z1736,Z1736⟩,Z2647,Z3767⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4028 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1206,(R Z5317 u84 84),Z1206,Z1206⟩,⟨Z2068,Z6512,Z2068,Z2068⟩,Z2952⟩,⟨⟨Z291,Z4356,Z291,Z291⟩,⟨Z1393,(R Z5767 u103 103),Z1393,Z1393⟩,⟨(R u109 Z2325 109),Z6754,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3233 u64 64)⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R u93 Z1529 93),Z6070,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7391 u64 64) u118 118) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3572⟩,⟨⟨Z1003,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1003,Z1003⟩,⟨(R Z1817 u103 103),Z6270,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2720 113),Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),(R Z5383 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,Z2991⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4430,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1418,Z5875,Z1418,Z1418⟩,⟨(R u109 Z2359 109),Z6812,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3337⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4732,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6122,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2530 49),Z7580,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩,⟨⟨Z1099,(R (R Z4848 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1850,Z6368,Z1850,Z1850⟩,Z2801,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4254 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1328,Z5447,Z1328,Z1328⟩,⟨(R u108 Z2223 108),(R (R Z6598 u64 64) u128 128),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u124 Z3035 124)⟩,⟨⟨Z502,Z4494,Z502,Z502⟩,⟨(R u29 Z1476 29),Z5990,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6903,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3455⟩,⟨⟨Z929,(R (R (R Z4793 u8 8) u72 72) u84 84),Z929,Z929⟩,⟨(R u80 Z1644 80),Z6160,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2588 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩,⟨⟨(R Z1143 u118 118),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1894,Z6426,Z1894,Z1894⟩,(R Z2837 u103 103),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4012 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,(R (R Z4892 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1996,(R Z6476 u118 118),Z1996,Z1996⟩,(R (R Z2888 u118 118) u128 128)⟩,⟨⟨(R u65 Z221 65),Z4316,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z5623,Z1370,Z1370⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6680 u118 118),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z562 u76 76),Z4604,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z6038,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),Z7249,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3531⟩,⟨⟨Z991,(R (R Z4816 u8 8) u72 72),Z991,Z991⟩,⟨Z1761,(R (R Z6230 u64 64) u128 128),Z1761,Z1761⟩,(R Z2652 u60 60),Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4033 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1216,(R Z5328 u84 84),Z1216,Z1216⟩,⟨(R (R Z2079 u72 72) u103 103),Z6524,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R Z2967 u60 60)⟩,⟨⟨(R Z296 u72 72),Z4368,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1403,Z5784,Z1403,Z1403⟩,⟨(R u45 Z2330 45),Z6769,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 Z708 80),Z4675,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),(R Z6082 u118 118),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3595⟩,⟨⟨Z1007,(R (R Z4834 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1822,Z6284,Z1822,Z1822⟩,Z2743,Z3824⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4155,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),(R Z5389 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2176 108),Z6564,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3012⟩,⟨⟨(R u1 Z420 1),Z4444,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u12 Z1425 12),Z5960,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2363 109),Z6831,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4758 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z6130,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩,⟨⟨Z1108,(R (R Z4853 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u108 Z1855 108),Z6392,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2809,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4270 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨Z2235,(R Z6612 u118 118),Z2235,Z2235⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z507 u76 76),Z4516,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1485 93),Z5998,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3462⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4798 u8 8) u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6170,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3724⟩,⟨⟨Z1149,(R (R Z4872 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1936,Z6434,Z1936,Z1936⟩,Z2841,(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,(R (R Z4897 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2033,Z6488,Z2033,Z2033⟩,(R u49 Z2895 49)⟩,⟨⟨Z264,Z4333,Z264,Z264⟩,⟨Z1381,Z5693,Z1381,Z1381⟩,⟨(R u109 Z2317 109),Z6696,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u12 Z573 12),Z4620,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1505 29),Z6052,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3545⟩,⟨⟨Z995,(R (R Z4820 u8 8) u72 72),Z995,Z995⟩,⟨Z1770,Z6244,Z1770,Z1770⟩,(R u124 Z2662 124),Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4043 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1224 u8 8),(R Z5353 u84 84),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u45 Z2084 45),Z6534,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2976 124)⟩,⟨⟨Z300,Z4388,Z300,Z300⟩,⟨Z1409,(R Z5795 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2334 45),(R (R Z6778 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3318⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4688,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1553,Z6092,Z1553,Z1553⟩,⟨Z2522,Z7516,Z2522,Z2522⟩,Z3615⟩,⟨⟨(R u29 Z1044 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R Z6292 u64 64) u128 128),Z1830,Z1830⟩,Z2752,Z3842⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4164,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,(R Z5413 u84 84),Z1307,Z1307⟩,⟨Z2189,Z6570,Z2189,Z2189⟩,(R Z3023 u60 60)⟩,⟨⟨(R u12 Z460 12),Z4463,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u124 Z1443 124),Z5968,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2383 45),Z6848,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4764 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),Z6138,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3684⟩,⟨⟨Z1118,(R (R Z4859 u8 8) u72 72),Z1118,Z1118⟩,⟨(R u108 Z1859 108),Z6404,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2818,Z3879⟩⟩,⟨⟨⟨Z139,(R Z4277 u84 84),Z139,Z139⟩,⟨Z1350,Z5519,Z1350,Z1350⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6624,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R Z511 u76 76),Z4538,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1489 93),(R Z6012 u118 118),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7015 u64 64) u128 128),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3467⟩,⟨⟨Z959,(R (R Z4803 u8 8) u72 72),Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6182,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3738⟩,⟨⟨Z1160,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1160,Z1160⟩,⟨Z1963,Z6444,Z1963,Z1963⟩,Z2847,(R (R Z3991 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3998 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1173,(R (R Z4883 u8 8) u72 72),Z1173,Z1173⟩,⟨(R Z1976 u118 118),Z6456,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2859⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4297 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1357,Z5533,Z1357,Z1357⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6658,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u12 Z522 12),Z4573,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1494 93),Z6024,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7127 u64 64) u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3496⟩,⟨⟨Z982,(R (R Z4808 u8 8) u72 72),Z982,Z982⟩,⟨Z1730,Z6200,Z1730,Z1730⟩,(R u113 Z2617 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4025 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1202,Z5089,Z1202,Z1202⟩,⟨Z2044,Z6498,Z2044,Z2044⟩,(R u113 Z2939 113)⟩,⟨⟨Z282,Z4342,Z282,Z282⟩,⟨Z1389,Z5757,Z1389,Z1389⟩,⟨(R u109 Z2322 109),Z6719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4648 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z6064,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2511 113),Z7356,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩,⟨⟨Z1000,(R (R Z4826 u8 8) u72 72),Z1000,Z1000⟩,⟨(R Z1813 u103 103),Z6260,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2687 49),Z3814⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4126 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5378 u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2122 109),Z6548,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4418,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1414,Z5848,Z1414,Z1414⟩,⟨(R u45 Z2339 45),Z6806,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3331⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4720,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1564 29),Z6114,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z7567,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩,⟨⟨Z1091,(R (R Z4844 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u108 Z1846 108),Z6360,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2795,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,Z5439,Z1322,Z1322⟩,⟨(R Z2211 u44 44),(R Z6584 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z3031 124)⟩,⟨⟨Z476,Z4478,Z476,Z476⟩,⟨(R u29 Z1472 29),Z5984,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2394 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3451⟩,⟨⟨Z907,(R (R (R Z4789 u8 8) u72 72) u84 84),Z907,Z907⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6152 u118 118),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3707⟩,⟨⟨Z1133,(R (R Z4864 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u108 Z1864 108),Z6414,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2834 u103 103),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4007 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,(R (R Z4888 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1987,Z6470,Z1987,Z1987⟩,Z2876⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4308 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1362,(R Z5562 u103 103),Z1362,Z1362⟩,⟨(R u45 Z2297 45),(R (R Z6672 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4592 u103 103),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1498 93),Z6032,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7227,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3505⟩,⟨⟨(R Z986 u84 84),(R (R Z4813 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1737,Z6220,Z1737,Z1737⟩,(R Z2649 u60 60),Z3769⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4030 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1210,(R Z5318 u84 84),Z1210,Z1210⟩,⟨Z2070,(R Z6516 u118 118),Z2070,Z2070⟩,Z2953⟩,⟨⟨Z293,Z4362,Z293,Z293⟩,⟨Z1394,Z5770,Z1394,Z1394⟩,⟨(R u109 Z2326 109),Z6755,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4670,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1530 93),Z6072,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z7489,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩,⟨⟨Z1004,(R (R Z4831 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1818,Z6272,Z1818,Z1818⟩,(R Z2731 u118 118),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1278,(R Z5384 u84 84),Z1278,Z1278⟩,⟨(R Z2157 u44 44),Z6556,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2997⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4432,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1419 12),Z5954,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2360 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3339⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4753 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1568 29),Z6124,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z7582,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3642⟩,⟨⟨Z1101,(R (R Z4849 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1851,Z6378,Z1851,Z1851⟩,Z2802,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4256 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,Z5453,Z1329,Z1329⟩,⟨(R u108 Z2224 108),(R (R Z6600 u64 64) u128 128),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3038⟩,⟨⟨Z503,Z4506,Z503,Z503⟩,⟨(R u29 Z1477 29),Z5992,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6905,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3456⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4794 u8 8) u72 72) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u80 Z1646 80),Z6164,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2589 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3716⟩,⟨⟨(R Z1145 u118 118),(R (R Z4869 u8 8) u72 72),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u109 Z1905 109),Z6428,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2838 u103 103),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4014 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R (R Z4893 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2001,Z6478,Z2001,Z2001⟩,(R Z2889 u118 118)⟩,⟨⟨Z244,Z4318,Z244,Z244⟩,⟨Z1374,(R Z5664 u103 103),Z1374,Z1374⟩,⟨(R u109 Z2313 109),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4608,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z6040,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2499 49),Z7257,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3539⟩,⟨⟨Z992,(R (R Z4817 u8 8) u72 72),Z992,Z992⟩,⟨Z1762,(R (R Z6232 u64 64) u128 128),Z1762,Z1762⟩,(R Z2653 u60 60),Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4034 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1219,(R Z5330 u84 84),Z1219,Z1219⟩,⟨(R (R Z2080 u72 72) u103 103),Z6528,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z297 u72 72),Z4370,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1406,Z5785,Z1406,Z1406⟩,⟨(R u45 Z2331 45),Z6770,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z722,Z4676,Z722,Z722⟩,⟨(R u93 Z1534 93),(R Z6084 u118 118),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),Z7501,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3596⟩,⟨⟨Z1008,(R (R Z4836 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1824,Z6286,Z1824,Z1824⟩,Z2748,Z3827⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4156,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1292 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2177 108),(R (R Z6566 u64 64) u128 128),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3015⟩,⟨⟨(R u65 Z434 65),Z4447,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1427 12),Z5962,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2364 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4761 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),Z6132,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),Z7637,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩,⟨⟨Z1111,(R (R Z4854 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1856,(R (R Z6398 u64 64) u128 128),Z1856,Z1856⟩,Z2810,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4273 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,Z5476,Z1344,Z1344⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R Z508 u76 76),Z4519,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1486 93),Z6000,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6959,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3463⟩,⟨⟨Z934,(R (R Z4799 u8 8) u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6172,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩,⟨⟨Z1154,(R (R Z4874 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1937,Z6436,Z1937,Z1937⟩,Z2843,(R (R (R Z3986 u8 8) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R (R Z4899 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2035,(R (R Z6490 u64 64) u128 128),Z2035,Z2035⟩,(R u49 Z2902 49)⟩,⟨⟨Z267,Z4334,Z267,Z267⟩,⟨Z1383,Z5707,Z1383,Z1383⟩,⟨(R u109 Z2318 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z579 12),(R Z4624 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1506 29),Z6054,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z7332,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3546⟩,⟨⟨Z996,(R (R Z4821 u8 8) u72 72),Z996,Z996⟩,⟨Z1788,Z6248,Z1788,Z1788⟩,(R u124 Z2665 124),Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4044 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1229,(R Z5373 u84 84),Z1229,Z1229⟩,⟨(R u45 Z2090 45),Z6536,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2978⟩,⟨⟨(R u15 Z315 15),Z4394,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1410,Z5803,Z1410,Z1410⟩,⟨(R u45 Z2335 45),Z6793,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3321⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4691,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1554 29),Z6096,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩,⟨⟨(R u93 Z1070 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z6350,Z1831,Z1831⟩,Z2754,Z3843⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1309,(R Z5414 u84 84),Z1309,Z1309⟩,⟨Z2203,Z6572,Z2203,Z2203⟩,(R u124 Z3026 124)⟩,⟨⟨Z465,Z4466,Z465,Z465⟩,⟨(R u124 Z1446 124),Z5974,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2384 45),(R (R Z6855 u64 64) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4766 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z6140,Z1606,Z1606⟩,⟨Z2575,(R (R Z7711 u64 64) u128 128),Z2575,Z2575⟩,Z3689⟩,⟨⟨Z1119,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1119,Z1119⟩,⟨Z1860,Z6406,Z1860,Z1860⟩,Z2820,Z3880⟩⟩,⟨⟨⟨Z141,(R Z4280 u84 84),Z141,Z141⟩,⟨Z1353,(R Z5524 u103 103),Z1353,Z1353⟩,⟨(R u108 Z2273 108),(R (R Z6626 u64 64) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z512,Z4547,Z512,Z512⟩,⟨(R u93 Z1490 93),Z6014,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7054,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3488⟩,⟨⟨Z960,(R (R Z4804 u8 8) u72 72),Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩,⟨⟨Z1167,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1167,Z1167⟩,⟨(R Z1971 u118 118),(R (R Z6446 u64 64) u128 128),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2850,(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21193 ok21193)
