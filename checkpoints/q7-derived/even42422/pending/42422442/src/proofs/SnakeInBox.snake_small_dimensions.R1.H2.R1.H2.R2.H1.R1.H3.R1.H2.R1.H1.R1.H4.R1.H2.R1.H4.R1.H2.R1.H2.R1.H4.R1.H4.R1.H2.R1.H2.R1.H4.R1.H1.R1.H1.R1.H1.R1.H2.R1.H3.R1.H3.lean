import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s41629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114734785) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 774706001822973982) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559225) (lf 7379508364282998194206) (lf 12953559225) (lf 12953559225)) (node (lf 1843421) (lf 16846225512) (lf 1843421) (lf 1843421))) (node (node (lf 13356032135) (lf 3227943) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 1080973869248479299) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485861384) (lf 8855337969871575646252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 3178841) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 9371765723749927010320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 8855392028460266979400) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114734831) (lf 9002983966861419020308) (lf 17114734831) (lf 17114734831))) (node (node (lf 819742003734659206) (lf 1335363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548467) (lf 116560312827956) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 747682759824424974) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975260727) (lf 13153992772) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1335435) (lf 3260675) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 1144003926154002462) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295834821) (lf 7822194198753371848744) (lf 14295834821) (lf 14295834821)) (node (lf 1925315) (lf 1130538758749208632) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499205) (lf 3506487) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971407) (lf 1144031966183538774) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044953874296242312) (lf 8264961095818015064110) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388489) (lf 6051207673089068548108) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79724190736521) (lf 3514795) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104703966975552176150) (lf 95668115193886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 9298167936022699835476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992464) (lf 91270471270436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1288081172555022350) (lf 13087522846) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575917) (lf 109964048269376) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 1144050110474928310) (lf 135254426697816) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 1144008874291871788) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504384708614) (lf 7379517376979811090472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1130537660177088582) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957195) (lf 3178821) (lf 1140957195) (lf 1140957195)) (node (lf 16308936883) (lf 98965710602256) (lf 16308936883) (lf 16308936883)) (node (lf 14899789966) (lf 7822320306140008218676) (lf 14899789966) (lf 14899789966)) (node (lf 68727060930667) (lf 6051198666989325418510) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3556941843) (lf 3375473) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651925142) (lf 116559507521576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 1130494775062216712) (lf 122610110881943) (lf 122610110881943)) (node (lf 16309182643) (lf 135250937036836) (lf 16309182643) (lf 16309182643))) (node (node (lf 1335331) (lf 12886237248) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 1130512369127571492) (lf 1810645) (lf 1810645)) (node (lf 13872496542763149099064) (lf 9076897063737167347768) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 963870386754863158) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 9298167911833444024360) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1130538762775740532) (lf 7047274535) (lf 7047274535))) (node (node (lf 25839664226311) (lf 3342667) (lf 25839664226311) (lf 25839664226311)) (node (lf 93091568025198314593337364) (lf 756683910288834576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102158438002440724053245970) (lf 8855337975369133785142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177901) (lf 127552879132686) (lf 16175177901) (lf 16175177901))) (node (node (lf 30238650327047) (lf 3187075) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288719541) (lf 11543707692) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 1130538755527983112) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 118758396592166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517145063557) (lf 15033172035) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 139654083887216) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1071947981182058534) (lf 14967038111) (lf 14967038111)) (node (lf 16980484317) (lf 1108004263508508752) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 155659) (lf 16980385985) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 819741998096760862) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 7822320294045380313118) (lf 581699) (lf 581699)) (node (lf 942183) (lf 16846274670) (lf 942183) (lf 942183))) (node (node (lf 40133315338247) (lf 3457321) (lf 40133315338247) (lf 40133315338247)) (node (lf 1062944631225090188) (lf 1135017065582231619) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906183) (lf 8265096202707324796972) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 8560172030501967134728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911367) (lf 3342681) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 7896107262643771342864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319253) (lf 963880279473832008) (lf 134704470319253) (lf 134704470319253)) (node (lf 140203773485231) (lf 7231862349700968775702) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870386419851398) (lf 711647910458277904) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 12080578612) (lf 1564851) (lf 1564851)) (node (lf 123159866687688) (lf 1130485979774369812) (lf 123159866687688) (lf 123159866687688)) (node (lf 113038991888536552793096246) (lf 118760544075846) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 819747502097350696) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 9371720700947792756776) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 138001863278660) (lf 1597603) (lf 1597603))) (node (node (lf 900799099506311300) (lf 3359035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131404458745999) (lf 131954482544752) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906414733) (lf 7822320302841473335342) (lf 15906414733) (lf 15906414733)) (node (lf 1080992019110461640) (lf 7231862344203410636812) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79724123619464) (lf 3260771) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015777091735) (lf 109961766567966) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 1080981566367072342) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657386792527921232) (lf 8560036937906308562980) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14966579351) (lf 11543273516) (lf 14966579351) (lf 14966579351)) (node (lf 499765) (lf 131954281152576) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 891797948437413910) (lf 1728667) (lf 1728667)) (node (lf 66528440393785) (lf 135255500439656) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 95665565229102) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 7896107275837910876200) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 138003205521488) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929043885775664726162) (lf 116557896908816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 8265096207105371308084) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429734148749317144620) (lf 6789140487533087719438) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5704687637) (lf 3539313) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 11275272232) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1130504670667014152) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415221) (lf 9002893903664964468772) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 417827) (lf 13422362691) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 139652204838996) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 11141341222) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 972885277557784644) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 107214598504502) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 8264925065921484406828) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 7305586267904576503816) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961376916589078724614) (lf 3260753) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322573477) (lf 6641611572038928285712) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 8265105215404137693238) (lf 16309215443) (lf 16309215443)) (node (lf 16980484269) (lf 9002749779680795328532) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256632915856606773254) (lf 3416479) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565532897460) (lf 100067235512366) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526426882121) (lf 747682759690207244) (lf 66526426882121) (lf 66526426882121)) (node (lf 1135041812513849524) (lf 134151559610406) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 125906229436549) (lf 16107724912) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 6715371534432717832222) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 12349300792) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 9076843038133824847960) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204357) (lf 139654889996480) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 963877533244899358) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 8265096195010743402526) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 16846340214) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605864921497911300) (lf 3359023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1135023665269669972) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 8855446056262632734764) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820840) (lf 9076689871766028861448) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 6420178585566483398790) (lf 3490139) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508503) (lf 9371900831738748370960) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 1080973869785677896) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040911023) (lf 101165136543766) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 900827137522073616) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 109963377180726) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 16845537300) (lf 1007709) (lf 1007709)) (node (lf 140204310323415) (lf 15570108496) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 1134999476013858856) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369543813) (lf 783718702192640040) (lf 15369543813) (lf 15369543813)) (node (lf 7852597349) (lf 1130531062973005892) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812294115631236) (lf 3350935) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071961176664260750) (lf 139648916504696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15839297676) (lf 963865985822670894) (lf 15839297676) (lf 15839297676)) (node (lf 1080992019110232232) (lf 8781388846397831544844) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 131951999451166) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 9372026976508780085344) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175177961) (lf 107763145932836) (lf 16175177961) (lf 16175177961))) (node (node (lf 15100797073) (lf 11677491246) (lf 15100797073) (lf 15100797073)) (node (lf 1024061) (lf 116561655005256) (lf 1024061) (lf 1024061)) (node (lf 8389402717) (lf 1130537656955863062) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077785) (lf 9076689898154307928120) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221666949) (lf 3522833) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 954862087988478004) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023044231) (lf 9298059825442386935848) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 138005084799056) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3227975) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864371) (lf 9664659472) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513271053890756680) (lf 9371909858729212428340) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16980484331) (lf 8560027918612425900046) (lf 16980484331) (lf 16980484331))) (node (node (lf 98966046916740) (lf 3162487) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023607) (lf 98967589650476) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 1130512367248523272) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329300565) (lf 8560262117887677497380) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 138552827412566) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1130511269750145062) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 972886377069412422) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 900825483422752832) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 7822239236948668891180) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 3375445) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859493557) (lf 783705508053106704) (lf 134702859493557) (lf 134702859493557)) (node (lf 1744981) (lf 9371909859828724056118) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 101165002326036) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84023517546408279781031942) (lf 3539325) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516157) (lf 117659421818926) (lf 516157) (lf 516157)) (node (lf 66526963769417) (lf 1130504670935449612) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543))) (node (node (lf 8412526037914533249156) (lf 1597560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 9371702681051725103134) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 16845930564) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 107212987891742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868501719538221060) (lf 9298167906335885885470) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990887) (lf 1130522266074546232) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 3424565) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567594852390) (lf 1135024764781297750) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 972888033719779464) (lf 1080958476622889004) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807751488355205353373736) (lf 8560262102494514708488) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 44531361898505) (lf 3408225) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 1134986279257047056) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 9372081006510169096264) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 135249997512726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 156136825651212) (lf 1135014318145765392) (lf 156136825651212) (lf 156136825651212)) (node (lf 2056363) (lf 131953610063926) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130533258775068692) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 16509747280) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 864785697394393132) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504451858498) (lf 7379508369780556333096) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 972886381565771846) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3473729) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 86871082516496) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 7379517383576880857140) (lf 14966907023) (lf 14966907023)) (node (lf 15906726059) (lf 118756651761676) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161207443) (lf 3195245) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 95668786282536) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1144046255204139120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 127554355527716) (lf 16443662547) (lf 16443662547))) (node (node (lf 15033680016) (lf 12080144436) (lf 15033680016) (lf 15033680016)) (node (lf 12685058221) (lf 13422755912) (lf 12685058221) (lf 12685058221)) (node (lf 1024093) (lf 11007123492) (lf 1024093) (lf 1024093)) (node (lf 13872496543863466164312) (lf 9002983986652628320312) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1006706695) (lf 3211543) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 1135006073083625524) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 9298122875837170237480) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 1130537661385048152) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3424585) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 711647914015047696) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078722576) (lf 9371954894725486215220) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177957) (lf 91268994875406) (lf 16175177957) (lf 16175177957))) (node (node (lf 116560313360516) (lf 3408249) (lf 116560313360516) (lf 116560313360516)) (node (lf 66524816023593) (lf 116559775957036) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076770979996205891734) (lf 1130522262853320712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576181) (lf 9076897052742051069988) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414891845003001860) (lf 14362001475) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 138553498501216) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 137999850012710) (lf 17114603743) (lf 17114603743)) (node (lf 114852565098911132447113276) (lf 9076770970644182138950) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 1080969471201927232) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852041) (lf 9298023798844391161900) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 118756383326216) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 3359063) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915996881045) (lf 9297969740255699828752) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 8265042170506912530496) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194347) (lf 828743700665794580) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985488007) (lf 3441023) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007679) (lf 138550143057966) (lf 1007679) (lf 1007679)) (node (lf 12691900407449987498056) (lf 972862741059141644) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69827109511255) (lf 129754720993336) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30239724199943) (lf 17046683683) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223011896) (lf 774706005379743774) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321433) (lf 2056272) (lf 15101321433) (lf 15101321433)) (lf 17114833137))))) (node (node (node (node (node (lf 90117) (lf 17114603713) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 783713201077731358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581245) (lf 8264952079822667284510) (lf 1581245) (lf 1581245)) (node (lf 1843417) (lf 15838961772) (lf 1843417) (lf 1843417))) (node (node (lf 7305658333200028598407) (lf 3260711) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1080973874818842696) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 900814491527741484) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 7305793433487435923464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 3211609) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 864770301345923088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771155) (lf 9371900862525073948744) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735727) (lf 9003074038853966594068) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963857191810515078) (lf 10939924496) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 123709622493385) (lf 10403037198) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975162455) (lf 118760409858116) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 1144001175226966046) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369576645) (lf 8264916056523206393896) (lf 15369576645) (lf 15369576645)) (node (lf 1925283) (lf 891820488761327684) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 3178809) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105872015) (lf 1080987066810892384) (lf 105015105872015) (lf 105015105872015)) (node (lf 1486246156182241290) (lf 819750797746552878) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132506789388457) (lf 6125057699778824273932) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956877) (lf 3539297) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 98966650126366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 9371954912317672259668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792662171752) (lf 6789149506826970382372) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1288081174635470870) (lf 11275624488) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 532541) (lf 116561118134336) (lf 532541) (lf 532541)) (node (lf 2056415) (lf 10403102742) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 129757942218856) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 1144021519279570988) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430052551) (lf 819747499211669544) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 1107994370387132486) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020005387) (lf 3195205) (lf 3020005387) (lf 3020005387)) (node (lf 12282388627) (lf 100065222246416) (lf 12282388627) (lf 12282388627)) (node (lf 15973531790) (lf 7896107282434980642868) (lf 15973531790) (lf 15973531790)) (node (lf 68726792478765) (lf 6051207674188580175886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5704425491) (lf 3408241) (lf 5704425491) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 117659019165736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 10402988040) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 7305793448880598712356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 12885450816) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 131955623329876) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 1130534359360454692) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 891820483728162884) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 963877534855512118) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 1144006672785539112) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 76974940848136) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603766799) (lf 3178833) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 9371702673355143708688) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 900819989085880374) (lf 14430150867) (lf 14430150867)) (node (lf 16980484325) (lf 129751902421006) (lf 16980484325) (lf 16980484325))) (node (node (lf 47830836371463) (lf 3219847) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107974313) (lf 138550008840236) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526426882133) (lf 698139315498287116) (lf 66526426882133) (lf 66526426882133)) (node (lf 134705544077493) (lf 127554489745446) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 125906229469349) (lf 15033983072) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 16912449656) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 1130534359494672422) (lf 2089183) (lf 2089183)) (node (lf 16980484285) (lf 1108013059601662032) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16175079617) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 900827138461597726) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 8855337962174994251806) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 16375832692) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40134926016521) (lf 3375405) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674252) (lf 1144024267454660680) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 9371900847131911159852) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 891787498379329544) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480967) (lf 3359067) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 8855337954478412857360) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 8855446071655795523656) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040943791) (lf 7305649325995941199894) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551422750854) (lf 878288798419763216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 138550545711156) (lf 1564843) (lf 1564843)) (node (lf 123159866671304) (lf 1130493676355878932) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310421719) (lf 127556637229126) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 900812295390167080) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 6641611585233067819048) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 972885282054144068) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454313395251101828) (lf 3391803) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780147877691534) (lf 1135039060579942512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906611341) (lf 8855337970971087274030) (lf 15906611341) (lf 15906611341)) (node (lf 1080992019110461608) (lf 7305649320498383061004) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 116558836432926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 9372026971011221946454) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 9002758795676143108132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095695) (lf 13087637548) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 12885884992) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967398977690) (lf 1130512368188047382) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 66528440295513) (lf 130857722298476) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 1135014320159031342) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503909063) (lf 8265042157312772997160) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 127553751547984) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3342661) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 117657408552976) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 8855392017465150701620) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091627) (lf 7231862345302922264590) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182981059645083369476) (lf 3195253) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 138549740404776) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 882790748243132424) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867093) (lf 9076680879959936892964) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 123159664394326) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 16845684774) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 1044942872669454404) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 1135007172595253302) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852101) (lf 7822230229749414133804) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 90169080578056) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448974183116652550) (lf 3293521) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322573461) (lf 6715398548333900709904) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 8855401025763917086774) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167084) (lf 9076536755975767752724) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10256777031044682629126) (lf 3441021) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717040857256) (lf 105564793733166) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332287332425) (lf 1130494775330652172) (lf 53332287332425) (lf 53332287332425)) (node (lf 1103514964915290292) (lf 135251071254566) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6641602578041397330052) (lf 983075) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9371810785588483047582) (lf 7379454321087469649950) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332555800657) (lf 12349038648) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902529086) (lf 9076897081329353392216) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335429) (lf 139654084690112) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 1008913529518686238) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 9371909846634584522782) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1130511270958104632) (lf 1876163) (lf 1876163))) (node (node (lf 9740205152082650513412) (lf 3457327) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049810471) (lf 1080981571400237142) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 1008900882584829996) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 972852292208951304) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187857) (lf 3539291) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 1080943083460100112) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 9298239987019668127816) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718383) (lf 108861718052886) (lf 17114718383) (lf 17114718383))) (node (node (lf 156134677839884) (lf 963859940119330832) (lf 156134677839884) (lf 156134677839884)) (node (lf 1466523) (lf 116560447045686) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 1130504671472320532) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 15838576720) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 1144006675268616232) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 9297942731852075089960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1130538759554515012) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3375425) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 139651063988344) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15839494284) (lf 9371909855430677545006) (lf 15839494284) (lf 15839494284)) (node (lf 1080992018976014504) (lf 9076536751577721241612) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013707411) (lf 3260777) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 10604183582) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 1135030259722158176) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 108862657576996) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 15101075615) (lf 13087653934) (lf 15101075615) (lf 15101075615)) (node (lf 12953559221) (lf 117661166649416) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 1107970730551590934) (lf 794717) (lf 794717)) (node (lf 66528306077753) (lf 972878680488017976) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 963869287243235380) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486466154191170060422) (lf 9371846801737359360040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 138005219033168) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731940485) (lf 3260743) (lf 9731940485) (lf 9731940485)) (node (lf 29140480991253) (lf 138548129792016) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513262256791027728) (lf 8855446060660679245876) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 139104127639725) (lf 8781388847497343172622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 116558232961156) (lf 3252619) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136297) (lf 100067101294636) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571270) (lf 85221278613512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329169461) (lf 9076770951952484466724) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 139652339056726) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 891803996086911014) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347516) (lf 1044943972181082182) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 11208302727) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 954868679756505152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166948361) (lf 9297978762848117375020) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 3391829) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973625493) (lf 9297942718657935556624) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 8855446061760190873654) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438291503) (lf 9932767252) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615985488019) (lf 3359103) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007677) (lf 123156980039726) (lf 1007677) (lf 1007677)) (node (lf 103972048137830297584173128) (lf 882790748511567884) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 69827109511283) (lf 12348686392) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 8412526040113556504708) (lf 16912769148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 7379472335485979164702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 13288824902) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17114783983)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1134996726899245086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940559313576148996) (lf 9371954882630858309662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892547) (lf 1044936279022436408) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499207) (lf 3359031) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594852366) (lf 1135024762163740739) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044945627757707400) (lf 9372026947921477763116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 9076770936559321677832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361882121) (lf 3440993) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 1143993478646005776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206549) (lf 9371909876321398472788) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946257) (lf 891795194960723990) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1279072875734794252) (lf 1144003925214478352) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 2056347) (lf 12214796342) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 127557845188696) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 963864889196724268) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027664485213765386246) (lf 7822230227550390878248) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 1130522267014070342) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3506497) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 92368640737296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040648847) (lf 7896026217641687826484) (lf 16040648847) (lf 16040648847)) (node (lf 16040943787) (lf 127552744914956) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 3244397) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 100066832859176) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 1269883) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 129753378816036) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033958558) (lf 12214255651) (lf 15033958558) (lf 15033958558)) (node (lf 16980091061) (lf 138551887888456) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 16845668388) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466164280) (lf 9076770962947600744504) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1543577607) (lf 3277079) (lf 1543577607) (lf 1543577607)) (node (lf 7181033515) (lf 1144013272338382900) (lf 7181033515) (lf 7181033515)) (node (lf 57729259987013) (lf 9371909852132142661672) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1130538760896692312) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 6715371526736136437776) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078722576) (lf 1080962874669400116) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057823917) (lf 101164599672846) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750364200) (lf 117659287601196) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798002144061472918) (lf 1044920334828765192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134706483601589) (lf 101166210285606) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413531813) (lf 14362894422) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 139653010145376) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1130522264866586662) (lf 15101321375) (lf 15101321375)) (node (lf 16980549869) (lf 9076843028238220197958) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 1135012670153392192) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 9371810775139363586092) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 127552476479496) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 3408215) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460757) (lf 9371756716550672252944) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 8855337980866691924032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090799) (lf 8707691946493453205524) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532423) (lf 3473791) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 139649654702126) (lf 417835) (lf 417835)) (node (lf 12691900407449987481672) (lf 1044920335097200652) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69827109511223) (lf 130854232637496) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 56628540203047) (lf 17046986878) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575609) (lf 9371720695450234617886) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 14496784472) (lf 1843423) (lf 1843423)) (lf 17114833121))))) (node (node (node (node (node (lf 90119) (lf 16980517089) (lf 90119) (lf 90119)) (node (lf 100617059377319) (lf 878297595452440606) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581241) (lf 7822239229252087496734) (lf 1581241) (lf 1581241)) (node (lf 843877) (lf 16846258284) (lf 843877) (lf 843877))) (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 109962102505544) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147973) (lf 9298059827641410191404) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 882780299124572168) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 3277145) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 9371810759746200797200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 8265105225299742343240) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194287) (lf 6125057705276382412822) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419851410) (lf 9664225296) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 123159866687700) (lf 16845488142) (lf 123159866687700) (lf 123159866687700)) (node (lf 69826975031351) (lf 127556503011396) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 1144021518340046878) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495621) (lf 774711502937882664) (lf 13490495621) (lf 13490495621)) (node (lf 1990851) (lf 1130512371275055172) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 3277113) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746023) (lf 1080987068958376032) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906611397) (lf 9297978763947629002798) (lf 15906611397) (lf 15906611397)) (node (lf 128108474212521) (lf 90169349013516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956873) (lf 3195235) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957927) (lf 100066161770526) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 9372026969911710318676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662171728) (lf 7231871364596804927524) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1288081174635470862) (lf 11274838056) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8389140541) (lf 117660629778496) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 16845553686) (lf 1826971) (lf 1826971)) (node (lf 66528440393833) (lf 130857453863016) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 900827139535339566) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 9297978760649094119464) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1130538759688732742) (lf 16443580645) (lf 16443580645))) (node (node (lf 3020038157) (lf 3227973) (lf 3020038157) (lf 3020038157)) (node (lf 16308953267) (lf 105562780467216) (lf 16308953267) (lf 16308953267)) (node (lf 15973728398) (lf 900818889574252596) (lf 15973728398) (lf 15973728398)) (node (lf 68727060930605) (lf 6125057700878335901710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3556941829) (lf 3457393) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651826838) (lf 123156577386536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 16845438984) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 7969876235535350530084) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 13422362659) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 14228062292) (lf 4362592303) (lf 4362592303)) (node (lf 2072797) (lf 1130537657895387172) (lf 2072797) (lf 2072797)) (node (lf 1024123) (lf 7969885260326791331908) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 1080963977066709046) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 9372080988917983051816) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 78074452492296) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750411) (lf 3211601) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 774698308798349328) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 9298059833138968330294) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590573) (lf 90169885884436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 3375485) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719529) (lf 139649520484396) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348809) (lf 1130484879725854732) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980628) (lf 129753513033766) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99517413499013) (lf 16107462768) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 17046683768) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 1130537658029604902) (lf 1826975) (lf 1826975)) (node (lf 9335178535360133824700) (lf 1099008059235991632) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1106053) (lf 139654890127584) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 954849988058832926) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 900806794946347038) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 16846323828) (lf 1892581) (lf 1892581))) (node (node (lf 9740061023700435124228) (lf 3391789) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709974640019669132) (lf 1144024269602144328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 8855401020266358947884) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 7969885227341442498568) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745222791) (lf 3391835) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 900799098364952592) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007239381) (lf 1008916275747618888) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718439) (lf 91269531746326) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302683) (lf 756694357259911184) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 139650057355316) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 1130494775867523092) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 135253218738246) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 954855490918711336) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369674949) (lf 7084333443002902364200) (lf 15369674949) (lf 15369674949)) (node (lf 1876069) (lf 1130522266879852612) (lf 1876069) (lf 1876069))) (node (node (lf 900812293645844612) (lf 3473723) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664260774) (lf 1144046259834699888) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15839494340) (lf 7896161322331974303790) (lf 15839494340) (lf 15839494340)) (node (lf 8855486620552901755048) (lf 7969732107153134878732) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3178857) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 117658348077086) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1144031961552978006) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194349) (lf 9076545771971115532324) (lf 16175194349) (lf 16175194349))) (node (node (lf 8191210140077751713934) (lf 11677319203) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499757) (lf 138551351017536) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 137998776270870) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 135255768875116) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 1144021519413788718) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430036103) (lf 8855337967672552390696) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 138004279394384) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940491) (lf 3162439) (lf 9731940491) (lf 9731940491)) (node (lf 31339638579237) (lf 123154966773776) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843385361) (lf 9298113875234985246772) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177963) (lf 7305649321597894688782) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136283283) (lf 3277173) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813353) (lf 139649252048936) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 1130511267736879112) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867061) (lf 7969885242734605287460) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1368227) (lf 14227767331) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 131955757547606) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 828753601303609382) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 1062957271447371844) (lf 2056435) (lf 2056435)))) (node (node (node (lf 79187223900077411688054791) (lf 3408159) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 59926403964941) (lf 1144014371850010678) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 8264952087519248678956) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 91268592222216) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879765196810) (lf 3342673) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 103916265447589) (lf 7084333429808762830864) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 963870383869182006) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 91269397528596) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044238822162438) (lf 3473789) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565532897448) (lf 109962840309806) (lf 105565532897448) (lf 105565532897448)) (node (lf 66526963769429) (lf 10403020812) (lf 66526963769429) (lf 66526963769429)) (node (lf 9298262528114529304756) (lf 972868784883367974) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8412526040113757855906) (lf 1335416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 756691606870229022) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 16845832248) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 9076897090125446414440) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597573) (lf 138554573062336) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 1080971123556745246) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 8855446048566051340318) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1130512370469748792) (lf 1876131) (lf 1876131))) (node (node (lf 9740205152083120300038) (lf 3277107) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 61026049777679) (lf 117658683899990) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 9298167914032467279916) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 1044909887320621064) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 9298239956233342550032) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 1135017065582624840) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372026984762366017710) (lf 10066984982) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 156136825323532) (lf 963877532305375248) (lf 156136825323532) (lf 156136825323532)) (node (lf 2056371) (lf 117659958689846) (lf 2056371) (lf 2056371)) (node (lf 1007711) (lf 1130512368053829652) (lf 1007711) (lf 1007711)) (node (lf 140204310192311) (lf 15972810832) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378424328) (lf 810742501865848876) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1630279) (lf 9371729708147047514152) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 108862053679174) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3408193) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1144052854756982908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 129757137633420) (lf 1008901982096457774) (lf 129757137633420) (lf 129757137633420)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 138549069316126) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 1144037459111116896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 11006509092) (lf 7986913395) (lf 7986913395))) (node (node (lf 15101075601) (lf 12080021539) (lf 15101075601) (lf 15101075601)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 1130538756467507222) (lf 8389369941) (lf 8389369941)) (node (lf 66528305946681) (lf 1062950674377605176) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 7231862348606289805445) (lf 3277077) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 98966986227764) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1646665) (lf 8265096200508301541416) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1044953871208480856) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611021453) (lf 3293511) (lf 11611021453) (lf 11611021453)) (node (lf 64324987412517) (lf 139647641436176) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513271052884049936) (lf 1008905280631341108) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 15906726061) (lf 9002749776382260445198) (lf 15906726061) (lf 15906726061))) (node (node (lf 116560313360530) (lf 3277175) (lf 116560313360530) (lf 116560313360530)) (node (lf 66524816023605) (lf 105564659515436) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191327264458147414166) (lf 137997836746760) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434528969722038816768052) (lf 9076843009546522525732) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29140078370853) (lf 14362001443) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 131956428636256) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 1130512369261789222) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675216444) (lf 1107994367903793222) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 963875879145463872) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 7379562415175108132908) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 108860778528776) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 3424597) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025317) (lf 7822230214356251344912) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 1008906380142968886) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503521126143666995246) (lf 127553281785876) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 3383707) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 131953073193006) (lf 516147) (lf 516147)) (node (lf 12691792317210438565960) (lf 891797947766325260) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528440377399) (lf 118759604551736) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 8264916051025648255006) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 16845946950) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17114783967)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1134993975838007326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 1144001175227400222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1130533261190987832) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3408183) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 1144031964036055126) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 1144008871808794668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404841) (lf 9076842994153359736840) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1225023080250851340) (lf 3473761) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855654) (lf 92369580261406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 8855446078252865290324) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913489) (lf 972859988790345750) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 10940039198) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 138550679928886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 1130538756333289492) (lf 2056413) (lf 2056413)) (node (lf 1144050111280234678) (lf 129756868477016) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 94566053601324) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736542807803314182) (lf 9297969753449839362088) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1044943975603830854) (lf 7852564549) (lf 7852564549))) (node (node (lf 765696608578928779) (lf 3522881) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12282405043) (lf 94567664025616) (lf 12282405043) (lf 12282405043)) (node (lf 16040845455) (lf 7379562419573154644020) (lf 16040845455) (lf 16040845455)) (node (lf 1126030764565946538) (lf 130851279847436) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 105564391079976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 698140414741495816) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 130852890460196) (lf 16577880275) (lf 16577880275))) (node (node (lf 123158188507280) (lf 12215148598) (lf 123158188507280) (lf 123158188507280)) (node (lf 16980091053) (lf 139651399532616) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 1130504672546062372) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466033208) (lf 9003056044246666379320) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2617319431) (lf 3326231) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 900819985864613942) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 8855446054063609479208) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 1130533264412213352) (lf 7986815079) (lf 7986815079))) (node (node (lf 17043571204107) (lf 3260747) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987297813) (lf 7379454313390888255504) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 7379562420672666271798) (lf 1728595) (lf 1728595)) (node (lf 16980517101) (lf 9530114062) (lf 16980517101) (lf 16980517101))) (node (node (lf 30238650327059) (lf 3449251) (lf 30238650327059) (lf 30238650327059)) (node (lf 11511308769138242404392) (lf 123156845821996) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9076798001593970114710) (lf 1130531058946473992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 107763280150566) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95119098552453) (lf 15033172003) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 16107110512) (lf 17114341567) (lf 17114341567)) (node (lf 1827031) (lf 1044926383417786406) (lf 1827031) (lf 1827031)) (node (lf 16980549853) (lf 1044953867785797712) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 954873083104755784) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745161) (lf 7822320301741961707564) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 129751499767816) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938927759) (lf 3424599) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 7379517363785671557136) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 900825486644019264) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194343) (lf 9002893894868871446548) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782210711) (lf 3506559) (lf 118209782210711) (lf 118209782210711)) (node (lf 11585104751533025017898) (lf 105565196386356) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709622509781) (lf 1130531059214909452) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528440148023) (lf 135252279214136) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88859811120685952419553314) (lf 17046683715) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575609) (lf 7379481342685233922078) (lf 12953575609) (lf 12953575609)) (node (lf 15101305049) (lf 16846094424) (lf 15101305049) (lf 15101305049)) (lf 17114833089))))) (node (node (node (node (node (lf 548871) (lf 16980517057) (lf 548871) (lf 548871)) (node (lf 96218610196615) (lf 819744752982736926) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 8264961087021922041886) (lf 565315) (lf 565315)) (node (lf 942181) (lf 15973179502) (lf 942181) (lf 942181))) (node (node (lf 22541129293831) (lf 3326247) (lf 22541129293831) (lf 22541129293831)) (node (lf 1062952877763674276) (lf 109964249989192) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 110514274869385) (lf 9371846803936382615596) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 7969876220142187741192) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222795) (lf 3293529) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 7822320286348798918672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 8855401035659521736776) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718443) (lf 90170020102166) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870385950048390) (lf 13087408144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 131953475846196) (lf 2056381) (lf 2056381)) (node (lf 119311374647496) (lf 137998239399950) (lf 119311374647496) (lf 119311374647496)) (node (lf 113039213253971786519593014) (lf 13288210502) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 774711505823563816) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 9297933724652820332584) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 107762542051396) (lf 1990819) (lf 1990819))) (node (node (lf 756683911430455428) (lf 3309881) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 1144037463741677664) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832672909) (lf 9371765740242601426990) (lf 14832672909) (lf 14832672909)) (node (lf 132506789159081) (lf 6789140486433576091660) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731940489) (lf 3228003) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 105563719991326) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 9372081013107238862932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662138960) (lf 7969741127546529169444) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10671546511) (lf 11544059948) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 123158187999296) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130504671606538262) (lf 2056403) (lf 2056403)) (node (lf 66528440393817) (lf 134155988795496) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 1008913530592428078) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 9371765736944066543656) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 118757658394704) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020005381) (lf 3260741) (lf 3020005381) (lf 3020005381)) (node (lf 16308920467) (lf 109960827043856) (lf 16308920467) (lf 16308920467)) (node (lf 130856783495310) (lf 9371846808334429126708) (lf 130856783495310) (lf 130856783495310)) (node (lf 68726792429613) (lf 90169483231246) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5704425477) (lf 3482023) (lf 5704425477) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 131952670539816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 828747552714588168) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 8560172045895129923620) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 352291) (lf 13423108168) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 138552693194836) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 1130538757407031332) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 8560181070686570725444) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 100066497855542) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 7379481350381815316524) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 6124994647185017716744) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 3244369) (lf 25840603750407) (lf 25840603750407)) (node (lf 99517816152213) (lf 9371720687753653223440) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 9371846809433940754486) (lf 14295916691) (lf 14295916691)) (node (lf 15906676909) (lf 8707601874500905631764) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832446984199) (lf 3391869) (lf 47832446984199) (lf 47832446984199)) (node (lf 106115288703145) (lf 98967723868206) (lf 106115288703145) (lf 106115288703145)) (node (lf 66526963769431) (lf 698140415009931276) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135041812513980596) (lf 130853024677926) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 125906229502117) (lf 16107044931) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 139654889193596) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 1130538757541249062) (lf 17114587295) (lf 17114587295)) (node (lf 2089087) (lf 9003056061838852423768) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 139654890127552) (lf 1138821) (lf 1138821)) (node (lf 127004935774343) (lf 963857187447791646) (lf 127004935774343) (lf 127004935774343)) (node (lf 1614019) (lf 9298059819944828796958) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 16510050422) (lf 1925349) (lf 1925349))) (node (node (lf 9740205138888510980100) (lf 3457325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877763625100) (lf 116559172272212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906181) (lf 9371909854331165917228) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820872) (lf 8560181037701221892104) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11745353871) (lf 3440987) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508519) (lf 9298113855443775946768) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237781) (lf 9371954905720602493000) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773452463) (lf 7305658333195195957270) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269907) (lf 900799095143686160) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 105565330604086) (lf 2056383) (lf 2056383)) (node (lf 761939) (lf 10403086356) (lf 761939) (lf 761939)) (node (lf 135805995245751) (lf 14496235600) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 92369916461096) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295801989) (lf 8264925063722461151272) (lf 14295801989) (lf 14295801989)) (node (lf 7315726437) (lf 1044942876092203076) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812294115631238) (lf 3522875) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071952929991475342) (lf 138549404860536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14765555852) (lf 8265096203806836424750) (lf 14765555852) (lf 14765555852)) (node (lf 1049465172316979368) (lf 8560027917512914272268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422724115) (lf 3211625) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669463) (lf 123155906297886) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1080987063925211232) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 101166076067876) (lf 16175194345) (lf 16175194345))) (node (node (lf 12953313425) (lf 11678277678) (lf 12953313425) (lf 12953313425)) (node (lf 8389107757) (lf 139650862661696) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1130522263792844822) (lf 6510321749) (lf 6510321749)) (node (lf 66528440164409) (lf 135255903092846) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 864790088998453300) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503777927) (lf 900812292504485928) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 138004682096720) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988683) (lf 3211591) (lf 11610988683) (lf 11610988683)) (node (lf 31339638579221) (lf 131951059927056) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192721) (lf 9298122882434240004148) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057873069) (lf 7969732108252646506510) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283269) (lf 3342709) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136309) (lf 95669054717996) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 891797947497889800) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528305913909) (lf 8560181053094384680996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 14362280022) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1130504672680280102) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 8560262135479863541828) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 1144021519950659638) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 7379517379178834346028) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 7305658325498614562824) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879765196806) (lf 3342675) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103916265447573) (lf 8855220860888101011472) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 9298122883533751631926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 9002758786880050085908) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044239291965446) (lf 3506557) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565532881064) (lf 116559910174766) (lf 105565532881064) (lf 105565532881064)) (node (lf 66526426865737) (lf 16845471756) (lf 66526426865737) (lf 66526426865737)) (node (lf 1135041811574325428) (lf 107764488110136) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8412490009117514285188) (lf 983107) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 9297915704756752678942) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 13154607172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 86869472206878) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940565910847266882) (lf 1008893186003435550) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925351) (lf 138001057972280) (lf 1925351) (lf 1925351))) (node (node (lf 9740205152083120300036) (lf 3326259) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11142112669538808283150) (lf 117660831383638) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044953874296258756) (lf 9371954890327439704108) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205487591464) (lf 1107960283043332104) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 44531361898509) (lf 3375457) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258007) (lf 9372026932528314974224) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 1144024264971583560) (lf 134705007206597) (lf 134705007206597)) (node (lf 1974385) (lf 118757322850326) (lf 1974385) (lf 1974385))) (node (node (lf 156136825651220) (lf 1080971122617221136) (lf 156136825651220) (lf 156136825651220)) (node (lf 1400987) (lf 123157516910646) (lf 1400987) (lf 1400987)) (node (lf 12765696389844770111562) (lf 137998642053140) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 135805189939383) (lf 16375513168) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483134469) (lf 3522823) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 819749701120606252) (lf 101716168335525) (lf 101716168335525)) (node (lf 56630687883271) (lf 7084360464600666636328) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 138001997496390) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 16040845511) (lf 9371954891426951331886) (lf 16040845511) (lf 16040845511)) (node (lf 16040960235) (lf 9395896332) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3342697) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 139648580960286) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 1135039055815180400) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 118758262374436) (lf 16577896691) (lf 16577896691))) (node (node (lf 12886196368) (lf 12080930868) (lf 12886196368) (lf 12886196368)) (node (lf 16980123837) (lf 131954818023496) (lf 16980123837) (lf 16980123837)) (node (lf 761941) (lf 747687708499165220) (lf 761941) (lf 761941)) (node (lf 66527500640313) (lf 8560262128882793775160) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1105927) (lf 3162391) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 98964100112436) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 963862687287787560) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 1130531064315183192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11610988677) (lf 3342663) (lf 11610988677) (lf 11610988677)) (node (lf 31339638464533) (lf 7379409277394614468624) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513271053890756624) (lf 9298167918430513791028) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 139104396091621) (lf 9076536752677232869390) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087049461892) (lf 3342711) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279119913) (lf 109962706092076) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571222) (lf 972862740790706184) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576213) (lf 9076870031144286797860) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274378863047984037892) (lf 14362632278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 15033368672) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 91269867634726) (lf 1843423) (lf 1843423)) (node (lf 14020088513050138345532) (lf 8560262136579375169606) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 1080969474624847936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333810761) (lf 7822284272944942678060) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 9127460872) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 3539285) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025301) (lf 810727105817378832) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 9371954895824997842998) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735787) (lf 134150351650836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 11677925422) (lf 516139) (lf 516139)) (node (lf 12691900403601495457864) (lf 137998105182220) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69827109511271) (lf 127555697705016) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 30239724216359) (lf 16913031292) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028280) (lf 8855211861385427648542) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401323098192) (lf 1269840) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 1135014319085289502) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 7379472340983537303592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 1130537659237564472) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 3424567) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 1144031961552699459) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296258696) (lf 7896026214343152943150) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108608430249) (lf 78074720927756) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1225023080250851336) (lf 3490145) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855638) (lf 94568603549726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1008922872817385556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 1107967979624726550) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1288063580368977934) (lf 10603749406) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362575925) (lf 139650191573046) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 1130493676490096662) (lf 1810587) (lf 1810587)) (node (lf 1112522164304265398) (lf 134154915053656) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630814725) (lf 3260681) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 1135001675037114412) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 9371756729744811786280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1130531063107223622) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 95667175669776) (lf 12148170899) (lf 12148170899)) (node (lf 15973728454) (lf 7822284277342989189172) (lf 15973728454) (lf 15973728454)) (node (lf 1941613) (lf 135249326424076) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 109962437656616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 747682759421771784) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880243) (lf 134151425392676) (lf 16577880243) (lf 16577880243))) (node (node (lf 15033958544) (lf 12214362166) (lf 15033958544) (lf 15033958544)) (node (lf 1135012671898681516) (lf 117661971955796) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980386013) (lf 891802896575283236) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543862660726840) (lf 9076843020541638803512) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 900827140072210486) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852103) (lf 1008898683561574440) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567))) (node (node (lf 25839664226315) (lf 3293515) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593337380) (lf 8264898028930557345808) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 8265042165009354391606) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 118756785979406) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836371475) (lf 3539321) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511308769138242388008) (lf 131952938975276) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1777753) (lf 1098963530357309448) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 11140726822) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125905692598437) (lf 15033720928) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 138554572243056) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1130533259983028262) (lf 17114587351) (lf 17114587351)) (node (lf 16980549821) (lf 1098997064119550032) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 963880284506996808) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527527676485877828) (lf 8265042159511796252716) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 130851011411976) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671497359) (lf 3490135) (lf 10671497359) (lf 10671497359)) (node (lf 6936804533563976614036) (lf 819734305072136208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 9298059838636526469184) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192058031) (lf 9002902902068126203924) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145159) (lf 3539327) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 109963242962996) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 1130538755796418572) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975260759) (lf 108864805060676) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88859811084653856798556166) (lf 17047249022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 8264925058224903012382) (lf 1581247) (lf 1581247)) (node (lf 15101305049) (lf 15570526312) (lf 15101305049) (lf 15101305049)) (lf 17114734817))))))
set_option maxRecDepth 524288 in
private def p41629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72c02581eaa2af0f1c2e690c69d7b04c40a8476f9d763adc38e8ebc8ed31dbc3088768a2ab25b4447c947111d454e32f8694a2a3096414d514f8caa07ca8a6c33b065e0932283c5070b55452e05b80d8a2931cdc3b351478e6e19443b3421d87c20f9410e514587be0cf28a1c627005145060988182a27f183489ec60f0e2944ee27685aaa273193482c48cd92c2233421e51378e6e449289ac13102ad44ce05b81109f2b1f2c3e488108f431cdc3b5479d8f3a18643d047199f263e5438c8f90a1cf0df48738964a2630734897c67f043944b61ec9080a25725fc457c37d117e22ba894c31f12f2227e4ae889ea24f1df43bc8b9ea24b19dc3f9879aa2471e6c3cc833b0aa944862728742a17f233c4a5c96312953ea685f8fa8a23f073c12f8028a23b1fcc38a510380be440a88dc30f04013fae00d862a9f8319b421ec40908793eee7e087b30f623eea7e0cfc10f6e3faa88cc40900d610fa4a6c93f1299445e15e839c9f6f1ea43d38fb6a22b01440a95113839a19ec3155111a02e20e2887c5d70981443611e867b00e6086257cd10d15f21d2c57a510d8e9a1d3c587510b8a0243d2884c9631075441e80b892c91d724544755105a1c2238a881c409087a02444b9c8cd12c220e2478c97312ea23c2880c47b08c2354287fc25d055543f670f82d71b3543ee27d90f992d623d64ae88f4a1ef1c4c08884c0a1eb103c24890f3808e10ca878c62b0f9a1cf42d550ef891e1aa2876c66f0d5543ae1a88b9ca1d30df445990e792ea22a24b3c3c507e120ae4b3882b21cb24642f8495b92d61ef4416c82d12b5106e203841aa1c7102421c50e192c2233286fc59f095d075e0e181d68fa71f143e950dd80e202a286cc7cd21b1436e203863308da106a86cc7390b55435e16b86350076076286ac63308e21a521adc35b10fa258445150d384ba02ec08850d18262054a863d0c70be1433e2e08421095d42be1e290aea19b1d743ab862aa1971f1c3bc87e8a19317cc863c3f5218b247c49088ba903b14e447e886e82b317c427b819682ab055400881588163072c022865305ea090c0f840af81620034057481b8016207440d50c38be61fbc860cfff122d208e2a888229f533e6c7bb87af1f5142fe85f8f750f5a3e8285fc7b70f563df285ec3e70fed42ee0e6832b047e086a85cc63503ad0226044811b00b63c52452c54308a5022608d805f01123e1a28bc5050a2e16aa411c33b213d206645188a51032208c4a88933216f1e2430386948113046c02e80891ebd426e32286aa800f001c000909aa16b0b141ce50b38b8212ca858c2bd067d422e0d3908b022142be1d283f4a117007c0c14905904624142bb40898236016476e81a71bee37e40898057011241ec0888337066202ec1ce8403036d022608d80591dba069c6fb8df9010e044c14e82a301120cac19d820506623dcc7cc839d2116100c30181bca1173e3c3d78b488113046c044805900ae422a856c131030d1fde3e587f6a15724fc45250a9881e072c0298028a14f138c2d550a58b8216aa845c1131bf23b746fb81a7053a0a8c0c4908b073a42941da81b6a14b110c0628b56a1470974142485392c6214a464c915119142860d38181003e0442830c7ad20c121d64b18874a13f1cdc3cf509d85960da243dc133073920a6414887a817b064405e509b8c661a5482f841ca13324fc48250978cf21a04156508383ba00a2435d08310d5425637682b0906b21ac41a89170be5424e2028f10a1231f2c10e867b0cfe1fda847c67f043542360e6821ca11704dc0c0508982620602843c713210b043c158508392ea245a840c25d056141fe2e08520a0fb41b42f9507b839a1a0410e4855927e215249dc953127541e639b8764a0ef16f4257507592c6230a839c681043541c648b88f992ea23e2837c861123122364b4888ca0db402448c48ff924223fa47ec82d11f941ae464891510f141a62e284b4a0cf0ed482150659186258c4815063913225744315061800e0004319841b0d2a417e4618963125d41763448fa4a0b71d341d587d4a0b31adc3755057913225744b5505584ba0ab2829c6710d514146306879a8d6714242d546b18d621834359504f906225ba826c0bf0d7e410a825c6770f3525064b98975128125160a7842f0a5120be4178944a0570eb481550499ffe2592823d009207f0ea481f5045839e07441ce504384ba0a2a820c7c9077a1ba43f2501d8f8a407281fc7c50b721d343ea503d916a21864b48860a07740841f8503983b640de1dc8284a06b104c2d550338ac6137c27e503189be14e2805d00b0e5140be09f87450a4540b63628276a05716e436287d6a0530af4813c25d07720e72812c5b9032d408e3e283550e9a0fc43e99021a01222d280fc35516fd40762dc87d4a037191435450198ca210ca80bc96110f940564bf88bd87e220ce41988bca0270a6c4bd8893928e224a448c975112140460988028a01f138c291500d83c20942805c943201325a44b35007834a4016459900392ea21aa800c97d10e724844394fff92ea25ca7fec0bf05153fee1dc82869ff30fd47fbc97312ea22ca7fac3c510cf0e8c1fa80c511760664418c83110cd3fce062819907f30474430896910990fde1fc837107ed3fc62d983a3032d17de2e683c7034517d62fb858d0be93fbe35e83970b55) (q (ReplayFast.packedGroup 6 0x187c375528380e247da8dcc06b23710d162088344a3af119c8eb421d839a08728a7c1cb229d44360e6910ca2431f348904fc180d63f0286bc22f21ad04f60c7813c8e871f343a14267839e099a10cc1cd0431085e0e6821683e7072c0f941f1839607c20f6c1cb03d907be0e581ee842b073410a46bd8f9e1af2229c41108a50b260e882c889df104c27741eb839607aa0d6c18d03591f963e487e4a03b0ec480e508f80fa423a912c5e32449488633e9220a17701f485d507b810241ea820c5c52081221e204866d2372221c45888d71f8215a4220528180ca01ac762519b87220e2c19f44398cbe10248cd8438a4ff138c2a9527d8a36434293dc847118149e60788028a3ab11c48ea5277847a48b293ac551249f19f4175c32f213d080633081c5249e0802147c2eb07390a261448383051d49ce3828732a4e3011c24380aca4df02d4075518b807a462a936c15124d7007c06c52698cba493c8c15267891610442a18344a4cb011c24b502987be40a292ec13124b9498e039823d238949864588886a4bf1fcc3ce51d98452476292ec33b030d496e192839c90bb1cd4299831910b949662ee84c0a47f19dc91f5257a20e1a4a92ac6770fe61462929c6b7097d43ce32f90f2a4a31adc31551d5807a435482f918aa35308a48d4485d82da1e248ea885ca49f441c34a508f839a0cec8475195a32a1a4a926c8571259492e14880eaa493179425f51c5839a4712923c91911e725a447951c18ca247043ed84f1228e0b2c0a5518b880e18cc8c55245a07a0fba91ac4092469490e33f832d213d490686c85ab027213ba28cd19d0f31141e28c8506926f197449b441d880e10728f9c1c5040147660e2866123e546ce0e291d9052a46ca8c7c65f231d48fe3f98798a47b0454048512f80fa073419d912ea16f192c8e049578cbe10f249bc93712ae42da91dc6310f62454a916c1cd245948e60178092a46f041c01452358a5e10fa919c5130b0d06260e6832d031148c617b922f880a0dba916c32b031148ae3018584a453197c8cb487d92c221f48b151cd8e6e19448e651c58cfe4712913c4210b09489638990bca3c34424049454d8a9a47828b4c07f22d1488e25c85aaa443104403f855108a545860339160a43f1704291443380a210cc28c85aaa187172c861521d8ad62f128edc3d70681258e1f681b69273258c49c435b844e0c3c1ad8096908f2584423493d92a624f28afc05f025a457a29ec53d23b616aa8afc3190a66457c8dc521b808602b28dac6472369253e44387551162253a90cc1a70305485e09280a8a42b178c81a51b58a2646d2454c97511520df28e3c673238d484e39a87a70f11484639b8798a40314bc900520f8c0a10f2900c409044e48020b7c0e302dd48063369201241b0c348dc520b808602a2904c1cd0311481e3c491d5110d14a602180a68a4b14942cd8528a3fb02d48fe51f180d647c2902c3b50509480e2078432a3fb47f48d75201a33e10fa8ffc43d23fb03ac8fdc84b11a1472e33886aa9187230c4b1806b239547e610f91f78082049c05351f58082049c05451d18926474242bc96110ad47ce1868200a3e346bc8cf8097838a025a8f7c8c309ea258c481857aa3db1ad436451eb8c8e1aaa8f4c12d02d945a6339841122d1479e2ff850f0b1545a62449168a3cb186c30e8028a2ff102418c917f2372467e8cf88d4a3c7129c2d551c78c8e471a8f0c5490b55477e0d38184a3bb17742d551db8bf21622452c4110ce2122445251d98cca10f2879d0f3110d475e02f91ae86730ccc19c839ca3ab22c44ab492592c62494305421b839a086a4a8c96112a1474e339848523a3191c35751cfa212023a8e6c51d05ee1daa8e5c8cf1f81446e0e2805d012f19ac88d4095812a000404b51c98fb61da28e3c4850d514716196821aa387101c019841ca36b103c8da51c18e6e1f6c3b251bf84ca0e72884d109118546f60199190a37707143358319040146d602891b4a37307143368200a17719d485d51b78cd2440a8dac48f086546ce46a919f03fd46c602490d0a35f1024334852d087d46b60968168a357180c2c451a9861a1ecc16d835b22c5469e1288b3ea34b003400c91a38a26054a8d0d075119d467e48a8884919b233446051258cee1fcc892919d8c3e1c522a0c62f0d2914f62a0853d0b55466e8ca8694a3331a548cbc43d232b438449651938dd6187c3b25191880e18f4279841ca31f210c879c8b111ae10f221dc4090875156e208848721e515662ac85a10ab5463639b86510c55462e27a841ca313162c2218584a30f194428890f4a033103c80c51858066024a8c1c31922c505ae204843f02d6216c46951818a5e2eca8bfc6690a6610fa8bec1a9228145ee8a9805f126a45e60498841922a21028bbc07101590d1633e807508a50d0e1a18389068945d632286aea1af070c86b51738eca0b043b45163838a458a8b8c04500ea02b28b7c187030a004407f80a8a2db071418782290402441c34b516b9102212e4a9884aa2d315142295167802200340c05165801a060a8b1c66100ce08028b0c1c5025a0c34100915f82da220c42dc93f10b50c260f0814f060b0c241c08304a2bb1f1c2e583d50fda456e80081a2a0e717742218552831302048394185831200640c247878cba18c439a868f125a25844a88786a2b3) (ReplayFast.packedGroup 6 0x3c2e7858f091d42019405a85f98bf203aa285c34500e642e42859107815a011c02091068d333ce479886991d49441e89184ae8a17142c883834500e642e479a8f07043e08f47998061176614bc94d529d829a04f294dcf391e5e3cdc32f91f5087a3a9446790e120ea24b494a8f31230e3cfc94cc6310f661a5294ac03921b50d162859107252a0d1294bc63d08394a5694b8f07176614bc94a5297a2fa3cca1a2c3451d8d3d3e2899202868b441c2858345252e02bc0938f07015e044c7998f21176614bc4e2840900c23d3c7e08ed3119e235c0b2815f24c2080c0728ea51e6e206c01a80390b0e3b942898f30a52f0d14883850b1e0e018410f8f391e663c847db91b31f8224a479e830b21c23d044968677213e3cfc49f9295a3563cda949c30b23650d16883850b068a3c1c5d991ab25233cdc2988f40a51f17941f081ac903f207c0755107a356441a7a7c6610cda3d3a900c2bd0601441e79a910700ea4284900528d861a46ca945c72f0d514a063389210a2f745ec797481f9096207a466c0390cbe436c8d0843e8d3300e486d865f11991a5e47388c48c0b1a643028696a4bb3a842978eaca48302d440d523b8c9a12ca907c51d203140b63d6902ca2fb01d485051079e66117c79b4f298bce06b26dfcdbf1b8216aa792c82511093a8e0328ed31d46423c33a8219052203bc424884b20ea234421e86050cd2106c7a54ea380ca3a8c79280b501d217e6424884b20ea2344907841a8a1717e428580710022060c8508eb18bca13022fccec70bf202bc08980710a1600440c1819d1d623cd40238041247600ac2618f290cf608641488f3300ca3ce4077865f1096234421e4f299e6601947698ea31e4a3ca405a90db1e8f49ec0744ed380ca3b4c7e04eb18a160044038928703063aae2f284c48bf33b1c7588f3500e2142c0238041043e00440c1819d030e0c2c2fc809f1d563d1c7a8c1171d493d1e10f8071061617e40328f390cbe10f4769c8d1109603a4768c0b51d493aae7558117158d3ac679a80710a16011c020821f0022060c0ce8187061617e404f802b08a642e494386591d623b447698ecb0e3a436c7a1d05f25113ac6038821f061617e47a181171d5e3a8c7588ea900c647cc38e910725113d0e038821f06162b1c2fcd25d0bf2045c05a8f511e8e3d3c2368f429ea3114c85c86592482018c8f98881109603a22fcceaf08da3aa2285c071015a142c2fc82491e5d142e2fc8071015202b4093850b1ea245f411e8f2ea2fb087c799910b9e42442c8d98ee5061642b28b6c5671765442e94084091d8e3c8475281c51f8246cc05a803511ae0c2c413812b030d3d4610f811308a642e494386591d8e3c8479e8ea500c63d42285cf350a1645b229ed17d0989142e79a807108a648043068dbb1b7248ec88592030a1614f2944c6330d254a1e33c8452a4db1e94348516da2da3cca92eced108da3b2a920cf2908da3c9291dcf3908da3cc2906d10509b1480679b84771e7146ce7e0918ba33e46e27a6c6430d513d1e23084571e8d17e603880ad00e23d348c591b3214216242fc84c0a367428479b8bb31772159c8878bb4a2ff45fc7e0518ba356462a8c6c0351035462e7a68349231609342618f33231a0cec89787130f3946368658bb2a3170d2403890b904993d368d58f4ca3031684260516d88c23ce27a6c34900e23cd47a690a10986448c8b6866f0c8e02a409384b322d71cac3544f4d849a42e47a650cba3023cda7a8c0b5052a03ac8b581fe9e9b432c7a684611ea146062968f40a2ff235c93081fea2f73ce41148f20a2df19ec10c516da2da3d3422b8f44a2db11ac22f8f42a247166426050ef90aa002a865c47708be3d3a85cc68108a54286339845282b316cc0ac5091a06a4902219c40f0865422e33f912282d701a40b5505b80ee45ba816c66122d940ae234917a9033197440c4ff3875a3fca443c06b110d3fbe024926c8a3319dc28c4fb78cca46ca1adc05d06b525d6233918092d301ac90047878f4a1e1a4b0c0772141257603b908a92ab073484849538f9e3fba4a3c3af2059251603e925c927f119491d492b881e4632494c06b22fd249e035920c92431e947db491f838642e248ac5cf2195244e32390ee922317044a247d98f8a1f620ecc1c303b1105e20384168833101c20c441f880e107a101c1c5040510fe204843e83ff07140ff41fd838a07f23f5c7c70fd51fc63e387f08fdb1f1c3f647e98f8e1fa2487c7c5205524363e2905a8fab1f143ea4441881211023ebc7c50fad1fbe3e387ee917f11c48c5406d917e01b2434c8bf10d1214645f8850915b248445648b19242247a15dc8b10575209e4588826908722c44214895922a2252412c9151049241e48a890691ab245446a48db928e236a444c9471111213e4a3884e91b3257446c489992ba2262455c969115520de4b4883691bb25d446e489b92ea226a410c93f1041242e49f895491cf254c473481792c2205a305c92b0c1523be494860a91c3249c30545979226165a46fc90f0b2d23764858596915b24442cb48ab921a165a270c8ef09c1128e47084a2912f2374251489591be128a1bec8ad06f920de455837c8577225c15d4821912a0aea036c83700d9002e410800a903f207c0054817902e002a412c8250015209e413800aa3271f6c3259192a50b))) (q (ReplayFast.packedGroup 6 0x3740398681047a08649048345090e3cd48fb84551ea2135479c40ed9e663cdc06e80ed241201cc3408219068a121c2858113024e3ce406e834508aa135479a46b39e123aa4030926e89ab0f7c1488f311b7636e475280b5252a2304462884711ce001407584d309aa067403085e90e3a3c1c0dd8f3d0662100c14f839c8a1703b41a284870a1514f6132862a8a1703740398529068a3cd48fb8f511e623b9427a90cf15910d762d084c481db03740768f370a823ce2076c345014a028c06e8073090e115479b821f0d023cd407680ef15a23d4479c8f311e5e36ec6dc8f070a163b940dc81b70bd2175c1f684c50a7a1dc4359835d06be0c2c165908d1fde0544152829f076a21ea359c8a72156241c499857b0c0a13cc762453d9e824a44188881906b903be10e8fb681db087c79a80ed1ea23ce47988dbb1b7218cc07784b71eae3d0432e91d521aa3b9449781310d6646c44a58f3f02a213c439a82cb0ea903be29e8f3d1dca196c8ea40ed843e104479a80ed1eae03bc79c46b3a4fa1acc84840ef839a03bc8a08131033a00a40598f311e82197486a892f125a41d4423929501d24a6c7524f578d0212dc19d912f030e0a9414f8713031e04dc09c87a30f9a0e742d584030c0206fa077cf31255619747a040ed8a7a3ce47ab818503521312002c0ef000a03b27abc21f06763cc4955865b0cba3d5a955d1d51dc94aa62988788a54f0cac0c24f598f6a1ebc7ac8645254b1cbc35551d98f5a3d02782cf391e623cbc32f87ad0f6610f476290e11e0946662d284c0a31b197c31991988007019433491af0a5a233c46888d320ea212c48580eb0f12000c303841a9f6f17940d642f185e210041b74f2b8d763b4e05c82668a831edc3d58f2f24c63d020b8d05f0d1d037606e8ec682df2f742b38bcc81bb3c841a281710926125422a8f2b1e6a3f0446b926111a6216c46790750cda01942a08ed31e6e3cc4783852f1f6e044c7a880dd02de01048fb8ee51e5e00640a8815305ee13c479f863d082d3ede7958f35068a11542a08ed31e0e05c424a8f370a5e124c7988fc1119e41d48c691d91f6e3a928ecc03923de15b420c518d9e563cd41a284550a823b4c7838171092a3cdc2978bce9f6f049c5654171868a11547958f351f82438449688d724c219b403285411e723b4c78391d91e5e05c40898f511f6e463479b4fb79e7210d422a8f350abe125c7db8ed59daa4a8e2548f3a82e30d1422a8f2b1e6a3f0446b92611e7201942a08ed31e0e476479781711e6e124434c8127231b180c885c405037d05c61a284551e563cd479c85411da605c47834fb78f561ec47a0910b1e7d05c629784551f820194469885b11a2212c21a8fb723de46340ce80ef01d207dc0048170a31b235c93091d91e5e10149494ed39f82233c0e28065081201c49418f511da63a940ce80b52282060c772812b23193cae7908541068a3cd479984550916123403a848723ee3cdc7a880631e723cc47528661252a23144738f2b0f561ec476284d49e573ce494a88c520ea24bc47390d522f6101479584d3033a4a4e2f481baa49f19bc321872b0d5505ae32186aa81bb19b42048063038a04b401e881b01ba05aa915c69709a947be7e0910509a546ce32291ca9e8f0f8c1ce4f2d8bd206e2795c0b51e8e4a52793d09911a53b368d7852d1d993c8e03880a69daf21847f8416f861a2b2c0b782029dab18bc38f868e9d9f3fdc3f74ecd91a642642bc4ecb80ce4762764c2f70a3d05a642b81689d87237442f4ec1a3de22fa2a0c34508aa087c04e8541092a1234249869f04923b047618f231e4e1ed43d78f2b22163cb2761cec31d923b3c76687b50f5e3b5476b873725261e7a761cf371e663cbc8f887b51d853b067908f331e6e3cc479791f1251a46cc7a08f070616061c3cf81310e6e3b9429284f5178915062a08f3890fb1cf491f45419d8e3cd41a285411d8221f47908345043e018422a8ecaa2174a7c261487d88aa122c2438f211e6e087c3d587b11d8a19847988f411e7e4a2433e909f125a0c2c43e4ec1843e11547608ec71f6f3c840308ecb9e6624a47db91b31e823cf4185925e9d83087c22a848b090e3b1c79080610cc23cdc798863321aa49a4100892d1e820c2c80b81ff052a497c79e45419d8e3cd41a2824d0a823b047838ecb1e413d262b38aca9e0b24b49444ecb88aa3b2c04e821f1e0a0c2c8568f331e6e3b947e08491119e3cc483a8633007a1074278922a9e0b11548d98f329d97087c3d587b11d873d040318f331e7e3edc94f8f3c9d83027410f84550916121c7658ec11d863b3c3d587b11dae493c76a4ecb9e0a3c9c3d587b11e5a493c7954ec19e6e198403187ab0f623b043198ec50d2624bc4969075202e22fc95191f29d8b1c7479e8f41253e3cfa760cf091e96493c7a44541849a027410f84551d823c1c79086611e663f0488590e1125a1a542a086331e7612a47984ec1813a028c10f84550916121c9528ec31d8a3b3c76586610c6647547608131215a0c2c1b1820102ae13c400352a5843e3c8479b8f310cc2018c31991d504024a8e1858f07215a3b92950c15f1035465621e871d23294a7e39b923ea537001c27891b0a20f16f4256450b917e13d44639075213224bc2bd84cf0c090d16763834500e642e42858241220d49ee075927b0831) (q (ReplayFast.packedGroup 6 0x13129b4c4df0ac614e29b3c6bf0fc94d9647a84fca6c703d405e536184224512412c8250c154d7e36d86cf0c554ca62e79328a6bb0f243f6535b92e24bda9acc3ab0ea61f52478c4df0ac61de427e88f10fd94b8e2e883d50ef24b8c97b534f81a24d3a9aac25d02021c4c9aa535784ba4d561f382b0a6a7076c17f53518dde1fba9a7c0cb00514d360ed824aa6970af418153498d123dda9a3c4af268b19349015343a0761f529a0c20b06794cfe2e992eaa67b40843eb533b8572415a99cc1f50639415e1d590570fa94cde44f886ea66b085c83d870d09854cce33d8216a6633ffc3f7532f89ce04f2996c2231ec54cae10880f9055523de43488f692bf20cc4af53298ef21fb2993c2850c9e07c2992c3b10b721afc3eb532383b64c7c990c7db050d4c7e0ed8300a63b138c2aa531b8e8a0c0a98cc1f706394c5e1a98f76a62b04fc182531380f200a2988c74b0e9a33022f6c96f116217b2987c6e101aa0a2a986c10122594c2e362890f22aa09d2984c89305314c1e2b385f4a60b0f543f69303a0020692980d0d90ed534a63bd87851a51415e82b82e0a5ff25dc804890ca5fb0c1c97dc391050d4be62da874b0fa94bde3a5901ca5eb41243ea52f3905a25e2978c8f509f54bbe1ec82b08a07140c2d552ed8f0a1fb2975c3cf25d31dec3f652e7857222a2972c14903354b8e82487eca5c303f41584f0f8cea085a47fc8ff12f939be0ad8771068139a610282aa9ccf3c3c734806b00d2399a734cf0f1cde019c7344f0f80b6017402f8f0e92e70174233866d012625cc21f52df8c9201140f7517d891a45f296ec64525494b6e03b9010a5b319b40ff469980f21a6296bc635006220ec41c8875202e247c0ec8ea7074e09641be52b5a56a024a1bec66100ba3a9c8f982b907960a6c449837ca54b19bc95251e1a3c2464294bc4f9252d150603c8540a5ab0b2c0ec52d38cc21edc86a52d19152222c13b52cf809607ba84ed09d03b14b36461841aa563195495852cb8e760b22964c65500a63c12963c2192052086a962c07d0656086a961c04f0ca60bf40f84f4f89063d3a960c26707394afe35d8266a57b00c404952bb826a13ba95cc61f0c1e1daa91ec02d00b248f295bc23724594ad60448094a567151424190b8a563014c901453f8a7e14ec2d5485590aa07628cac65b2329483e028920e9e1308ec78452af8246452a956c8e710794aae17981f0a5370b6494d52358cce00b408a9234a53718fc0ec528b88ba10f293dc641083549e6332802d0236440a92ec2bd0681215642a814aa497199c02e8119246b0a548ffc091222207fa8fec68104312116332805f005a046c21e8973011d032640b8845019147ee09280aea34310f48d0841aa0bf106c82f8692a3f300f416b81d8a31b019c18691f2a21b194c0f850cb808a02b2855c3b920853d6606a84b09eaf01cc0564f5589c647727a9c03f0c823d4c16b88cb105207627a9c4f508393d2e0228f229e8b01040544f438a5e117c21f4f0b8cde4a2a784c6750c923c1610d821903e240a40f74eeb8caa07c2762c65503dd3ace004852f120a234a0f5c04503d53abe2ee84c49d5b0114053487780de02a242ac85510ed3aa609080a69d4f198411581fe9d47017411592389d431a04080821890f71b843994847895e1ace2cc84be8d330a9c303c67b211917e6098927922811506153916e868b3d0c94a40ed87c20d02075c4ed0e7e04f206ec2cb02a900260349234800b06740dd40039d8e03740398f3501da09048fb8f5101ba03b4120807323ee19d410c8291068a124c246849508aa1a640328003000a002475680b5007217e2004c073048219d410c829123ee0014032821b0616150492e8ea108762344469884b10b603ac004816c8a83019405a803901d63c2c425852f11a210ea002c0650a821acc8fd843a80071a6403280dd01da090403991f70cea086c185821905220d14249849508aa42ec847860700063ab47a980b50cd247fa001c065108e000c8a0819d000a3a8c425803911a246bc759400390f63a9c7598f59000521ee03280b5007203ac762884b09ea23448d78eea908f019475491fd1e951a660768345091a3cca303c34501da123426145419e8a14bc78440ed81ba01cc1a284551e6a03b421a8065108e08f493191f70a823d547578669022e02d421e88d1109603ac148910d0985150642380dd00e608f48fb8f351ea23cd40768065068a115442380dd00e608f48fb854109221a622a0cf3500ca115432f843d11a2212c039823d23ee498c43d80650cbe10f4870892d11a6242c468884b00e63cdc2a090cb1e823a9434780b50c0e03ac3c482910616085243dc8191d4a443405a924a908f03b479a80dd00e60d1422a8847092221ec79c4ed584fa3b4635c8ed29d8b02d493d493f911e0df2453c5f11156246243dc06510f63c148fc869890f73cc434c91f92319211e07680651e6a10d406e834508aa125c4238f511e723cdc2a0865f087a43844968ed4908f3ce40768435068a125c03280dd00e6115432f843d11a2212c79b88470cf621ec052812704320a4476880ea90f7037479a80ed00ca0d1422a865f087a4384496804700e6029c2a0821f0c0a24fc762852d1595211e21a84c290331c7479e450b857a0bfa26ac67f043103b61a280ed09163cca076cf3301da) (ReplayFast.packedGroup 6 0x62a61dc21f031e064411882331b7237a485494071bde11d46fb92950236473a06ed15f1bfe09bc06e8c3b1a8611ec6fb4c3b808e37bc2368df681bb09bc2cf80dd0317011c25740dda2be37fc1379297187600ac6fd8d6d27de350c0c592d721ae03746f452d7a822024294bc6330c6a37bc0298db881bb20ec43a907500564b5c707937d281637bc06e804f1b1e4a5c705873705ea1daa06ec02b1b72037402a540b8056014c0288db91b1e076416582dd0f42382a9bec87520ea00ac278841d1bde014c6dc940b03b14b5e4208935107641d4015865d0d261a5438b87a51c164b5c2788511083a37ba96bc7db072e0e148c987692287079414250d7907621d483a90611bde4a546fb506180a601446dc90d71b1d062e0c7818d00be017402d8df31b92368c959854503160cec6f7832b1c1e37a432e9060987709bc015915f1bfe35b49f78397070a0634316864d0c9e192c6f782851b72382c8a18c3b1a86015423a92d709e21074465884310524a6c6f494110122017402d937ca823046c6fb540780be017402d8df31b9248b46d152d79bfe350c23a8db925ae21e406ec0dd03b14b5e464927a9877382c6dc8def070a167c1c985a90086363c293830709f20b7461d8c6b013e031457a51439b7237bc70583850b3e0e4c2d482311a86010c6c78527060e13e416e8b8084df09bc6fd4d3b831e0644312914284df457c6ff8d3b1ada4fbc0c781911bee4fa401481cb039a18546dc8dc9006e18d4330822521be4b5ca038693125e24b449a8875202e21040eb81d904de09aca05934521ea120c6a18df324f248f41be540b8a2614446c782dd1c15501e0e58db90c2a0e141c9845508f611849018d431be6144c28892671b1e0c1c7058e0f05ba1e9452a52d7a7de457c6ff8191031e4fa401486150c460e141cb81cb050a36e486f83930e2e1bac3ed8e0b25ae115434392030a26363c18382dd14a94b5e6fb8dff0e3a072c6dc81cd1b9208946b680371a76501c6a1824f023601744c680910252036c96b54079bfe072c6dc81cd1b9208940c6849114560934301840503754fa62cf9406a2bf063c2cf819122be4fa40149407881e12ba9f4d3e91bf6457c9f786430b3e12bc0e58db9070a0e4c8da848f1b1e480c2888e0b060e0b744db53e99ada072c6dc8037039a457c8f293ef280e087ca0584551bee437c9f484931be6350c02f940f023620e40485407a2be47949f786430b4a501c6a194111be6123405586ad0e5604942625411a822117c6fb5411a80e350c6b681cb1b7200dc8af940f1182504493d8deea82347948e8540f839a3724035866d039636e40c7818d202e438400491af087e368c707852b03160cbc1858de9044246e2a03cd6d039636e401b81cd1b920e141cb828522be47949f7822300ba289ca0380c508aa024441c90df21c212147e08df2a3cb063c0c891e4a81b190ca04c7310d5550163378673097d4df66d1937d1b91457e86f93ef0c86014c02380511b72350c6c79405281a123ca048d8f1a86063432c86750ce619c46e48df31c1e01748af8da3281e14ac8b3830b2372221446a8440a81f063c0c68182a81b011c6a1802b1bf61094a0586750ce619c46e48df31c1e14b44b9540b8c86502639886a8a80f190c39886aca80b16942d4821f045a088c6f48dc9238a42ec33a821b1c1e368c185805b280a37ec2ab853123d2216c46991d71be612148505405891e1abaa01c46f1bed023602d808ca803115404a53ff8a220c1a9fec47b097638f29fdd3fb1c6a11e471c53fb88c6119c72353f98b9a4efa9fbc05b23d14fd633a8218a7e711ec71353f18a860d029f7c59f09654fb60c7819103de072c3098028a7d70f1c1f953e9890e121412752c98d02020496453e78d9a1b6431553e5882610442aa431b87860c6c1f993e3913e22da9f0c7cf0b554f7e0e781cd05554f7621284a0a7b705d40bd8028a7b3172c3e385b311554f5e2ac855d09c6162a9eac4e30afe14829e9c26305614f4620784ac8daf1b5c365862aa79f1d643af862aa79b172c97493cba18217c29e4c6190c1a1daa9e3c5b327694ba61e792e8a78b16cc9da906f0be14f0e2d993b520de17ca9e0c5f5023a214642889228d371a6c2248496a77f06949dec86b0be14eee7ff900307aa4e140d286ed01b6131a9dcc5dd098d4ede27185dd088615fc83985550ee2056c8ae53b5875a03140cc53b387b60fa440953b19f963a5422e8fd2a75f14fc2605111a22247ca9d6c3a126d94eae03d855ca753177422684c685671c4c157c2b307160aba9d3c07b08a54e9636e84aca74708141a153a18ee20cfa9cfc205273b466c156539b8c9207ca9ccc6850f714da63bc9368a6ef1d341d786c50fa625ac4b68899111e4dda9cbcff70fd94e564488296842f19fc10b53938b6224329c8c4eb02794e3e22684c0a71b01e410a538ba412130a9c4d22121720cfa9c3c6ef270b0f542e987eea6770d3c99d42e3874e07541ab82e2a63704fc98d519d8c324672968c25925a14e0e3e3877b057244ac3f65381826a4dfe39e84eea6fb0cac03e9088a5e71ef497987eca12b036c84a537b9152222c13a53798c9e07b29bbc1d504ea0dec16f53758dde1faa9b9c89105354dc691084c2a6df07b4329864f0fc94ba62e592e8a6db096413b50578ea6415a9b5c7050202)))) (q (q (ReplayFast.packedGroup 6 0x26346c18059012220ec83a8875083a05240ec498d811e26347014d69811e380c08c8def1b06263625d8e070cb61c749448d79125d015e6eb8d67082228ac0478e03282e35a44c68da9031e064402b805d0052072c6db498d9456375c6b48d670822505c042808f03a6093c6bd809100b226326b4ce030322044c06c8d6920d635d24c6c98d012135ee6bd8e02931b063c0c8805700ba00a46c081231319375e5158d631c05359e6b38a2a9ba7465c94c4d67811e380c6f9805f1ace358c6d4c0911af720ec6bcd0751aeb12a46fb90db1bdd35a60478e0304d20a0c48f8db89acf017c7018d630226023c70181911ace03642548df704d20a0c6f790db1b72232c414891e9acf01346f792970cbe46826b1c033095237ba515c08f006e4474982807914564fbc6b18d691ba6378493c8dd69ac744749f78dff28521984934808f220637ca515cdff223a4c149fe803700ee015c0069269011e35ec442884111aa0244515802d005e35d46b38d632346197c0048d789af7023c88e930527fa49a46bd865f2852440a6bdc08f223a4c149fe8d7b1c0600dc03b80791ba636a48c18e431bbb19dca034d7b806e01e402b82911af638f46e9942b1d4d35ee01b805724d250b46bd8ddd005a19b48ff542d806e015ca158ea71b9150ae01b805724d222144208091285300b46b653fda7fa392c2348e34a84f501ca12c3930b521f6c3a1541d8c66106aa03c6b70fe61cb438a5305a23a466291ec66703fe0a546c1511d871a00dc03d839701020aac03f801b011e380c6e48d831bfe35b46d18df70cc200b423d924b247a381c41d883910821adc33c9075202e24d494a91831bde383c4958e0b0c621a4c38b911ca0fb41f43eb4e1ba0da1f5a047ce03043e386ca039305283a502401b8081011d50766ff82311b71023e0479407a83a350a047ce1b2846087c9f78df31bfe501c118865f1b7210f4a0488d724d235b4421802d011d508e6ff82331bd1501603c84c09c371694a028e1aa813012ca114e1b8c86087ca044dcd9b9236e41118d429a7f37346ad8d3f0452351a6e6d4251c3608ac6e654258466089c6ee5061a0c2392aa11c64f050607baa10c121006d41868308e3ca83b5074a0fc00d008200da928c18f03224942a0ed419043e029ca0dc127006d50662d292d6a39f06348e752d780de4b5a42ac63f05ba2152a0bc18f032207340408028a4bf0cb492f5415850e504e2cf819101b20134256541188aa023aa07c5d303494ff623193fc8d2f1a5c20d53ed809e4fb28b1c22b22c5502e2dc83b10fad36ce0b287851b654fce80283f2a7df37fc2348df2a3fb02048fe53e9911e22e28d1c18f23454df60c681b6a60b37241158dfea5af01d4260516b88c649e2877c6430cde45aa0a5d0ef02954ad60c681b892d3119c4b449738a5e25ca934c0371ada49a46c181171bed49a603794111a85494630986150051473e20281b6a38311842368e22a2bf104425f506188ae38ba764c397071a06440c6811109760ab2429c43510a535ce08081289a9708ec3554c3b8ba64c12515c02d006635ca49bc66522052416482847527e524166a9846d1a95214e2d284be8f4300b495a426f80be10fa0fec18f009e054a06ec6b7222500de9f78d6d22be37fc06e81fd1bd21edc01b8d43005a08cc23e92b51076210483a8875126a09bc20784111bde37cc32f90d484df1edc1378def0c66464496990d521ae382c6e486590cb6383c3258737039a4944703426f831e064485490611b7200a431a81cd0d2a19846e44037a2be37fc06e81fd1bd21edc6b6890504de072c0e68db91b92093401b8635045e19845158695125e24b483a940f083637cc2438dee84df457c6ff80dd03fa37a4482826f031e06449f4802884df011c02280431bde36e46c7822f1ea508062078411093907f606e915f1bfe063c0c687a103060604185832b065e372470781fd1876214c94b87ab0402435c02e892f1a8641d413741fd8b52157c2d285530822383c3d586610a56063c0c8818d120a00a40e58db90c6a0894100893700ba018c9308d431b0607f4148812502211e8606e818f03221e84764840f238200a40e68dc89d93157c0c7859f0b5206446f78ec91b1e148427a89d3139e00a2764c18f0b3e16a40a98ec902a147068af8dff03ea03743d089051ada0e5c0c783850322103c8548029050a36e411289c7134e268c062824f014a260a482c4771bed1e866d180dd22be37fc6b693ef0f4237244828c3b88fa11c46a180471bdd24164298661252e157c6b6859f0b5224147078c3b0d2a1ec4705864b0e6e1f6c85b8767029e10bc2904c3b805624bc49a9075108209bc95a8d42920b1eac9344853844a08ac6dc80451a851e866d18dff0f42011c021926304de37bc6c78e0f118e11c427a87ab0a6224123d0cc3b1be637fc94b802b1b46157c2d285a91a8611f44298def0f42155c25090b88f43471410f8237256a36e441d907510ea464420e81d91c1613c4165864b0f41214e02d847d252e00ac02980511b72363c118812d247220ec420885310ea24d40ec82dd1c16435c8e08e0ea1af19743d586949877368c2af8dff0b4a16a421a865f08ca00242aa88cf20ea09bc6a18975084a1272137c047008637bc45f8d8e81bb0374137802b22be37fc6b690d71876350a86bc26f0b3e) (q (ReplayFast.packedGroup 6 0xc4c0cf4def875e16e46f792a0a88f400c0d2544590c24a82a21c745060d4c7e3c9931ea883098c014543f840e0424157543d855a50d415852278936489c24f42b584c60ad2a09c59f282612caa1dc3e70f961e4c3c6853da08a14f41ce54399e5612caa1bc04b229550d603c821aa8674a84a18d03d07ed50be160839ca85b103c2088496a857038c0d25429884e1d8c32b428d851a0c1aa13c39d208a0984315537787724ddaa10c07d12a9507e0f38288a83740d488f5419803e061aa0bc06f1b91501e0398214a8070dec14c53fd8176099a9f7c1e505114dde14382e585ca0e729acc5e707d21fda9a8c70f0c554c7e3c6862aa5b3170496c531b89ca147a989c5d103494c2e45983eea60b20cc1fa52fb87c20e72976c1db1c0e0bfa96fc2610d794b6621084aca5a705942e881a2a59b02fc25952b383c60952950c5b927694a5e48785b9209e4ed2146c39105194a3e35c839ca5171be437e862a81db0af4076527b83b6095237fc4430ab11bee37d86ff0c5549e626692cca32b0ec498550c38f8e430a191c45b0645359e2308d66a0c311848ca434588da0d12466c46111993b062388ec09c470f4c9a84d6d8b92388a6b4c6311ad918fe31f8d68945728ac830526f80be4a2a046c02f0119495e1ab9376a47b08a4969523b87724c7a751c47d1d45211623188449e8701a47a14ea181023a8290cc077243145b62b8916c89c3103427042bb83920aea410c1c91041128e20584a2912b102c44a48978816225a88ec5d32239429e1e790a6a46b175c2624df7876237da8ffc5bd096547e601f927aa38301ac96c51bd8b6a4d628dbc4732379468e03891409e9f01447a7502380fe4aca7ddc3a520453ee67dd87a50f5a1eac7dc4feb8bca3faa6dbc64f1b6d468620894169d8b014c762517f848e4b7a85cc0812171453e029914ea2f30f548018fff0ba644740d1877102b6155a88ec3d50fd9440e1d885b910c240240cb931b203943be1029144a14f173c976506b87420fba818c5b7276940ae2e990031ffe068c18887ec9fd70f9408781ac9e5319f42a484529d93172c2f84ea7a47612ba734c2bf1c05390e2e485b30be138f60be928e903b20740d143159ffe1fac18a88a8829702d401a814a9c7317343e385f32186245c3769003225a036c0d24e358b8a38be37484b29c5717c4713d0c10fd9388e2b090309c170f7c7344e0787220e040ed82869c070ab415880b7262537fe1dc92fb060137ee1d292f89bef16e40cc4df3833237be43489710fad37a603c91309baf375c26241bd8bd206f26f0c8350349375e899807b097d37261f48f289b6f012c14181f29b5312942d54da38c960372191c0330c66197c049902b107620e483a90e1083a158c137432186460dd41904d8f80ba3a9a6c1d17d0bba191c2ad8d818b82429a6bdc5c11ea935e603890ac931b063c0c8898c9aeb150c3ce4d6d8cba1e9434a4d6985ba07626b3c06b23292c2683a941c90a7495c0ff402b8056350c4298b0900de5082584c853283601d48cc498f931e38e471a846b1c45263e4c78e2b08be389a4c7c45908ae391a429d41f1c062c2422a898f10a600da4c7cb0908aa507c0478e03013a2aec93488538952380c4c788529613507ca0c80a883af19040eb4ad780ea02a2515d1c11c6a116c713498f83220a0c06c488180de13020ebc03f03ad214e6dc8def007e2c22425c07b1d91015e00e8fea8057015c0478e03109637cc4298df714562b5c703802b006e22044c7402b9c0628ac015884b1be6214c2d284a91bde2c246b1c12309812c260478e030322036413482831b7219040eb4ad79c0628ac6fb802b109637cc429805f011e06443329279220610f46b68113119e12a406c90751bde0a0c93d8db8945700b46b18d6c83af106c83581d6931f383c4c781191b0601e403b8dc91252368a4c7d1b71c1d220633785a5280e0434260485388c637da425c98f08aa214c03d8d83082200aca0b8dc900ba015c0478e0321de381c91e82951102212c515926924de35b2515c4a9280637ba4c7c85300f6360c208802b282e372402e8057011e380c4c78dfb091243bc70392351ada358c9258df6931f214c03d8d83082200aca0b807f1b46372402e81c5010a023c0c68a2b24d235b404a802d016a20ec094844d088e2c2456b898f254128ae42984110056505c03d8dc900ba015c3398e03011e358c25480931bde20ec41c9075202e464491e8e0b1c0e1cac223901a90a7104401594171b9201740478e03031e064401b80291ac612a40e58def1b72500c049883b20ea49ea015c00d006e01346f79403001a00dc0248d8f009636e40268def0056015c0478e0310a637cc6b38d791bd23d4c5158dfb00b645a46d14d6790a637cc00680370056015c0478e031b9237dc6b38e07249635a46c14d678ce6003401b8397071a359c25d82aa90a7003401b80491b1e012c6dc804d1bde00ac7018057011e017c5158de91af23724429866f1ace0a446ba4d798cea08fca064a2b945645e443c4d758cda45fa6b4c1231d91359e00980150c861adc395862b284e035c3754a2b8c8247e2482c1491581015e0428e031456015c254890500ae28ac70184a91c5e11bc725405780ae37fa4c6c1cb009600a202bcdf71456359c6eb8057009a35a40258049011e36e46f792971b1e) (ReplayFast.packedGroup 6 0xa1a934d26929e2305c1a98c06a4d334d41a98cf69a7f51e412e83b9073a00ac93486bf050e035c0e581e729b634fcaa48d429a7f41548768d3ea9b7536c03991e50435536e01586bf0b3e064412e82ab00de4f4401445199d3e1ff428c5255802a009c0a945198a322d1282ec529008600640a94f67aa3a2e5a28cce9f077252040c683db100e546415e948b16e61464aa48ed917ae2f6c5ea86ef20b93b6633d87148a3354645b982bd02260cfca8781a702fa536c76c85191ece3d6c14a8f7a9ecf146492a8bdb17aa1bbc7b3551996e62e5ca8c9538aab71c349e755498cea5522aacc6750d55545600b8214aa07174c1ea82bd067e543ca4fc77102b6527aa7ac6ed270953be3bc8c3aa9270ec4812545d888a130a74fce9f2a294dde33a82549d3f3a7c1ed9480a58f4d7c8adc6bd0c5542161ea85d322b64e1274fd51529023a7ca77908506ce0d84963867b29e94b1e0c6825d258a50d410d943d035a0074aaa92c70b461adc9bb4d43a846350a98bcc15180e305c3449316a10b4214a4052c7aa06444a842cbd929263a7ca779085031a09743e5945d20524b1ca1a807d1b91555e22d8e8aa9df53bca4055558772079c3738286a9e30f54a78553780de54daaa9c4bb0ab152461d89490aa1f0af419e54ef9d3e0974a874e9fa9de3a7c5d3541780e2505aa6ec3b129b93a7e2028e9eaaa3434c1ce4df3876216e46f9554fa8e637da3ecc9710fb1553602080a6aa97517c7db5481822606e274fcbd92926044ca4081b89ccb399474f811b1db95526a9886aaaa8f1cbc2615531877254c2a8dcd451bda08cc7004e639cca398c08b8e76a9035204a8c82bd2a3652048fe807d034e06a410c867b098d54fe3b28300a9032f64a40949383b60ee41d8949324760bfc3a2813f203a413c81254938b720ec41c88e0720721afca4954e58d3a18aaa40cb73022654fc5ec948103714956aa39255044e08a4a729547844e399414a8e7ea9030af419e818d02e605f40bc83b9057a522c19f8bd713c6277c5e5910312ee54845ed87cb263e0e74a4081e7223e0c04024864b0511551687686ab2a8719c43fb4ed99db239941138edaaa83434c899828aaa7f2dcc5cb9539168954f62219532aa7701c4a73553983ee54747ad5537877214a48fb80a703ca0bfca9ac391050954ce2ee84beaa63079c3228300aa5f19fc03c8218aa5b19c43cd535b87624094434935aaa57003c08855298d0e1c9aa93c4ef0b5554962e883d5214e05948ad552387a253caa90c3d32651547e173839caa3b0d4c5eb54db877201c4a6d80a6aa370d0433f821900f23edaa6dc1e529b5546610a938d00fa3edaa8bc071030d5456a778ba6aa27227c190551180820a12a87c10f0555543603b90d2a9e30974155905501b61bb4a78940eaa17079c6ff550980e201bc0d6550780e23c8c0088186aa0b01cc10d508584ba421440655038f9a512a800d0011c45540675c8e79022a3b7aa7fc861032953f622a8694a9f71f3431554f984aa0934a7bc0732261181e0398606a9eb043c89654f38dde50aca78d00127094d060bc9340a4f3190401f9278a9df0fb4a6f54c187ce5302982d30512e153b62e78e22a9d70f94813508587ca4212a74c17d0681539e0378fb6a9cb1cbc73d54e3801a0852a70d1810aa9537e08981bea9bb409480e9443827e510aa67c13f299d536e02182fea8b7179c1f4945aa9b30afc09882fea9af0e943ea54d58f2a1fdaa69c7010fed518ea318bd6a10b1c148424c1197ea40c46085145842645129b3c59f26ce00aaa68c6ed2945533e05f8192a6eb1dec9ba54cd8b8a12caa65c5dd2171532606d819ea98f1b3435e54c583b60a22a61c70f217953063878709289552fe3708288a75b4eb41d0888d293152f62228498a9771f949e794b984ca1af2a5bc7070d7952d62218498a967400c0719449a89216540d254b18fba40d49e7545d87ce1c3c156867f26b1347664890311a39516ea2e945b26b152be3ed8304a95b474c25854ab8b6e3fd2a54c5e30989529e05f94a58b6e0662a51c0db0989528622184c29cd30e241c88e68a93f456c88e4e6fa23a39bc0d154978bca1c14a4b549d8b3612d2a4dc1d30609526645a83f4a92f043c262549583a2513284ad385212a503aa49c0bf1be5524680488610b7237dc3eb80bf0d7e42aaa47c5990965523606d8fb6a9171f3c130839ca893400c44894491151522637680db1d5d50ae2e9942a862b0c5414c5487a05622f2a42c443093d520e362825904e952061dc839d05fe079488f545f8216517aa3fc0bf216551f62dc87d6a8f70adc454429386f60a4c18e523787a20692086c10d246d51e60c782bf204d51462dc83b128e6065a084c10928a151de3ca8340a8eb038c1e89312a66b4e3499a5473a09e4072a38c88f10c951be21093d48a0f141c181546d80fa08629cac3c5215e09649ca88b2a8d71d94181546997ae0d445cb546787220ab23dec7450f79519681e83f4a00b40141fa546386b22d12a30c3b907220b9c142545f820a00a2a2ed12f12aa01e46e4545b8d32255403e81aca8b302fc6fb545787220e0c1cb853ca8ab2f2c0b28b2ea8a70e441c18300a8a3040c014544f85821d0a552c3010606013c0f74aa395462a94315544d857e00a2a25c3b9204e4114160862aa6e74dcc42f5449852e))) (q (ReplayFast.packedGroup 6 0x567c8688feaa9772ffc0fd83d90fb61f74aa4839107761f2482285e5206a52eaaa4cbff0fba1d7c3ac83bb0f9207eca8ed045021e179481a956b0a793ad608981b90a322ffcab981fb07b20eecaa4811316ba031475a951d009251c2ad1c023002a0362a5dc3bb0fca1d7c3ac9565055a0824a5d556baaca55aaad0c5d307aa068aacfc3bb0ec2170c3f2502b87aa40aaa07c3d5281d56762e084b4ab37011c2585599aada011417f559797ae2f042b78bb4ab2b40f48355469a8d22e9a86ed16721b9564e38284c4a8834d641978dc8856b0ad4313861d0f310ad615a87990c4a5104a1742b58c3619dc15a8028ab2356145fa558f8bce043cac6c71309894c563a29314ab17110ca70c5dd29c1562637680db055d4e2e9c582aeab0f187c30b879ea0ff108483f536182f24d82ac2c64b0dd507a60f48304a02b40543f755678fe6559aac1c263017956060e781cd055955fe2cc84c4aafb193c702557b84224d8403b82aeaaf320bc3915577a2aa1f4aabac5df0fed55ce7b38b44aae33de479782711d694c0e9c283d50ba64c0aab7c2311ce155b617f943d03dd55ae10482aea37f1f3c8df5567853e0cfa5ffcbff17b1559638587110c552ffeab2956717fd55a60988302aacf4a5c5ea556583f6525ca40556389c615fcab0c5c10842147aaafc6430d56557630b86eaaab73ffca7a87c7079a400c7ff940f062e036c4548257056155560bc8173005155261c89543821e3fac95f807d05550c5e1e785d3223a0c5c0d1542f8f9a50baa9cc04900960c1295fd2bf056154768a580d9002e098c9e992bf85563ade33d821a9ccb02ec95f4e639b92154426141159cc6399408a81191d6d54666bd858aa82f505c05454f390c24ed20fdc113221607eaa3bc3e902fa51da47fc8ff0a6953a627585aaa9cf3fdca6dc3a107e9531e181943d296743643b2549b83960744180547ba0925482a38d43d259e0bfa737c5d307aa400c7ff8e6ea87b0bfc3298302a8570f8419f541b80fe061a9d0c4c50df2506a9a0c3e126814bee35f84b29acf0af497d4d1d8c5e359a5fac3010c9e2a92445c24d04aa01cc84642778b8a09da0fdc1fb29bd09de36e87e483f707ec1dd827716e61ff45ff83ad018a09644458d1d056e0af45fa88a90b224ed4432888f26da1afc9b9c5c50fc9476e7b98f7b0e3a3dda679cfff22390c561e98891062932de35f90b2904b0f241fa41fb822606fc5ec8b73196e0ecc13b8bff018a096467982bd1a3907e60fd81f9104932de8ed8bd891170eb442f888b032632dc1394d1d875a0c0418181d3027e34728edcb73076609dc3e283b117fe031412c92a110be2194447827303a60c0415b82bd115220045fa5013829a517a698c14d0605348e12c827299e7096406283ad0f8a4a8442f8865111e09cc4a381d319e60c041e5947a9a3b51c40c94cb7827e526a65ac06f014d32be026914a994317840d6427784ee537a634c5e70e024d6491084be9823408480e427784ee1ff46084c1b857a53a213bcc1104ee1d8428c8b7318362d744038c68992f1bbc1e990131c4531a612c8bc117b62f5481883d30dde4dca60dc51901b62d744038bc117b62f5c5ea903110be3ffc79194ed172e38f45e54c178b8212b260ac6870e5130465ff874528e62f62603c67d0f352ffe28c8b5c97eb0f2c1e98cf684ef2fd45ff82590ec21464a1e8807180e0af41eb82771836304460a885f0dde3ffc44882990fd607d49d0427781c609641d680c5182e34c469185b720623fcc42f88651122223c14d871b04ed305ea15886d10c2548c68e4c07a87a31a460b8c1b18223054603885f1ffe3c8a634c259075a31a442f90311a3a548c6914c69a00652cca158cf697ff2fd43b08caf0ffa40c442f8fff200632d45ff8cb70ba60f540d1815b223a1dc43bd8ca1057a476a5fac51917ea31a44038c912a461ff464b54a5906225f2a39d473254151c6a388272a8c708bc7b147d990d21f62a1ec3d107a6306aa0dc4c50dfa18ac9f393758ca212b237bc6f7298d4cb62f39034a62f19bcaa151318efa137c40ec5d110393ebe383955a9d3f0e8ca524cf599ea3ce49968e7a9a6b13ac2ae4cf59a6a08ac1188f20954f06a40bc817328352a8e03780730555291e1c882e9050d284ea318ba68a33537c74f83b90a32076c509825d0dd20a1a509c3b91d3e14641b381db100e1f2408993170ffa33d415e923b05fe4c8c3b087590ebe1f743ed8397039e098414491b12a1e0d04106862b15461e645238aa7206a0f4c2f094f3142533d674f86e91d3e1f241dc81130a324c5c1b392b5208a1ff40ed88071c0e37fc14482ff29161d843ac875f0092054c01380190c564dd476c91310cea50f46508cf719e633d43778f7b1f5e1eb47d2543d97aa2dcc5ed8bd70ef61bbc7d75375849a092c34f80a8a62f0f6c0dc4f2387964dd228cc4050a3134fe79194e7014d34d673582251cd9146674f87c90226146495a9029168a3a7c1dc851907b21ff4403825d0f9234fc0e882c11a6a520498b82a70cf6086c00e807d2aaa06b406e859929b60a1a98bc3b907b21f24a3c825d225a50f430d9316a9b70b041dc81e705d203743f24d3584ba0aac0878d34a62f04240f2926981ae0a1269ac25d20aa49a4a6d931729e234d49a48d30aa230ee40f29510a9b70ee4876924f03ce) (q (ReplayFast.packedGroup 6 0xbf428f566588421282007c00f001a04427a4cf4915a1140e2868502acc74f9c009914aa84f0ee4a13566191e613eab29c4e90f16155aa56d4ad0e65591e38096470bc6594c262565f90c2066253ed65f0ae215b453e565f950a15ac547565d81fe06eab2dc1cd049559667e88fdd08d23a4a99ac5e3266a13541f187f6a5fb0ee497e43459f363e3c7b08f831cf23ae41158344acaf03fc94955f987c61e34afc565381fe17a440081ba815701d402280aaa77b17349de81a285db594c2b3856d177d0b9617682e49e8f1f2c15e8f46acab2cfc2b88b48aca72f3c2b08bc4aca30e441c18306ac9f593c7ad8f63046639b2b27d64f1cf608a4738564f8456089c7bb564d8e6612c435391d2ac97114c30c84ee9097212c91145498a92488ab24c07700f2543ab23c8012c8b17a40df56438b62535aa26d045289a0e72b20d02107ed45cea8e953922e6192c3228732ac7f18643068764aa7f072c0e8953eac7b2ccc2b68b2aa60b0e9498294d6aa7f189c30a953eac7737ec1d2903aac733e6c73c84691f1158de80196359166536ab19c3d127f158c638085e300de457c014562f96c2159c5ad562da2da2f3c2b28bb8ac570c0c39b946aa65f069ca2f82bf265d51aea1e946aac5322c42fa562795a20d4456156258b9214d2a0cc0172831588e06a90b2ac4313142d584e52ac955e6abc897aac3f3b149bc9159096157fe1098711055d44f6876866f227951f61d88861201237dca3e80bf2bfd0b863a782e0ac3b081408082aaac3741243eb4325873a0c941555455a8aa2e5ab02c64320b134863298766999333246908cd699931d346645403ac0a500c315552b80de54ac0545619865e0da2ae3c01f00320442a01c0570046044298cc4bb092d4b960e880250036060c1a342c985920e7239fc73f05910c7e1e6831e86f70ea42db92e484e707dc1a994032631066e1bd827303354ce61d49338ab730f7cadc4c9198ba07546484cc98e963322135c3a704d60b6416695c6ac1b1b14b06506b87da41ac5c2561782fa3faab0ac3a50fad584e27485aaa1e319f487856118bca43649454cf7879a0f5467b560f84b20e9c41b560d8e9a1f4a445c60d0c9e222aa4fc3df040a0f542e990ef293e0cfa16ad0090fa6223441b82d504e90c7615c83c32b5a4f8c18e526983ba49a2b05c3bd07395826328876aac0f077c12654e58d465392170c3a905c256bab02c02100360442b01c3e30bc657f438387f6ac0313943cf4d218e9e3482affc6bf05114b9e1e592e6abfb178c315931f0e1a1fdaafdc74109d60b22ab5c3bd0dd255ac82055b787b20ed4adb55f9858a0cfaafbc20507be415280ac3c9202957d6276874286370ae418d55e3abc61fba18dc34b063557ce3e682c7073942568018fff212957c61c99120abdf1bb43f455ed873e5762af5c3a307e957a643095aeabcf56bc82791bcabc70ec4af155e58e922492af1c97712fe22f681288bcabc3072c0e6824c85c3052417055df83ba035c14455dd831a1f242f285c50b5640d482086e909ce141483480d7019e5554aa555db85860d02aecc3c92baf0d541f955d591663ffc99453398ef64ce29c1c3c3079233da835d06b174d1c8e35f8722a6730f3c1a782b90ba6447461d938312f2036c12b889f26720aaaae9c7370f3557466bd93c8ab9f095c0fa82aaa9ab0f8ca6a493f8ce618aa167c5c50dba12ca139c2d7059e24fc139437b874e0deaae6c2d304e5572e1028e0b055e559e1c89566a73b0f7c10283652b9621cc4be911d270a1dc4376939cab970d941ea85d3281e068c06d815b28cf572c70541a18342056c9d190ef0fe6519aae5c39121dd41ae1aa8bd6a04b0ec48124cb7817e32da732c3c320d50a861508e6486f7217c43288a9111e0dec1668272ab9308148cd93a3034e382a894c3cf0f0a44a485355c7915e25c43e955c584220aaaae1c33105555706161839cab7f097482182872b7b012c0f8c64903e156ee1188f76ab73400c7ff8e6f07224252adbc25d209a25dc4369094ab6b192414455b38e361f5aad8c6bf096150d633a9434ab5f0ea42db8149032d415e2dc814920ad56b61e183f2a09b0ec42dc88612012413284ac3d521294b4e1e692d2ab571d34a39533f8e9651ca826cdf7209a1f5a97fc5b925fe4cfaaa1c25d07ca550a99bc861032d3bae0298eeaa04b2184804902505b6407218fc1650ba20c7c99b81a2a5974b2c09b8feaab5319143b355a7817e12c2170d06305c155ce0088019014d1f662dc83b10fb237daab5c28b050e5526025910caa3b012c02482fe99e733cc4595351874209d2843c3e5210d3ad6384935097ff1a9c12a45199ffe4d720fdd4df080a2ffc3fe81fa856b00340a941fb83f62ffc28c82b51d6949561dd8bf50fc94516868956c856b0af408981b926c20eec1ec92b5237e1f2482292552a3a45148778205034e05f40b982b5067d54761dd8015279e52ee181804f0601495615e82132a1e0cfc0d38677055d45161dd82bd2ada45145fa9548a28b0af41dd87c90ec21d643af925521a2451429e4eb59d6a2ffc08992b503f60f640dc94bb2a3a0e44160956b0fc255caad2c043049555ce3e4810f0bca0aac15890350dc60372ab5c3bb26e55476a5d8bff03f60f641dd87c906060c0402781e32a921f847f585e52a3a434427285aaaa93) (ReplayFast.packedGroup 6 0x44bc5704aa5868a2a9415e941a86b706ac1ad872d1d555b2e1dd87e49c4f389c2f956c9a662245ab63c5cb26b92b767c78f9b1cf23b7c23d811915b95b161c4837f06015b0e999821907c205e47db54b185824a2a809d07b1c7a42e21add699031a06acb2385e906b6596cb5c872f0e0a1bf437c825304aa4acc0f090130766201c1ed8fb7225e01f4868908d057a38f4a35858505da50bc79595011f522b42809c5e5031a20447ca94b1145a166c89184110102444c077912f289d28b61dd901286b75a642f281ab0bd25ae43978a2d07660f6c7db835b14fb4624260435b8e0a17941658a7d098247f4910964f2caa0d6ab08c05d20590d6e7ba8e791ec23ea41ad8fa094fb128424f8ec50886111ca6c93dd030e0af48a24a2dad721be437e872f2d3217940c696470bd220447ca83bb0b8a1f9451694b10abe584453e4a2d8bd220441dd8f95031a40d43f2875f0eb252c488981cf2c9e359c51656118bd2591c40883bb2d721cbc0c684a10402171413b84b326ea5844212802101b15ae62f281ab09895a1e1dd86f90dfa171413b94fb26ea5a1c901528d804a13ba809d4b10fc932962e583c9219106ae2f481ab03712b861609120835706ac3968ca515c20ee4b4d85c1182e4f442179012994b06acb23872d0e5e1c1437e86f915c25914403840524f6150425e84bb0bd20ffc0dc964f24f60ee4b4d85e9034e32942c5928c994b543c2d985e9093e126cb60855f0b0a103c21282c109d2552c2ae813d0ee204fc65256b1826a054ab4dc1cb2d712b86b5881ab0e5a2b82214c49f0936144c288840f085252541814a2d945e28b4514969b14655ac62f481b92c8a201cb4c83b32a7e0ffc0d582a10df21bf425d872f0e5a06340d3942f2d825ac412a85e90b161504b27928dacaa4a32b60c49b081e108c31556a399ea0b947008d452ceb08ac6e5566397da2fa49e68bf0a65f104460f4d3180f25a8a60fc5a3097d2b862e084b3182e10bc8a541ab8bd206ac0dc4adba92a34c21a2c011057e0534ab641ab95c2157c2f49647068a59d40d381ab0216043c2f2818d2d32457c399932f0d7e5a8cb27950f0dc21b7436684bf10224ff46ba83b3285e16cc56d96630b12307c6bd844b1c2e393472993e70f5a28bab31c6e1219e1114b314ae18bca457cb3a81a70356042c082810f2d320d14b2385e90e664cbcb51964f2a1e170437086dd102259941d9965515c252548a5956d17ea14742574ae18b6624443a28ae0a65f596c9978254aceb5a641a287312ce95a9615e908caceb17948af8c172cea10bcb2d9012a65f0784809d013265d59f6b3e8ac6acd7139c94e5531858259aaa56c4751f91359e0c68d66a2e71b7cacf484b82a60c121a2c345109617a4b22880707fe10140dc887b0772179408781050216069c8af84bf22e6076c351824b2d4a41ea8b9c87b0ce61b841dc94ad0d5e45cca4a95308c4b104c312861b0f36154ab5fc04d24055af605f96bb87460662b5ad6b51f9e11747eb56b9839e0a1ab5bc45b1d195ad623484751f895ace1d28824ad634ac4a1b84b0ad5f4ac425856ad8aca2b2ab55c6bf00555aa634093e6983f132c6288def183d5a9e25994ad0d655a8e9c684d524b958e61ea93f8a51b3dd478b964f1ec258e49468f88868b5a6442585e9256a06fc0dc83b3100e0ffc2f2810f0216069ca9f915f2d460d1425f96a70e621b3412993fd0d0250bc9f356a78e6612c434e86a325625a94846824aad4b0af4a878341047641e41804345ad3217a40df83b3100e5a8c0dc810f0bca0ffc95a884b0b1612fc8fe94ad068a1cc4b279654ad4745cc8a54345897e47f48af953f0e2e52b439886d90d9a4ff4a1793e70eca19642258bf5296612941a256a19ee639dc1138f5ead3f1a74846569d8c8a1924180569b8b5e4f32b4cc4052c8938ae32392029097591c2f4884b0d4e38ac0ed873304aa1b7c1b38810ad2f20cca6d5695974615845d25693978e15845e85691a0da1f52715c84b0d4e17a4715849f2d1f54f42c24e2b90961a9c39986bf005610442228e2b07660d9cb2d82530d9a4f9cb46942f053a4ff2b46c3d707b241ea715c5e92c8e212c35387330dba2042652d68d0b9638ac2f883d3079e24648818ca4ad1b2f9c5e4935b17c95a2e61a963317e1291e1dc8a469097212c2f4924903715a262028810ad0f004c00a8ae387764f3c3f24ae1ad0e2b6e5708ae3279a2b6ab43d6870b9617c448c9009278a4074613568798ca51cc61454c7a966531ab42c5cb1c55549e18787ad188553ee2e284aca9670afca934953a9660c1a425c443088a01ec25c84110bd206fc0dc92b50766201c20283ff020a069c8c482ed2a7e212c39984a127ba1294a4a887b27ce43645fa484b821e47f4a9f9189020a111403d841108aa1cc435091d32d0e5254aa5884b0b3a5134258914b04d209e4b42484baa7e12e420894c7026a212c4a994faad0f45cca565527872a0b04a9356859ec23cdc7c18e790446075ab41c3d5079a2e7aa54c701295159ee8978552a7ff053c0f093ff2cf509460e581cd04a15a061c48306acff0eb45b1565b8396596ab3ec57115a159ee0a7967983c20152b3bc0d3005159d660b91d3097d4a7615f929cace70f1c1fa5671a11e0abab37c763060159b6012862aacd71d6c890566980f24cd2b33cec50a42))))) (q (q (q (ReplayFast.packedGroup 6 0x30b2516c5cb2d9217c2425c5452961141e75881ba8867157c24f9654810706ac1d980570e5e1cb42f483ff010610cc07d84bb0542048c01b9439093d10ce04183ff035606bc1d980570e0a1cbc39686ed2c8e17a40948f2b0866104425b91fd088e110cb2785b30a0e12840268ec5109652542108423094e0c04a9f928b1a764362425c01f00420644a17928b285219444254507982617a42af91890be20d1448b818320063ffca8785072cc510ce24f849b08425b52041c3ff035606bc1d980570e0a1cbc37696470866020c06d85412c9e59542d98bf12d162b6c2f882bd2a0624648818bee886747f4b2784332caa16cc5f896db1699020e02b8705035604a479583ff035e0ecc3969123019a034c26093d10b4616942ee839d289a0af4999818501051b365de856517a510ce85892212a1d015e02b81ab0bd206ec214c5e501fe131205cd6471021015e516841108661afc01587310356015c08081af100e0ecc05c964707fe1b349fe942f27fe10a422296652a7e4f9a214d64f04a616cc06d83b32caa10a494e93bea7ff10440e696a8a53b42c42a8950ea2b73a1c2368e98945b06ac60f84330d7e00ac02b80f501f6040440383b302460ffc82286cd108e4ff4207942f289a4f9c028842f00a658fc182442984a6036cb168f750852543c56d44338356015c8ad843302465932219c1ab0e66456c33980570972104407d83b302461cccb538037096612c4b2d86a30b3616742e08433145a4ac417f521d8ae248728adc1ab00ae1acc768c12309651b5e180920f05fd10a690c813100220afcab64057876602e40d584c32d5a04a41ff84290d7e1cc401580cd01a61b3436c84a91d5e015c25090b9055e3b42214c1ab02520ecc26187330ce61044403957f08521a8c8ad86a7017e131475785c72c5a16cc2f8891910c20664881967e8a1b0ebc3ea44298e66474c25640b98bd206ac05c86d727fe5974398825503c2094c12886bf005603d407d83b3085210448c494950052139c0a68123253a0c0c811850d095d4ffe9ff81ab2cae02e29ffc6d70d7e00ac39881ab017203d407d810101fe036c2af96470bd20ecc21491fd2c9e0ffc9df82bd21622fd42a1867d24214efe2d98adb97e25a2cb3183d5277d10a6214968f0b1510a660f8429128b35ec2c446d7ac8e17a436b88112b3e5b5a36bc1ab0e6602e407a80fb0bd20ecc36b869d2cb61a9c351858b0b121774271915f22b612fc8b4929d005254749ff46d7835602e409196a68173130c05c84891d5e46aa174ceab037502e60d587330986104409496ad06ba591c2f491892936094412992b304aa020434081e1017220441dd87db0dae0b04a2781bb0606150c4a280ee81731afc01583b307fe0ba405c8adb005102e605c93d32d4a0e72a4dc1ab098617a48c48733082204a4abf964728125b7c40883bb0fb60d1492a949b2d8a54e415e81bb1d5e506caa556df8356130c2f491890e661afc015841102525ab41d983ff068a411406680d31af600a42238588adbb0eb40cc444f87765a6c37c86fd089d2fc62e585cd17e15b6eb3185f121824e12283d385188e4b4c62d444fa79e141a02bc411289a50bc2278056adb349140cc56d78dba53ec2e284b30e665b5cb5fc6472d7d5b5e399848f09121acc2564c138b9617342e48c12adab462492c8584a8731be437e9439285e46242c5953f2d815b4e2d184c0835706ac79656d18a26305aa1cc7050b82305ca1c93d10a2210b4a17949b25155b3e4308df7017e0ee4145839122053ff68818df707223ff2947d0b9098548de071923685d31d6c174928f0c555b0eb2d86aead73591c2f488112caa45cc22182ecad5b168c26254c78bba1552a58c07f08a54f7600b800d01b14a36340862aa2b707445164dffa85e4a2a56ecbe50ae22ef253eceaf08a528b61c882c122b50d6eb568ac6840316ac5168759251906ae0d596470bd20d6c1008add14fa45ccb684add84025ae439685e5035629f42608483182d29f62f481ab0402179453e450787725a6c6ff830303ce52c2100d6b90e5e141c0d587050dfa0d6c93d96c32c9e0804b2a8adc8a0f0804b5c835b0e5a591c2f48405102245ccb434201ad720d6c1dc872d2d361cbc2f2818d0bd21284100910b27ba109c94587cd05821d6c28353ddad721cbc2f4964703560d6c39686fd0df2128424f910b0e0a49ecb61964f08860ee42f2818d2d9e201c1ed8fb727ba0bb455d90d12a02129ca6356cf87725a6c7ca88110b8a28b27c2cf8508ba3e2a7bacf9b1cf208cc7ba52c78c5609849634503ad6a140ab5bc5cb07922a961d190c88a073a1cb5b8e9886b706acb2385e906b6140c55296cf0e5a567cb68c5e510220f6c7db85890a8a1302b67c1ab154a140c2f4964507b63edc2c4854509855b3673d8e7308b639d2570c60d08a52a960d585e506b6140c55296470bd220441ed84052d721cbc38284c11f6e063403f9013250e094cb2796551bfa35ea552c6dd2b3d140e1ad81ab0bd217940df83b307b61014570857f098a130437c86fd0e0a1cbc7db85e5031a1044b668aa50eb61454281928b072a072c17f56cd9f6e1844959923f068a5b0c858941a95c317941ed8fb7080a0ecc262872f0e0a1bf437c84a1093e08042138443154a1d6c94f928b222642c4012941a954b2a94b2d82530c56) (q (ReplayFast.packedGroup 6 0x1574958918709e2144c1748e211bce36d46ce91a91cc10ba61c3839506061a5c1c7833d0e92373c6d38e151b26387c09687a505d11d2634b87491b4237546c68de5062214cc16d8cba8e931eb418787491b6236246d5863105b61cd44a791b88e931eb4765888312161d242998e41235236523a4c30f0f9245846778cbb0f121d246cd4ced8b46169c2ae8395071e0cf4b6b8e3b1c2a37546d58e452cae0c342988cec9aef365c0038455008a168c2d380751aee155c94392172d5935de6cb8247000e090c11c8075082211540228399072a169c0e591f50152049405e8029025604f47a78df1080e11b46d68dd91c2e35dc6c380671d96071401c80b51e493d3e32a8f4e9b2f001c22a824304720e3c1ca80711b2e488419f96a90a8a416c94396acad935b24716846d1c915b2623884771c515aa66fe8007048e11dc6fc56578f561edc7104d97848e001c1218239043e5b5422a96c91ca24ac42a385131b2d3946728846108da3892728ce3708b638a26cbc69708aa4ac48c384f11bea118472996a91c2e595c6ec8d971ca20c3c3d6873523e60b6c4a756c9ad925b56b6a96d788ca118472456d59c7611dc71b56c988aa46aab54c6311ca15a5e0379216848f091c7004007848e3804b6482430472087c00356579bb201ac71b523d824a25828c8c7ad0f563862003d017071e0e546e58ded0cc23b2c6d2923d125e41d4b2b833f1c220c3c04b91b900c637d46c2800720b7122c2a2905a800f37b470887ad1bfa001c6f8848719c5001e000804523aa001c8c88d9109e2383417e9134acaf405c6f6923d125e41d487087cf0736168c2ce81cb2cae37f47e08df5082219f487896a50c9e194c6f88e052d2e3832b2bd0e124ce3f046fa523d9d9636943e581cb2d52384491e8dfd24ce151c6fa96570f395b261218239048e087c3e481cb118224b47008dcb1bda198494c8e0d0ca65aa4708923d1bfa461c6f890790c6613c420e8515007a364291ec661253238343e7923d0f6e37c4302892b0cee5b1670496b98e3a37e2b54c661253238343d686050d2a18cc6f896a5230e37f46fc91f12d4f1c746fa86791c115a963e787cd0396103c32a862aad2f18dc27984168d2f197c3308dd489b718e434b84daad1f18cc22d9152ad1719bc33d824ead0f198434a444180d214cc22046ad8cde1cbc356567f8b8212ba429c66110a5570e1c895c2a7eb0f242d893f4a1871bbc8614de1899e038c6f05665878e17348645663875e1b1410054c18f9653026f0c5cd0b623782b2fc3b52099552645a88bb1d67218480488b102b3056480e494b86a256b2304c2f52a9115de759852f0c1215dc3aa894b12055976038921aacaf0c2c8dc564d8616405c8dc51198cda446277cc2dd1df13fc6a328ff0abeb158472153978792173c9cb96b299a740f4a494c919922334aaf9c5bb0a3d575e73995b188b239d2abfc861292555a62ea931caa732f0c5ea856b176d542e09384b09c4f0f3c2e58e26aa07170428f42b580320ad2a7fc0d5051152e6a7f8918a01f16ec2be900e851b0ee40ed828ca93702fcad854398d120d4c3e053f5874a3b24b4289191246402441993bfa9ae1ea41f9495b92b6535a734c2c12aca39a29ddc3a50d8a4cf4a6d47258e4a20bc48e4949ad2e25229d7d62911754e2686085f4a6471c342f184bea5671b4435e529d8dc61d743f2517387aa4ca2895c39f2bad41f63e382592256388a7c2c5c90ace17c2758c3a9032d38e603c93f494fb29f42614e0387a65a126ffcf8508ea11a47bf4d3b86ca5722191c05f064518fe01d863e97e3041cac14adb858e57d2526c70b29710df61cb802b0d7e0e14145422b84560df2502c3d51c7123c6ac08e0290bb17749d745f98ba64eea283c5cf11e112f61dc9322886701dc2fc42e980d62172100c5b120f906ae03f938880af06ac21980ff0bca015c39784c480af015c2f481ab086603fc100872d05d1080602b85e92c8e20440d5843301fe17940c682010e65113e1d196d8886717a40dd8057880a015a128c18f2be5015e25e872d0356015c2f48433100e45cc28380d104a2007400c8153089d0946219880700ae12f4397927b0dfa1c1410c964f04a2157cb2a96b9093d094602b84bd0e5e1c1493d86fd0432593c21988070b661bb4b238251169910ceb2385e91022015c0d584bd0e5e1cb437c86fd0e0a591c06a81af24f60ee4b4d86ed02520a2414580db01f612ec2a083ff03ca079cb2785b308660e441dc8a05277e18ac526911e8a0f597409444bd8356015c25e85070e622b6c09194c495b706ac25e81230a0e1cc4b534a4da162543c39b95688a0f21ec02b44bd8356015c06a812881071914a8540578106201c0d585e92cba020c40380570bd206ec0c685e50403141c396959f07761f2437c86fd2d0e171413b84430401094656d8a2c8107015c397808304a64acc12882a1035603fc2f481bb0d320af425e84bb035603ec07f80db0df21c1439786ed2c8e0ecc1eb8123006e0e74a1785a72226103c2d9849b140a157cb16908b0aa528165028a4d2c662892502ca2d07aa0f4c502425180ae06ac09480830e5e09540f092b304a60944b2385e917e22042616d65f12312fc63828f2b0e5a0ecc1ff8bf1082246846ff4bf1a24613049e885a51bfd020e2f496470106204256dc3c907a6) (ReplayFast.packedGroup 6 0x19fc158855d00fa42a40bb82149b3701bc7544d9780ea363624580ac9b131ec43db8e1e9b0f0484aa64d7787a616c4b424d7580ca255a6b4c66f183d35963978c1e9ac3444c60f4d599ade50247024d559b9608a46f64d518f9a1f2c33f832d0f3535363d28e0c9a93013c9554ca7844e446a4a7c455129e4ac452fc0070b3a297a4a7c0070b3a253c52fc4af281212b24a7cd4914be329c4a791b51aa1352652f8455000e0e1c2ce87c90f960e542d386b11a9256f46a68d550a460c0c30196889aab329c4a785111aa337d46a88d5508be35626a8c46308ce39226a6ca5f000e11543588d49281216742564d49800e16746a48ec5095d35261cc83870dc20a2a52fcd49194e253c52f8d5c9a93253c6538d41a20235542348e36994f329c03785a3129e1302690ce511c62115c7264ca788aa001c8654ca39946329c71d84571c91329e23584591c6d328e7128e2908be38b24a7c455129e35144b4c00722e1253e54383239c020bce0e58649127d025e90493f12171001e0038097047625a419186812d4a328c179894f1ab90bce23a82f299473534718847b1c5125a66fc8ca7012e08ec10f81cb12d2328c191868114c65a943168e010e3e1a4c49790751a4237c2191c3231be9348601990da994755f41918097039637d4531c7cf0f9a104494649698646025c11d87cf0f9a072c32c96a512d2298c71f8e5d0822193c3154a638cb25a944b4865d06461f3c1cd85a30b3a072c6fa8e111c0a104432790f092d316743d6c6bf09590c8e0038d45012e08ec7008097043e1f3c3e6865f08d20c8c20786552d4a444c33f896919464a6469087b70f5a396c5318e609a435b143024cef8e3a38224b4c097046e37b2191c3231be2383402f821f0f9a1f243298441107641d43b284f115191e8e3e687cb0cfe0cec3d1432388d2197c02f8097046e087c1918dd31c250c8e10f8097046e11a432f805f0646465c4b44ced8f9a1f2c67649698cbe4a2494c871712d133b633f8798812f025c6e542458f9a1f2c1224c078f9a1f2c6034097800e025c6a24a979aaa11dc6ac42f388da3552122c67d0a861e6204bc24505e6025c234805d21e52a3631984752385025e1799017125a09143308097043e2a3454b8cbbad4a32ec3188e0c997737e423d96a70d252a5e179887f20ea091454b847b08ea38a254bcdf100665072179c24505e62a1e23d8df885e7087c04b824505e6198402e91f306161f343e58df10c662a347068a970d2a35a43d88e111bfa1e6c6ba8a871be92a5e0198b09125d2a363e687c915190bce1228097043e1f3c3e6839b0b4616743e481cb081e1954179893921e238446b48e0d151b0bd4690493985e65a9402e8df5150e38348c78938950f18c46b48e110cee38248308df8927319543e687c905ea1db428e85111b223a8c6fe42f3ad4a017449690e105e6382433c89571be90bce6fc871d126a2104497893900ba0bcc8a78269151a02440168a86951b453c134811b150f35bc6db8e050c5e47b2179c2f324723642537c83921c24464295879c94d310147ca4a5f9c7e118c7264245812e0914700494f88de3932123c52b23bd025e0038253012e168c1c783950b4e072c324893f048e1a74338833f14de1f243e5880d101e06cc0c242478396192449f8ca71bda025c00387cf0f9a5a943158df5048e117465d8e11072a0e3c19f821f0f9629a44a786a7151a2a1c3bd8a5e929f1f2c4a78a9715661ebc3a48dda952f168c2d387850ef629bc54b494f872a0e3c19f85a30f96169c4a78a6f8e92154a534c30f14de29a43bc826e9977091c22e87cd0f961e642a38499139509be8c59118848f087c3e687cb1ba219b465d8e330f321e6c29585470616091c8dc919f04dd32ee6e8866d043e0e3c1ca877122360c3c19f888511aa1f2c537805f14d21de421f84631c51329e0038d44927f1f3c3e68411127d328e234805f2451327e20890f094ff00b40178d6494c719543e687c90a2525ce339825292d31d2470c45138a221d92220c4752309025e1ca838f067a001c10f85a30b4e094c12185130cb21a7433786730aba025c6b08e211bce36d472289690e92396a04bce67071e0e5419e8ded1bea0e641c782ad0f96025c6d08de3062214cc34b8cf10dde33aa04bc097110a23542208da48d2f328c64f8779194d144e0e58395071e0cf400382530c92090c3e787cd2d4a18ac12986970b46169c208855d072a0e3c19e89730a26298c53f8d611c8a11747194a7f8f96253c18783191b4d298e6a08dd508ba37424b9c6a70e91253e5378a630ef229a23a4c7c90f96180c406469788220e541c7833d043e1d246a48dcf1b4e386470a86971c251d262d185a7082215743a48da11baa376c6f3852d0622298a3a4c411048e168c2d3855d0e9236d46d791f11b551d2620887cb061a29bc5318a690ef235847228e331cb61a5e01989728a27168c2d384110aba0e541c7833d0f96297c53f8a8d05d31e147108de7061a36d2123c2471ab238ec22e8e2c848f091c6a684671c49091e22c84731aa1090e3e687cb2a59001e10f82390486001c1238d9705d2144c34b867d2d4a5b2234bd6d50a2711549338e512562499c72885130d2e0e541c7833d0f961e742958dcb1bda36448b08da485d3365c123800708aa090c11c821f1aee33b472885a30b4e))) (q (ReplayFast.packedGroup 6 0x274c09295469ac3103c7c14cbb88e632ea6a4cd712925342e15e83b926a5274e00e8015015126860e381c9106d1f661e88de08c4b1f644f180278c06009c3008d491342189468589d29a93392472385d7206926864e589a10b0635824f8c1510a4926864f187d98c4a009c4d085f50abe342c3ec89d29343103c3144625804e103c7c04027804e272a2ccc4110bca03fc2604027804e103c3124027923227c4013855f0b7210446a4859913c617c42e685cb134227fc92484c10e0203fc4f484cf130d26564ca85f0804f27c40134a2587920fca013c02713c527c62de8d48931717ec3009034804f103c0138d7d0c532464312c861201237dca4d940a804f103c20884990b8e17342e58995131618943148411004e00540119631098118969f284110c4a05f4512498b8b8e10444ca85cd081e125c24c861b0c2627c44c580a50d55262e20893e51316069c26049f1899e27a24cac5cb0b9217342e3841114222a8425f84c10e0203fc54984cf1329276e4f8856713b535f62dc85f10fb2274c2b689f09ae3413ca054d6b8e0212fa6b0c40f082616ec6b085211ad31d1409f94509ac3103c20995f29ab31f2c2ec90349a93103c9e884af0d7e347605f8df29a1713cc27a94508fb3103c20985c10a3e305c25787450d7e02fc3ec4cbb8822103c23c84671f852b7e27c841e94ff3e842998f1694df11ec31980330836442452f4171a52a11b40b84327864e496a534c0732435297e02c811908f602424b4c6350d25253e6ff96cc92730ebc36285b10fad230e32587db2291220622b88c323f111262248c5f1a5e1a2c6864449889231743438c4a88931a243468d0a864719f449542f380a6001c8d092c8800f001c6fc422983f62b7a055c7b31b123962003ca5f000e014c2d182f30156124496b80ac8157297cb5280ab0cfa19dc60f40b1a8f6502a055c0b10646297cb528007129e168c2d380ab0452182462b8c4f0892154a304d1912cae396a114ca5f064602c4b5282291aaa1a0460f4511876240eca05422981620c8c52f96a5129e19e433d82291bf902ae52f96a50a2202ac70445118cf21a0a058c60905e6297c32a80070b3a169c05885108157220437682f3000e297c24380ab024a5ab2440c6ed183d18261798a5f0caa103c3e787cd0ab6358430446839bea38442968dfc8c13297c32a82f30ab6307c52f865505e643d46fe8a5f0caa0bcc2ad96a50cee0c8c003894f0c1222046c88d490451182652f865505e6156cb5286770646001c77582cb129e1a0c304488194be1954179855b0646253c27b8e0d0d0702c4114cdf51bda372c1148e108c13383431887b11bea372c708806b0e6a46bc85f875486470bcc52f832309263802191ca5f05e60c8c00380530b462204056432394be121c4b442f38d060c8c3418df50396297c32a8a631b96297cb52867919de001c7758d450396195453186851a3a35ac2d1840f0b3a1f3c1cd90f112720bd434182f30cb2253c02e86090122210449a8cba927335143418a5f2d4a24e43408df492731a0c49c8323864637d249cc6831bea297cb528655081e253c3e7839b0b4616740e590f10cf233bc6f68dcb00ba40b47084683886a1f3c52f840f0f9a19546b08682908b180c53446839a8a35ac341894f1b961c5c3e487cb23de17a4406468385e6297cb5280070d0624e47028e01281219bc6b788451c1124e621a8d691ab91a0e49c8d450d0a10d452f96a50d060bcc0038eeb129e1f2c02f8d1d14fe29bc6b58091005a35626b5c2f3000e046c6ac4a6f907259345374a7f85e6001c6ef8de3281245ac6b549399a8a372c0038a5f1dd61a1468e805f2d4a19dc21a894f1c2240b449c8dec8c131a1452f8655129e001c017860928123eb46cc902d1a923872304ca5f0caa253c003802d14fe352430442f385e635140038a5f1d8a1afc1cc8387051635c452f800700a6168c6cd84c09ae3001c52f8ec5090e035405544518aaa1e72114c22923e10bce35f82f308a118266be8d6b1afe58446b842f394be5a9430482f30cf21cca304ca5f2d4a35a452f8655081e1f340e5928b0e65114622880850d7e297cb528da1064636ac6b4849f0c1136ae38d8e010cde38226d0c451010a1afc52f96a50d0a1c7c3048445093d182652f8655129e001c2ce85a725623134259951b0c12352490f45119a92148a228ca5f2d4a144433d84510906123c32c80071dd6253c6d0871f0c5e3474349892d21c237d47e08dca9b43297c228848f1c013476042839907360e3cb51951a8a23297c2288483183d11468d586bf14be5a940038ec500a6103c2d1859d039612cc06a80cf1b424ac4b688511201e114468e86771b55347652f80071d8a167435f84b3019e36849588451070e144477583952da20c0c80780d5010a5a941cc839b071e36b43388d511a3936b652f8053081e168c0e58dab9b5a4f5a228ca5f2d4a001c77584510a8a59ac8544da1800e297c762859d0d7e12cc06780d52d4a014c20785a30b4e072c2418da11b56307a68ece011bea372c70496a31a3936ae33b855d27b601dc38881109b43297c2c08483091e001c762859d0d7e12cc06780d52d4a014c20785a30b4e072c6d08dab0cee15746d6d3db037136ae2d1838f0d06151c0d681b89b43297cb528655081e001c3e783990f9a168c1c785a72226) (q (ReplayFast.packedGroup 6 0x265401389e30552104425f84c30bc6177406d8015142a2ab4549940f0b66400c48b8f851551005652184110552130c08080db097e178c2e389ff002a375470e8929132e4004a0749ff835e290a432c3d710c927de1b090b093d3172c71149cb899e26ce1e990c293570f6482a4995900e36aa432c36124b921762ee855c8e431d2c2864625880a3ce473d822d1eed186e20282548c2753cc48c45eda2f61c841109462881f0f4c83e4023921a159c2f6401d82020aba00ac9ab05521044207884705521044359840f095a1afc26180db097e178c92480152a7a007401389e313d2201c505855f0046287c2d883af1c362652011c55f13fe27dc2d89638803b009c4f182a90822103c38b801d017e38cc2d983ad0c4a5b744fb886529f6223c35f936d136604042614015802a007415484110046048c2614023802a38ca00ec40f095e184c258401593962174013840f002a305c2c54015802a272c42e855f004e278c6b588070552186c00e802314222adc0d785b314fa287c06d963894231afc01389e30b62502c4b788b1139600ac42e855f142212ac81a85c70be1008e1548411081e211a00ac2a908220054207802301b2211a525c5cb2789291614e83269487104415484bf0bca009c0dc4a1185524cba505c411003a103ca1684990d4e47da4ccc82b0fad263e1cc8d7e9317001c14247219eb608947bb45ff93c6009e301802688d303f471e42a98552262c6d54413ac364e12154c40f05521f2c20985c529f61afc70f4413855217fc4f184690826157c20885b30c4a26642f187130982166452580db2c663872310c123006d17f61e394da88d311a44c7841327a217f42e2881488d30aa423486130d7e1f2c70f46138c42184c7184469942216641548713055217fc4f18a1113d2104c2af86ed0c36184c20885e30982036c39086a9024a11a45228a0b143316ccb19472193c6157c2fa85e30822130439081251c591c8648e882f081e1a1439086bf1eb128462098603131e06fa4c8c3c507e9263e15487fd1b5517fe1548413131e17fc6f2498f8bb21044260801d1322048c2ff80371ab1261e06a9076855327a430d86210e2a38ec3098411130e175c2de898f09821afc15482a7005640d43e486eb1c3a53c44944987930e044c30d86210e2a38ec209855f0dda278c50c8a108e4b1c942fa4a19899e044c2078e330bea245c7ff93851c6e3872508c40f1c6638dc49449878c36188438a84130dda38ec2af8411081e261c0809123098212bc2ee85d7017e03544f18a11156638fc50c4a1194222a845218e43075a16cc6164a11942238fe1ea85b31459284650889152182390a6bfc007050d276e1ea8a2c9253189455b4475800e0e641c38286882735fc20884130bca13040d394c70b32009c4f1840f13b624a424c84751f1d24a601389e30822104c6bf85e50982069ca6389db0b32007400a840f0152029c24b821f048206fc6bf84110bca13040d3861b0c4238ec38a8599004e278c42e87f30ffa24a4312899892533f847e88f6d12523c726bfc0270c36184c208840f1afe126424b86ab014a06e271dc4110bca043c2604e378dd253ea719c6210c26103cad184af096238c62e286ea9c5b1044207849a950716cc1d19664932b26542fa49978c4a292a4c8c5e30822007401190f7097d11d623a899709962a0a23ac4cf09922642234c411081e11d49d8845b08d23a1223ac411081e3f0c23a8fd29c5307540014e25a18a0fca70fc02b242937960c68de49c3b189450f4d6b8822178c6b54dff8bc61c542614de7800e3c126f2c7cb2659378e2db874f2065262e2e2898a9bc356bc47b84fc9bbf09648ca4ddba0424faa6ecc3c91bb136de1d98db69bb30e7caea95d8863f0ae41a7877d063d375620786e901aa41a26e9c3a526853746703923a9b9f40f40cb4db7857a0d841814db5857a0d841eb833c9b5f41bc2fa4dad87a628b26d5c62513ed368648c8d9ba01246f24c5c40f2749009e0138d9b0e5e18a2013c6290bae10442608da10c42186c4c58715021e009c40481b6804f217401389f69b43366c30d86130822103c35486ab014a12624c5c7cb1b36186c3098411081e200c4c586a90d56063424c80a5036d366e208840f092e35fe42e89ca9ae341246fd4a7f94fe3e2265dc5d50aa9274e1ec90fe90bb32ec4e984550c36184c6bf86a91976115442e89d31ae235fa65dc9d308b211ac65d4d7f8822103c6bf8fc708ee3f0a6bfc46508be3f2a4e9c40f1afe274a6ccc3e32b9535fe7c784571f0535f6b14896e9ac35ad4233847d08e63f1a555c5df0b5528ae22c84651d11217642e8411081e28ac7438e8d08ae3a4a515c411081e28ac231846f1f8928ae208840f1f9211747e849999556133c4cc498f8b7a4f42314c5d722bd189631286290822103c20986030c0217ec651898f0b5518a620784110c5228ac3128cbb08d63dfa65dc4111f0d28ae312840f08be11647c0485d9976104420795d68c531894208885d0c5211bc22b8e7508da115c5154d2186161e6a515c4111afa3e2a4e9c4111f1118a631489e288eb11d4aab4629881e18a42fa485d881e3e04208840f1efe18946b0846108c61154208840f1afe28ac7448d2113a6049431284550822448c42e85889aff18942318d7d081e39ca6bec61308aa186c3548d718822) (ReplayFast.packedGroup 6 0x1e04ad4859d0d06191c28f8dfd1c1a37e431d8df11a8a13cc23c8cc08d07005400387cf0f9a1a0a3c0c015000e1f3c3e68387072a5a74341c683127e18ac33a878104961ac23c0c69d1ab11a0e30e96c28c77001c6f68dbb05b2383216ec00705ba36f46e282db1b150b7687e82d905ba364a12dc0071b7635bc1388e048487005470080310f9e0e643e68387071e16741ca85a70d06056c3c08243039a19d4120862b28da02bca82965d0c8e5a74092852105621bb4b6990b902fa096c6fe8df908d637c212dc7c9123e42143e487cb1a32331caf38d02848700c4341878107320e1c003825b050a1f3c3e6838f0b3a1f243e583950b4e090c19f877124422acc0be88810e5e3c2c35896d30c2a191cb4e863b01b6328c48f8c3b1779247e6078c012bce3022440c68300621e041218395071e0cfc9108c1e90a71cbc25f4845910237d2121c3990b460e3c3e487cb0486203439782ad247a1312121c24300e21f3c3e685a30f921f2c2d388450022004c8b38187036206cc2a980af1afe203a422c01500e202b405481b50362203c0c0869d0d4659b23c0c25b0b3a1e02341c25b0b3a1a0c3c0c7490e6212ca341c0310b460e3c1ca85a70d06090c559833d0aaa09048fe80af26d61ac2341c25b0d0601bc09287758152011c2ce84ae8d07168c2d3855722fa5b4a31fc7310dd518ee00a95a90a3e191c315869d0dd612ca12dc5a30082049c96b80a8848b001c6e382d71b3908ae02f84671d99070e0038dba8063001c31f80310c6a36ea018c853038618ec34182450c7e59d44b48dcb00ba0c2c003822b04b624bc496893510ea4384420840500624af46e34031800e1f2c603879d0a5644646e080312139096e33096c50d2508ae31f81c30c760914429967512d2372c42280070f9608ac49796870ef6096a115c7810eea18fc0e18dcb0cc2071443a822b12491e0612289c88eeb070c122863f10a659d44b487cb0eea1e0468b47c3a1d20fc2115c1c30c761a0c122863f10a659d44b48dcb108a001c3e5822b04b7093c629422b8cc2001c3e1877b0d2a24b449a90171082363c378825b1c9e370c01881d9123e297c1d3822a92d318ec0e186831c12214c31f8245000e25a40e18dca92d301746dd865b23e6405c49696b912d1214e6a288458c7e091431d81c30d0621140038dcb1bf236ec7048d8519de18d4112829500c6214a422c12500de001c6e58df91b761984677822512d202a44978047008241d46f892951add18fe31d8e00848b18ec700863b0c7e0914289cdf908ee37f2122cdf9151611b41228df11c22144c6a6463f838618ec31f45138f9a1f2432885128d23583c45a463f8d06001c6e58df91b762a2c330822519de11ec23b846d0c6a1a446a28dfd1be224bc4968245230e21d480b8e111c1a18fc8c18d911b4a151491946839c0237e4341847715011a0e70080071b76372c11287cd177229746fa8a9704de14ac91f88450d052a5e7008bb90f9a1f2c185904b1c221eac540c8451bf929760038dbb1b96089433087cf07321f341c787cb097619e41558d850e2a018c38b884512d237f449687ab202e384469091f292eb2a5c23d847d1c91070e31d81c31c02211400a87cd0f9e444c31685a71bfa297425d85410d3237d411e832b298e35144ba8da494bb37e46fe85a31b0a2a0452e84c0950311dc0038dbb043e08f46a2803114be210449a90d71aa238420e1c63b03865b1470041c38c76307c0038dbb03863824700865b0c6a2b7c0e687c914c6297410f823d12d235144978875185a00c40ec8df10ca219347068e050e661ad46898a812bc930b60038dbb0c6a00fc82f4a5d810242e42d185a7245a471452e4adf95be38046fc846d1be12b7e7008df9151611ec23b8d451bfa011c11e8d9695173804542cdf908c237d2534c5b9089d297642285568c7700543e787cd0c76073433a823f1aa218ac358940d22ea18b4323872f000e37e46dd8e091c0a37c47068e11038600fc35a84070cc61cd430588c923f22b7c2378d9114d2351231dc7cf07320e3c3e58d650c7619cc25d872f05561c5231dc6730b3a18ec8e9887fa81a12b231dc8450f921f2c6168249043e001c3e58dfd1b9637e46dd8e091a8a3814333805d08f200c435a863b0e36492c6c2807b214214ac6d592211c22375443f8a5d0f4e1dec7068a8b0c8a24fa52eca851afe344243fc1c523e629746738ce310fe1dcc4924dd58492351402e821f0f9a1f24185836323e656a44418e0d1216484a6d5c0071b7600c402e85a30b4e155c121830b2222024a6bfc6a3127d22066e58df9110237c26b5c0071b9636ec1118d449acb1f243e58c1f0e5e2ada6accd650d6130b63988ab7880a203a559c7cd0f9619c43cc4aad80ea47d2554c3c7074616cc550d46503312a4e26790c894fb00541458287016e420a521c01507be097415e902928f206441be951d00525924ae24a2587ba55d250fc39107060bfa50ac64d095d284600a80cd2ced282e25496090fc927feb4a8ba693c7005432780dc932f00544c68036932b00448b24929802a57e475a4629970657d45c245ff86b20fda2e3c3a31295005600a85fe855316cc76490c5004d00562f48015055206fa208c0fd07ca4202154c2a90c5210422ccc3e525c1104600a8599037505c63198170804f0e8c512401593fe)))) (q (q (ReplayFast.packedGroup 6 0x302642f8965180f37dca058c01817e1afc8ff4ae387aa400c7ff940f0fde036c56fc6ed24692ace26f85c90a6d2a5e2ea927e9517178c38384c4802b005496d4a87802a39a2542c015284d2a0600a92c694c700545714a5f802a525252ec0152899266600a9620931b0054aaa4969802a57f2496c0152c05249600a956491e3005475a4881802a3eba43ac0152741212e00a928a90530054aa5410d802a04323d1c01528bd042600a81088f030054a604775802a512a29ec0150a791bee00a94568d2b005498f4683802a50ea32cc01511e1195e00a898c81bb005406e4635802a368a315c01526bd150e00a86fa8a2700549ed4451802a4f9a21cc015279d10ce00a934e871f0054219434d802a447a174c01522250b5e00a90cc852b00543154029802a00a2122c03f024e075c20d826911963fbc41492d4848711849068d74812f01d424384531af6156a018c65d0c6249b2004c009048a00c412180970d0a001c12691fb150e3512004c245012e002412186850062001c1cc838f049a0aac16b82e91b961a143e68d85052a382491f854315150ba63b880310486025c6aa80090abe001c1c387c90f960e5461a8c3318620ba4440830118561d341a642e98062090c04b8d550f9230cc3e58c350ee20914004855f05d21ecc1a6c3230c0630ba191c5b10b965a142f883712d210ba6709846d1c2d0b5e1c780070d0a09346aa8395067e372c6f695271c21091604b82430d0a00c4003824d0062090c04b878083b316c42e5899881570124957409784861a140188007048a09540ec809728da19ec055409784861a140188007048a09540ec8009012e168c1c78395280a0852122c0310486002404b8c1f00e647d43e587cf03b23b64396859d0965076601882430012025c0ec8d41002a00c412180090d0a001c0ec82552a3607342af87cf0f9a0e1c3e487cb072a313c6288c530c06312c2d885cb279a17c4620891904264024315890d187259bc2c541d98062090c00481d900e61d242af800707320e1c1c787c90f96180c8fa8f95050a091409281af05621bb4396825b18fe32146438bf30b62276a122c0730ee9076604b8a848157002460f809781561a0485c8081072a0e3c42580970a860d0483d868503b2073453182450c9a001c1cc859d0b4e095415881012416149c3019188848b001c1cc838f0cae09541588047020202a20ecc1cd14c6192c05587330e9102ae1ca90b90a860e3c340884b068241ec38287488013090c01887cf05d2073428980090c1202ac19189688013144c01880070f9a0e1c3e483950012194490782ff0ecd002600a8513006211440038395070e0c0466282dd00a20ba40e681d9001201f4808400988a2001c1ca838700620c0466287cb1a2e00242d1838f0b4e09142ab83411a12338c3c2834d1c41091622885a30062001c1ca83870602331416e813f0f9234543e58d170012087c17487cd0b4e422c67691fd1fd60b5c60641d9802a144c0188451000e0e541c38301198a0b74028813f0f9234543e58d1700120ba40e682430b460e3c2d3801f03b2552c606824519da0b5e8bc885f292509161c784510b461f2c68b8031072a169c2ab83411a125494671421589aa0d0410a41d9843e1a14b2e951a8013090c018851305d207340048a630ca202ac0038395070e0c042288cc5039a298c328863a80130ba46fe80090b4e001c2d1859d1b7e0764018824312d2114412287710aa63422122c01505d237f400485a7000e168c2ce8dbf03b2090c018896908a207343e787cd1b8e19fc315862d08710766003852b0a5a14bc6e387a31b3d002600a803104860ba44b4851308a2073400387cf0f9a0e1c2d187cb072a169c31a80090ca2483c31582ff0cb219fc34a8553125e21d41228c39198e330c0ec820d007632e43c28d9c848b0054121863500620ba44b484510f9a1f3c0e6851300121944315920f0cfe37f412282d70a5a10e216bce1505ae3652122c2451c4100260038395070e00c418082430c6a0ba44b48dfd0a261144492868305ba197c8a98051125a43840048a5d1d7a369a52ec2d91d7a36c2492c007072a0e1c018830104860ba44b484511989144e6fe845105d2090c0188513038637c44928dec92d31f342d187cb0b4e422c3044925845e18d43e685a30f96169c4b48925125e435c8458e4492d308bc3db863522a624bc492d07523f1144e0038dbb006237b4121822f05d20734531862d08a237c401f8513123f076443c88c90835144e121845100620ba40e68a630a2637c485c82cb1c1a00fc11787b70a5618b43e487cb0ed213c420e88c720ea426449785730c0a17a438b880c8a27001c1c383950e8a0b641808b7e88a3144c12142e984860ba44ba84509103483c17f9146815702ac6c48e188f03355459f44518062090c6aa8685000e469c174c031000e090c342824d1aaa0ba403880ad008e5b2459f42e98062090c1c78395067a001c342824d1aaa168c3e585a708a218242ab82e918c6310c62b87851cb611dc72944518b461f2c2d38c0708a10ba63e58c53071e0e5419e8c410b46169c2ab82e918911a0e72082d91c29090e70080310f9e1f343e482430f0256a43418749123e001c6f68dbb0c7635146fc822d1101247e00a965b29c9220661c846f08c637c48e98df48d0700c42d387c90f9a) (q (ReplayFast.packedGroup 6 0x58dcad04c538a8e15443ca8d1713f531461e389ed14b21dc46288351137a1e544fd94e7223931463b88c510f2a27ec679802698a3187431387ff0f3529660e6834314b130ce8be8013003611540548125024e187430a86a90986448c39584b294b326f4187ca5918660c3c7884c33863230cc7ad4a599efa30cc78c4a31875e1b1426482008a2b0ffc28a484584b2439a28aca590a2a1f242a985150c2a189c52c87c90ece383231fc7c913e5145628a8a59070e1f24311861503a2072c42283672cb60c0417f863f0e8a04fc547825b28a228fa422c51514b20e1c3e484051462182630e86150d5e07340e58dbb1ad6474424688448a2b29641c387c9188e182451883610a2928c65188a3383a2072c517c3011ad20bfa304c3672bc1145651787cb14660e1c3e4861d0c4e07440e5879b14521dec2028e5f06020bfca9f85150c11311e0e681cb1c0236ec1128dca988b1fbc38d85f294b3296420181cf003607441ce8037151f004c010812701b129660e781d108060e7420281cb039a3734b2d89a294ab29445578a590e9e2a42528ca8f14a21d2c52a42239e7e3da41118e80984f03f41554c259e5e39c41118f5a98430d5c4f64a8f8e9a1d4c5474c079df63c0c16c8ee697db004c00d802101b200da5f5c1cf03a20ed4b4d96ab07392fa637483bd2d352a8e0a489b6950f0ed4370969a9487073400d802503a2060ca15818694570d2c1fb4a1bad66263e45a878190c240246034775833a06da32cc3c70792288232bc5cf26ba51f44bb45a58362260a2cfc5b91ba515de30e81cd0c4e074419e834307c61e622a9c9ed136e1d344f9451d8f2a4892173c7030fed0a0e10290b0820f063c0c880290c424f7a025c3d907660974173804b072616941be82ff0cae15dc6b1804b06fa14741ec947904ba0ecc1c9951d0cb20b9c18182ff03b64b7432b8aa30aee072c52191371c1e350ca1e82290e26041c6238c5b0efa318a114c5a50b52154c30192b4820f44dc0c6810717d21dec5f641078dda16942d490852b6e056c2ae82291b66041c622422998b2041e3ac8924809714741ec825d07664114813810700960f641d982e7020e0a0c182825d285e192c11482fd021e048c79642fd856203741554229820e0b9c11482fd050652ba17ec3d9045214748138a47208108a608383d90a3a409c1d9904504ba08a4025cffb03ce012c5434229820e0f6412e83b3285e147482282e728f20a0c182864b01aa033c06b84a90daa297432c8775154615dc06e87810cde5a2c24d89d30bda0424114898f0c06140a083c51d20520f64813825d076640e414281e505fa297c08392be8b3b597c48c42fd8766097414283d90a3a42ac327942f208a2494896807913550b9e12e851d07660f64173946106fa0e72173c51d07b251e412e80490cb216747fd81e703b64a941ec825d0b3a3fec1d9851d05ce0e7432b82fd0aef01ec04082aa85fb09742ce8ffb07660f6428e82e7073a195c2cf84ad234a035455181db05fa4d9c0f380490596127c90192b5100615dc9fd8d531aae11dc6ad457789e20f6412e8aa3005606344c7964f1eea508c03e8d5f1a7a351c6a787b50c6e15da4c7c98f17d51676373859c8a07358428195b114563a0a312c625143608bcab74a1b9cd608cc797498f98a656dc628459d87b2147435f802b204e0ecc8228049150d14761d983950f921f3400383010b3a263c325876507660e5400382ff07b20e642ce82852a3a0c044c7864b027e1d1400487cf0f9a1f243e585150a3a053432c8d6f05d220340d98a2728a2286ca788ab4944f0a54617866f092d16761d98395000e0bfc18087cf0f9a1f24513880b2b0a16743b2851d182d16763e783950766001c18087c9144e202cac2859d26e9289e1d98395000e0bfc18087cf07321f342ce83d9144e02ac15882ab05d218d49ba4a278f921f2c40683b3072a001c17f813f06021f343e48a270086053c3b2969d0c96546c12a8c24944f0f641d98d65072a001c17f813f06021f342d187c9144e053409881b90eca06b4b4e864b04b630841538732984309342f68c20944f0f646b28399184e06e46bf872d04b6289a6bfc2b12b020422613c3b3072a001c17f83010ec6054a612c25b18433094613935b1841289e00387cf0f9a0ba42a1872f049a17b45134d6f800e0e644c782850e5a19626b2c1b50b461f243e5936b1019356615e8a430f9a001c4c78635060135562ee8443098135462b191309a9b4fcc0d14d41884241da690c7c50b6a22aa68cc3c7200a48da132c2652565345ea7084c302b61bb48424d098c8a41e2428c851023d340e2e48c2c99df1d3c27e4ced89d605d42ab4ce78f221e2c14a4cc7a6523fdc0134cc38b663b22660c5cd246d328e1d2933d07e914162e2929d0f9206342f290a509ca13142608ca3185e14143f24ca3898a13046178c169057172c2d7882b2379321622194c68bdf158426f85ef248e13f262bc25d18ad31fe12e908118af0aac82189e30509313e1d18dcf004d312609f957e988721848049493205e1f52620c5b70292378261cc70d0e0e0a5261ac32b280d09ee13d8281073930ce188830d1ed50c3e78c830f1e19255e23084d1220a255a00ac0b700920052618d431276930be35b8679052930b62d785f0985706940a5d493029637da571c5d315c5) (ReplayFast.packedGroup 6 0x1d9c0a8900f133627ca1dfc1c106920e8c1df89f3133a27b41e393eb2c7602e445a89cf0e8a15da1dfc34913e616e40d889831862269c1dc8657077e27ea32cc3c3079219640be8a6c938f054480749818e8a28fa2d2c76702a2403c4cd457790c22aba2a9c5b907460fd44c99304848b0ee451941c193e609140e083bf13da154c1aa89b70772269c3ff89e5252e16922a9c9f3048a07041df85b90aee154c1dc89a7036230c44c14577ac8240720e0c0250036060c1d181c113da26044eb899d078e17442bb89c727d658ec6a682cb116622d40af816320062184615457793da0d241a885771379271e2dc83a3138e25c42a987d4938f0e8c41993eb133926beb20890e933729443df945085070d8c14149938e8a22d462483048a230f241d185b90a21195e1e4865692b70f0caca92a08caf0e8c0e881cb0b7202e4a218c4e8a2302e498a8c4e848b09144f686270c3a1e640e685110692290c1a1451193f60f242888cc7153114464fd83c90c4e18743cc83a3039a07440e585b90a2202e462787450e9a04fc529830706fe0ee49728a3b186206c44c945118792331a122c3a303a2072c1228ab5153a29b455889af0786171c05c88b3116a1d143a6900310c2296c9699493144204fc18383b914824a840d8899a848b0f241228027116622d47ff886112b64ca454c8511180237da122c9ed0692072c1a8835914d6298451487790cae09124d7ca6d06a22ac24adca95214e299a002c3ed0009247e2da874b0ac6256a443c3a506aa376c48647dfa0da3e123ddc567277918fe26493ae804300844f640b998220fca010c0210e8a09141a485150c2a189c05c876706c627044f989bd07463044ad643bf831a221a05cc63f048a1eec1b183bf017214540dd89d7136e37643fd89fa8f770efc31f80b90042091428a8a0706d21d844ce89bd13ae273c1f5c1651aa10efe28a80b9048a00840dd85d50c7e1f241a4861d039a006c01286270fbe1fec3018659077e0d8c0c0879b0aae16a482283eb07460fcc45990031ffe27ec4ce8519a81e56249c243bf817218fc28a8245004206ec3fd86590c0620142ea85bf0f921d141a48615039a004c00d80250c4e072c48f876b02a20fcc27188b70a4220b41df824f151e00dc2d543bf8d0a471c3dd8771152d02e628a89c1077e28d40d88021048a0d244d389df135e0e842d983c507e63fc445d813f0b8a22c47c289d7017215c42b689c728de273a05cc18d055227ec3ef88868043008462980b9130606c44ef40b981721f24629818d18b20eec82283c103a2072c183813f110e09141b189ed0c7e0d2428c83a107e63b5c45a4c59848a14541b4863f123e27b42f48c53048a0d2428a81bf146a31642d98c5b01fe38f262dcf8513ad3166491883307e60f144d740b98a2a17a405c8814985b15b46164a07878e0f0c5034c538c7e09141a48515134e26741d083c727d622cc45a88610376180462989f30a2230cc6fb4c538ff62b8c4fd4c338d7e4b325f6c5b10be12abea498a3f827e403a51ac1cd039e0f94613491f873e0e8451a46418b961fba1dfc02113050bbe3e382590dde0c52010c245077e190431f80210a2a044c0db834905de27b409f811317da221c28c89bd074204fc1a48e65116a218406281928a3328dc52083c307461dec1f98c4f1166163428c402193da0efc4de80210c820eec48f83bf147d2a466aa84ee947f044c5f685150c3a189c0df81b7110e1e6c4fd877b0c063e82010c91f0c7e09141df81130692145430e80130c4e00845488c33155e28fc53581bf01b2031475c857d0f3e2a643be8ebe986727b431f83bf048a0d246199433146d3146a2288b4986718fc1d2894b116a218495089a69523269ca188a90923f18fc12283490a2a247ca6f89a718660fdc45a8861100a2a4681892a1152130ce28a811329be188c30a8013004230cc37580d923fd30ce32081d103960eec18387db0226004c01080d929992a8e24c8249092d257e30e8615039a004c00d81cb01521aa4127491f822614540df811317da247c4af8a59801235ea4afc9d713da15a44e3491f8226004c01080d91a81221e3e583e9208919061df82450a2a0da231fc51513810efe122836302262fb428a81cf03a219041f0863f0f960e740df87fb077d18fe12283630c8218fc1f0811317da145400981cf03a20084409880f0c021f2406c839d0fc612ca3dfcaa3139d18fe32083e102262fb428a86150026009431381bf100a180c30081510ece0efc82285a70c7e38342918a508c83145408981b6848b14544e087bf2cb6578410f81cd039627b44e380a50d4e1254249848d130627944af81cb06a20d54122891f0c823cdc4438f32923f3e0c4438f7e8c83190401f891e848b07340e58f211eba3d847af8f530c82133c77689df048a41da4afcf6f1ee23cbc7ad92791ee51efeb2d84550c3a578430a86a90d0a14544e089ed134e0e846198c5113be15c46298a590ee231644de83511296257c3df4c598ee207340e8833d0f2a0f044fd94e72d8d314eb2d801300361154054812518b605f462c8c531339316e2b88455003600944de818106a20aa463489fa98b3056c0e681d102fa0cfc4ce83c12c6e17da628d65b0026006c05481250c3a578430a86a9039a00940e881b1133a0f1c628815b0302314c19f83e313f6))) (q (ReplayFast.packedGroup 6 0x6fc012c6590a2a0ff4010821f039e00944ce872f06de18240e081bb1ace0eec07f8d468383009428a8021043e267440281c0804b0bc401281d1900a14540e0c3fd198d00960108c470a2a087c1fe82f106de19640e781c10036004c0e581cd19ea02b40eb86230c3a04948fb80371e8e0c9438a8025044a18544f240258a2a0ff4010821f06de073c32c801b006e3d1c4078013004a07440e587db060e433c0a946158e361c7c7d241c18a2a008410f83fd06de188c30a83b9077607043758a3914ee29ec362822485e3006c010821f0396073467a8c470cb214541fe82f123ee00dc0dd83e1208a14541fe8021043e353c40a42f185e21454010821f07fa0dbc0e581cd19ea006c8fb89a7039e072c81b42f18042072c0e68cf50a2a0ff409281bb0042072c0e68cf50036145410f8c4707fa0dbc8fb8717002602b422a86590616073c6b38e3d05e20eec00186271022351c3f387f30e5a08941388ebb0f0e3afa32cc51507fa008410f836c844b00840e681cb1f463cec1128f648a2b073401081cb0bda187410f86150d561cc40e789ed0cb20d6461089b70a2a270232cc0130036008410f868b014e044c0e681cb0bda187430a86af09261154355872f0e623cbc7bc8f731ef630f47b745159ff614521fec021043e187428a83b507fa5a6ca068c468c4f00840e681cb1e7e3da41128fa687fb0ff44c9452781fe06fa0ebc021039a072c7c88f35044a3d7a01dc03b10a900860eb89a3004207340e781d10396149c1da969b0d7e00ac4e783ff080a26f412687311019149e0eb81bb0a4e06340eb89a30042073c0e88659276626f2293c1d7037e268c01081cb07f7275c40a41d783ae268c5f4802083af268c01081d7150e331a0ebc9a3004209a430e8615039a004c01286270396266c1fd824b049e1aa422a85270ece075a293c1cd0396268c1fd824b0382149a1fdc9a303821efc1fd852786ce27021fdc6150c4e1d9c4d1899b024e257c22a87bf004209a4009802503af07040a885bd13820ed41fd969b132612a42d3852703ad1efe4d1861d0c2a07340e5824d0d521254249848d0f7d266e6a88cc68f7f187430a89a3039a072c12686a908aa1efc30a86270ece268c0108269002600944f881d68f7f187430a89a3133600843118627038227040d9804b280635320ebc6150c4e1d9c009802502a2072c3df8a551dd2075c77e4d51839e072c90285149a9f0eec1b74d4d8c4618746ff84c09a8f2044a20836c9a7b17346324ced87da5912663c1c1138131fe8018c0898d322cc376933098cb133cb314c6387723d1a62dd2f522e531662d88ca298a7138c2be855698930f944de468b839a072c61244818d16022c2404a5f83ca297a19bc073008a194c6f34331866e0cc41ce4817825a018440b481f80c202d440f4c3f85864e42536c08114d930f68fc871b245530de02384911ead30ae29593f6982335ec85c4855825a21525f7c5a1219e533c83f4beb89ca429255ac7452a9d2ace3ff86aa85eb0bd48864ab1806611cc8f04aaf802200340c34aa7825a0c440b64a9d831e10cc1be463b8792172caf145a385123bac258438788ea1f3c1ef908104ba0aac3e682e90c860e1c63f85a3024e546a2d1c3df27be0e1c3e68c7f2102097415584750c6a1afc54e8aa71c1618ec2d147f1931a3faa2d1c0bf0b462ac416e8a65035a37cc5f7463b870e0f7c3e68c7f017e11d4840825d055618d435f87cb27be2a741088aaf0dda2a9c705863b15620e7c16e813f14ca0d043b887f11be631923f8c3c70ba61fc44bb886103252ac66f98c3c8c771f2c31d8c3f187a56dc61b4aaf87be0e0416182c5086631fa553c3df04ba0aac10887c9077a2a9c219818f2b812a9e1de87c907be09741be90b518fd2a761dc8d5895330e8c8634a9786aa277a18ec39f06392a561f1956695271584559427b800e09ea1f5c3cd07d52a3e0a48de295070634a754a818712570a536c0071e1129ae395960494cf178467642e787ce0b9a4fbc3d713ed29960248ebc94c311846ba4a5b8b8a4a7237dc64522910e2e1c586fa94a71b5496f426b84e209aa0cdc3ad033507e60e281f8864b0f7c1924273879609ca18ac7c7062929461cb8aa6863b0d2c18e4a4387c25772520c3c5275928fe4258a8094770e4ca594a37874e583218dc39f063525a61f189689117190c4454a35875e520a149c3cb0525020e321808285cb001c17246fb87321bea519cd7b233206440c7844d142200a421790de9453132c2678c4c9443138c503c57f190927ee2ee959293e74c1c860917293bf38942f849d781aa52fa4e7c1cf03a21f2c1ee839c937b1f24b0549af87be58724cec61d0c2a1aaa4cdc61d0c2a5784b2d80a50d51264e5f58514822f0e8c1e385cd15060fd408b9006930716ccb5b46ff87463fc232cc3bd0dbe5a6a32bc39f1525169602b81fa8aa7160437f451185ee0da21dfd57927090916aa99358838307041df89f3048a16940e681d10396154c2888a330cae0dfc19f879513f5195e0e585110cae28dc53689af0ffe299232bc3a3078656b44c980b88aa7154c4f683511379154e0e681d1039628cc1bf950f067e1e5432c85528b4b27cc0e086150026009431385a4848b27cc0e086150026009431385a513e60efc1224577817e41da1dfc1c10c2a004c0128627077e) (q (ReplayFast.packedGroup 6 0x277c1bc88a6941f139c1784a099412120c24384851d3128265048e8d091e3a3a504c49109263f5a501c07515c2156a500c075250d27b620684092c4a41c468149a9827e36da4c0c6e123fd237e22680a88173237c05c89c291ff524c2dc8ec291bf28e40d9880913ea28cc4cf4601a62e1aa228ed00910c2524c4c0901c817302e44e4860313da267c4d489ef0c022b5c28e880511bd147656b84070812279c34384cd0a39180608980b9001227b44f783ed1842280c3fd8601141e288c2b488fe8c030fb42eb8601017200240898c211406063450890a5140210bc28b84e705e2410491a84c1250e27c49ee950094070fb405c8009022630844f689ef13ea1e0445a90af0b8e30bc5078a09140615a447f8a230e26489491a88810f264e9a617c0b9141a26c2610d37d1af52fa62ea8c5291bf237c4e84ad78ade274254ec19d12c52a1e5718c0893db2a1c1d183c707ea22cc57189ec950f0e8c53bc3c714af1e04a4c4a43801228f66bd884b01f6188250ec0090a7d285e298911c941b16f40c685d71fd6043c91a84c10e2252c42a580090b5528064ec856913dd237e46f89f493e3011c56b49a98362261228ecfdd1fa2471c7e440b98a3a267c0d880b8931340fc1aa9640817302e428e89a9131228743fd8a2314ee0f242df83a30a3a285c1fa88b3116a3ffc4309329141e295c50685b72062066450080bf1c5d26a64c289f1148616fc3fd8a3d1351295e210946f2ac604fc3ed95a7032526a62df8a77074627f44e883c90b6e0fd443388b5135221843748a49a59a0662521c0b913e923fe1e488fe947b1084508c4af148612b24f8c0b914ee157c2c089ef13da0f2447f89d893db27b44fa49a58e9e310247fc40d0812173c3bc88ff265102e605c85830abe29dc4e888df942227ba455c86128b102e616d8a77130a02e428e899f13de27f40c687cb13a237ec3a595e712e251cc4dc89a9106642bc2e389f08fcf263c1fb42dba5b21afc68e90ce817329dc05c89d90b720b6a05cc51d133e1f9c53b83ed0fa222ac40784e3079227bc2dc8867017226a41ac835106aa26944df89b9085641cc35381db229922ae2dc8a7707921f9c28e82db13de237c45589d891bf0f2450688df142122ae3e88a7707da203c215817d13a226fc1a8963a8857110ca63953329c213a4275872f26320dbc21582f085b70f2443383a50f8a103420585cf11ba22ac42f88b312ca25dca498df707e642bc3ea9615265202fc16d8a490d7e28f48558a5681730f241d28c4f130202e253ec7d70d7e4b6253dc5b9080e103427d874b13dd29de4e181b30a3a267a531c42125b2433c521c7db0fc61ba429280ab0a09147628e87fb1485295621092d900521b8c98d8828948727f428e8809138628fe57188b307aa57aa4f8c9b1205226fa4ccc9f111f7036c0d2887312fa53d4a9e48df874a4c141fa84f719a514764fa8a3f07da14744e888df0ba226644ec48df93ea237c51f89ef0b7223ea28ec7c5081a102c2da851d11ba25946fd89ee8a3b0f1c2e985d113fa27644f78dfb2c7625c41a88833137e147485789b0947f28cc4e18a39900627f2519c5d30f8a103420585b911ba302247dc3a50f8a103420588dd116625949f587b529ad237e47d89d913ea27bc46f89c3142226644e84a11880e10343a585b521f637ea4ccc9c313ea17544cc819d09c628444fe87ff13ce06dc1e385b9277626a451393551361289e4c790ae942327d44e1917911665aca46fc5d513de2664401880b13fa279c2e988df13a2138c8bc885f036a2614a9192a1136256dc4d449f18886345a47dc9ef13ea16e42e887c5081a102420588ab115a22d447d896f0a6a1de44fe880313860e941e393be9333157c2c0858313b227bc4e885d1133227d446fc5b511bd26662e8840d081227c429a88fb0b6e26624f8c77913d9237e203840d08161f143a592f111bd2666205840d1a4227d44cc87c713db1fec4fe49e58766445a4e7c5e329a527060ef86a304a926f63ad8024936f04240d649a7acd60c924d1c2bd26960c1c1b192ce8f870f243e3825907421f0a4cec3cb03ee0a5a4cdc1db29f12666205840d1155264e922819284030ec4100498d8da200924a0c72712824e124b4c07b21411f962df87e492bf332466a8d1f0ea634ca49fc3df06ca4e7a496c3d721de4e8c10283910ee257bc156492b87920e949fa85b107e61ebc3da92f52d8d24a62d8962d0be124965579176917722ec45888b31ffe0f242e585b1188a3162478c0fd055d22062eb84be90eb133c9e148558e6a1e9c954401380262a723f8c0130fe1212e0098a32802b004c00a450580261412414c013185d1efe0098c388f47004c67347878026289a34ac01314f91a2e0098a108cb3004c494462b802624fa313c013147d188e0098a628c3b004cb60461580262662304c013193d150e009898c8a2b004c4b44513802624b2228c013148510e600989248867004c47843fd802622021c7c01310e90dbe009884a864b004c414410d80260432178c0130f450426009810885af004c34a4295802618aa112c0130a85075e009851283a3004c22841cf802610e20e6c0130865072e009838e8383004c495402980260b5a012c0130529008600980288037019c8dd40138042087c0e581cd0026006c01280a719ea26740e8851507fa) (ReplayFast.packedGroup 6 0x9268fd4db16b5346e446839f078a0964ae6960e99e705b4005c85b001533c61e485b310cd33ae09c941a8da71b94369802499cf035c71a4cd199e6171a660cd2b1a5233aa65bc3a5204a4faa659c637102d32c6a898978994b0ea40cc4c9f8c224a12617c6bf293930861a8896693a30f244e84817902e47b260dc7cb0bce2fac64f4bed921e251e8aa894695af21847fe4aa99a5a33c41a78cd0953f132c9e14a77875e236234bccb319621dec34b48358b9a20d4660491192222f4249ec0bf148124464948911127a286c5e9493d874a24f4ac78a77165924f65138b708deb1cd437a48e18b6a585237ac6f5127a23824a6c42309591d5631b8755129a23ba54dc10f246929ee3e690b494f3524445a4a75a50e0064277493b8b1a22b2364c6c9102f24ec47040b98172205a40fc0b9103d052e05c814a83f302e40fc400b8172002a413c0b9104d238605c88e08c1702e430548ef817223ba40dc0b9103529c6696874b1a3524464948acb174a24444058bcd14ea06cc59695b714e129d694b8b5a94e742e41574911974a24a45658b71122206cc59680e310022f4c63f940e92232b2c4948ba503662cb44888a7190062f4a527d26b0305288e28090a4942347fc9a2907693fb002491143f987f237da4fac6430c0127be20a84fa93a30f146594929837e24a45e549a99352524a494cbd1125220045658bcd099e27444e485f513cf24644f0c861201227666fb8cb7281527465e78bbf05da35f497b492997a62f442e58bcf0b620ec446c8bbf13a20b6c49449d1922e24647ff886120124baca49890d203a2e5409f8c1b1705272616d962c9387172c69549bf81b652a208bc117155126e68268918834308140d049b18dda26aa0d0cd9901b606824c2c4cf02dd24465b89523179923fe264952891bb1d841dd891105e21412456c3c91ff2388a09bc1371159236697c906d185922ee09b89d3150222b603e81868dbf1b7c2f287c9031a41042e282cf29f64364328851701ae0dbc3139203088a492242cc22505611f761d88ca48f530b6c1ad475d80c2165e07280c990c2032223fc8b3122e25941f98bed0f6a590a064c0b9076216e4a498199025a00d4064431787aa1f1c8018fff062e22a2206c2bd06c6527a205c8bb2d6510260ce81b8880f02e43a68061207e51444b7812d028a20c40b68df7248221621b9c86d12ee4474ad0877102b6219205cc0b913de284446e818d06e635343e58d7a86e7278461080b993de35344f0964701720dcc2cb881486f31e8c56b437391b20dcc4f088ff13090dce1b989b113a10dce46c837313c2339c3d488dd1a9a179c3e5818d0b8a16ac4ec83790a9a152c456935886f323749248d4d0f96171446e85e7031a16ac27487bf0dc65b2c4dc437393c216cc206847f0be2102c4538373124620cc1bc83f51a9a23743a289e10b661034203847f0be2246447984fb122e23e42cb840914e61d743ab87bf26b226c43b8962514e911fe6a6859713c217243ee8a750ff229e423f8a71136229cc6738a4f07fa54f24d8cd4d0f9623740c6899f8b863d523eec9e10b921f744cf89d88fbb27842d983510786113c05f87dd0fb612ca4cfc9bf11ba165c05c85278a4e38f24c2c3a313c216cc206840b114e0de486348ff8b92276246cc597138522b625d8dc888ff278420384090d0e132446c847e8b2f26c44fe89851a8e23fc4fa83b10f8a27842d9840d0816267c2cb88ad10d225bc6fb8cb70fad267e3e589851392351a4c2c98511bb23744cf49859446278447f89f5136206bc4c289d113ce133c2fa924714f5288e4f085b3081a102c47f89f50f8a229c46e89b11536288c54f818d1af60b6c0044a9b93c216cc206840b11fe27d43e288a70f9627264f085c911ba27644cf818d1af523fe4d88c2e91bb27842d98d1f11fe272446e4a898f2a219247fc8ff1a8d27263e289f491ff23fc3e28a8891ff102c20689e10b661734456896f11fe27243a2901d1513347c4fa48ff93c2173468f813f11fe27d24e4cd1f1392157c292840b081a27842d985cd115a25bc68f8d4f0d7e502c210921f1512138c2b28a9a9a9f27842d985cd081610342cb886928fe06626a6c9b113f9351e61089e09a3f06744d880b9037630be3fe89fc942330bc4f049c9876227d24d8c9e10b66103420593d9123225dc4f78f8525d227644df89c907aa0f4c4cf8a111fd626c24e4c9e10b66103420587c70b96229c4f7857113924f6448c8f8513b225dc61e4a9f93c217242e58a9e9a2f098c2a14d03817e0b3a47fc40d081623fa673c40d1349334ea5d854299930f8c3c687f6998f13a4a2742e185720d3c1704a39a6b2138c2f38a391b91327e216842f0f7e283c2624c598f4e1f524f6c5e313d9314e7ff8c3c988f13ac1784c458bc2075c0d64245848a3722620c4e31aaa41fc00a90ce987b1fbc376953c98731134a634c2f8ace2762610c9d10ada27ba4f3c9fd1002279a60dc7451b6d2b862bf907295af177c27183e903ae4d640d68a3989761572519c3e90f2a306a508c17d133d27b63fb87011029278605c89e091bb103420585cd114d23662fa88d9123503de080884a81e303dc07880208f531724203840d0b5e30b44f688dd12321ea4b3048dd881a102c2f88a11122e0dcc46e47df8b621f7c4864a0f941e4292508c40d0816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5914b4c8df10bc2069c3a480a31ba91d2603780a903ba0104144888b0e9253dc3cdd07b27ad1d266ff8e0f0896414c9eb43318bba270495a800906620b121a6c5e91be21d241a642c5858a1e3c3cb8626858b4f5c1a0844b05891d260dc873fa56a138c0d38a0714b10d366f896452d3217a41a642c9ab8e37d489990d30c3240e4164434d876a4ad406e86e108ea577c39f833103721d243538e1124f60d340aa8c3e8e93162c1da80dd0dc211d495a873f0662577c4e0861a8e7f037439f858b0d4e21ec34c82528e7f258406e86e12bbe11d44e092b507fe0ed430d873e8d2b13a43cd461b821636442d28dc314ce055407540dd83721a5406e861a8d2b186c95a858b037200240be8d9f101a171437495df1a9d186e0dc8a530b16391206ed2b502fa17841ff84430216037419284eb187e531c2ae81550e921e3c93d8083150903760be85e107fe0ed400881dd0c36092c34f86a51c361a5453d86d301ba53544064a5392c217845298dd587fe110c19284eb0aba449425f433180ee069c869954106621cc41294c3983b6287c81c473f9382571c2d2873f1baa376c34e8e1121a51cfe2ee855718721cfcaa84e4592e625842ac8de904a619c46ce4e4189c6148471f80a88a43011c02185209c7f01c403a931c9c4b02a403a8e249c7737dc5bc4e37801a077430d969f049538ce2f085aa9c6300340ee8df50c3619d41254e2d84a64c5c6ce4a53801a07745294e1b872209841a0878f0049294e30d824b0d3e42320efc5df07fe0ed430d825324f6077c4aa8a53041e08a470d4973a0f625ca712c5dd09864604892855c858b0b143134e218886448a0bbc177187d37fe0ee8e0f1e9a0a226fad08d1b3925ce4b98d9c9be35914b4c85e90bba4964221844d098a37fc7068f4520f637c44458f0b1be937c66f882889b3b094c6ce824a9c3f094c12586491e150d361a6869499830ed414482850dce0e445298cc10f7e289270ec4eb069a376a70dcdd50ab938663e68d6b08e934fe24b849f008e34fa70bc44b0cde54ca70acd6b25b1384eb0b95429c2301e403782529c1f07741264e0d9c7a06e20acc86d20062184804891702b138260d381b89c0b16cc6f14c5784ba428c62b80bd03ba09440104dff822a37f606b80cf03720ffc6224df983b6514c81c4df5849a37c60ee80a89bdb41ec9c693332771379e5b7856b16d937969f087149bc72ce441a8b1c8c9f0a2c32782849bc329ec6b54d89a33a1c546b58d889bb7169cafd839c990b54f400448df990a237ca634dd589d257eca4580249ba71a8cb034dcd88fa11c47424dcb876225dc759897c8f831ee418887c09b8f363c0864dc58b3612b26e1c5dd0c4e0dbc22584be9b83079c35094289b7f110c02b92651b2936f613086f69b770ee49764a538fe6294a695c7631a5536ce2c98c2c9b631c343df8d6b283d36ae2e286229b4f1d2c9824a5394a61e8a6bed2f70ada35f26d2c7950685368e21780d70961367e3ca82449b3b19243544c4984ba31226cbc6a30e6532de48c8923106632da2d1c0d72bbe168a6cac4430bba10ac0eb81050981364e8018fff281e53449c24d9185e2347a6c7c18f29d1362e2748d6a9a3f347c0678020920b2414564430d9eda0c347d94d8984c20a2a6c2d627158900c6499803082ff05fc0bb80209aff15041a34d7585160a2412f81e703ca00940eb834d188a13a49d546cf8d9e1b6c3d1872d26b135be1e48917290e248a6b2cd651591311e623855c868f0af41a34d6b8dce1b540124d1f9a3e00826b2c56d15a12c3e2d885af161d358e21284ae950b0af43cb8a8490a321442fa44fd8e9613f26b0c0072a3d35468de8bc89a9f0bc42759223298d26de1f289b69a5710b4a814d1f869a02f2660c4e90e852aa6274907294172f942b68bc8938749349444217a666085c51247538e9a1d4c5e2469793a224444048bcb1596274448887fd100e1a5c5ad89c3099e34ac0b78a4a93874f0c4c2c5cb17a51a5e4e884050d2e012c1ff891110120edc0dc92b504ba1f241ce898514f655acae4923f2bed261696590408d2f274420283ff1222201c3fe8809076e2b2c0dc92b50d2e270c82086e90b8a12cc2f284ad08a24364505469793a224444048bcb1596274448887fd100e10141db880907fe4ad44e189851982133c34b49858b661e747be8aa916e2347c4c28e028d2f16cc660869713662f4a68fcaa916e226cc5e649c3a0821ba43e481fb2b3e291c550839d1c6a02fc13c8caf027e16cc0ca8861123217d42f884cf138532be50f9321060932b60ed903905121f6ca294133803e04cc9604aa185da2f2a4e8c911037e20144e84a9b995e12b24e8cbcd036e06fc2eb89110b7e2a844e88a9b021e28346a8870b1a9e13024e8cba5159624440df87fb17a60f244e88b5b29b622cc45a8fff10c24ed42c68e2316e124ee49d93b495432e945658911037e1fec5e983c913a22a8454d86ed1a3e22cc7ff87ef0b1a219c5ad4aa195962e9448881bf0ff627445e983c916b6536c45988b51ffe21849da90310b1a388c65649d18bae16fc3e4818d20821ba471a84ad017e145c8488feb13a22efc1d185b71541357e81e96ba9ab311149914d51888a1c444404d4f8b0629526a6cbcf06aa2e0a6a3c01908a504de09b82aa871f43641c74d2d874215b48634d2994a6) (q (ReplayFast.packedGroup 6 0x2b5a111c2150bd24ad40228223133e2032111c5dd2c8a0ffc20284c7084e593c05782230afe38fa213c5dd0d624c5c3558a210afe020c2d284270c8a299429244c781d62aea215ce3d2a2a10aa111cead23ee266c2f64215808a08541118073043219ec6cb4223842a17a4111880d0f92131c37292b52c8a0ffc022861d14a6222a30ed2b51b8d08562f48223101a1f2437284c72c8a1014022861d042a355230ec4432c9e44f4a994223898e177402282231bda53542a08d54844759143fe85dd0dca131c07583ff080a01142f4861d04451cfe7a585ec8c3b110c30e92588447593c98b86ab0c92020c3228ad115f2088a372c0eb008a2aea263c0eb1aca17a4b228405008a1ac4057858b1eea2aea164c3d315d508a63778dac83bf41ecb3d40dd8f9e3d52022d6450bd201140ef80dd03720ed41eb836504524ad40d389c084530b240dc40dd83be0114b2285e90372037491e80a30bc254f41788443224a34d206ec4052a7a110c34c91250452092c00380dc8593101416441df808a59142f481df098e003c43b800906ca4ad406ecd7b01b9131e1da83d706ca069c164806f0dca02a2164c73f01b9077e02281df2c8a17a4202923d2a5617843a441df80120114b2283b50bd210141ff89731c62077c03c8de91bea479433a82c91a6217840d38e1d0ab9077e1ff84050012131c12582531b3a20340ed8671208208a4ae840459aaa17a4706804520f6077c30393b883bf077c022907b2c8a17a49dc83b50cf637f46c441dfac8a0ffcb4c804520f617a42ef942112aa077c10786a91bfa1692022c5e91c1a0112263c5df1c5901162ee804508961302022c5e92c8a5a646ed84c7008a33041da8dfd015236249d44cc19bb6131c02294171b85131e2ee824d098e406c820880d203637f46604ddb8bba094c6ce84c7889619bc2634dd58bba5354afc87be9b8f528433d84430bba528471091811bc9370e86e8e24864f09741098e19064d367e76f81191cf11a5634a85589b2f17748fe84be9a871adc337872b0e2934c61b3927a9a4f0f5c53d42d985b23be262bc5dd1b8d311e2ef87f30ab930fe1ec825d076a44b46fe81ad02f6315c95f40ebac8a03ac12e83b50bd206e47098feb02f605d49348d90967708444e9499f8f92267a555c79513ed2a163e58aaa93374c5c4cd4a2996964bdc5a0488b880a47f471c8d311115266e35585a58c8656d22d1c5291d5a0c12186c5df29a90a5632390ec81d70a540759645076a17a42d185a5061a01bcaa68ead042a0e64142421580de0ffc20283b5256a361c4cd8ead14a6125414285ed0722085230ec79b0f9601bc2028ead133612542f645a58b4603ac186806f0b4a361c75694be8b4b03ac51485a50b460c34b22829501d617a440687c90c3a12544cdc06f07fe110c95a8a531b0e3ab4a9e85591bba0a2230ec5a3061a0a54075806f2c8a0ffc22180a7001e266c69f45a58b460c34037964507fe177414a80eb0b4a4c5c35586430c92361c14445a580de036c0428443014e003c69f855f10a1168eb228295088603ac2f485a30c3a1694445872f2a79294e0d38a529117101424d8eeb0c49187654285a3061a59141ff8405052a110c2ee80eb0bd220043cd888b2c9e4c5c24786ab0c8654f425687f31c12166c2ae45a3852a110c2ee80eb0bd2168c2d286e12a7a11d437c872f0dfa126c30e8eeb09d20a2495a91e28b47168c542c30d0bd220343e485dd1c6a171406b8d8f05e206e24cdc55f1335168eb2280eb1002168c514c4cf168d168e07585b30b46378a503c4e91b51222e22185dd093e52d498b91ea8b475914400830d01b60ffc14a84430bba03ac0d385a32a7a10943f98c468b47126424d855f262e1aac2fa86430c922474144884f017e0472186cd55052b1774b2280eb015e00242d188070d620a5451486e91c6a41042e284ad01ae406428b91cf1a850a5607582952c8a168c403830d080a02bc2ee888b2d42281a529c00f076a2584a86807713ca55048999326940f59544cdc5f5122e3ffc30dcb47167227a45a645a38bd203ac14a80af061a203479685e90b4a00240c681a70dc2168c6bd82f102aa162c30d8c3f27220b1c8288a66911747f42a084be8fd347f4a9793d6861b03ac05780eb052a1e6cb2288010d620c3451484052c9d0c3607582950f365914202830d2d4238123cdc5412cd10c3620281a702160c34b50854126690c362f496550f36367c6f6830c8f3706340049518861b367c78e830d167510ae71e94e318890a5607580af05290d363978eae852b0454b2285e91bf903ae2f481b90bd237c41a6964507fe5a642f081a7111603ac0ee81958146591440388010bc2110c192842b09d60b0c61f855f0afe12442ae813f02aa16cc3b8878f0f2e48ec31382950e8a365c25886ed017e06542e593cb0fd106562d981950b260b16a5c85f0832b0654a28886326ca349a0eec06f0152077402082890db60b12075d645111637c40d385e10bd20d3403783ff2d321e6c35380a30bc2110c192842b09d615fc2ae94f71336374c0aa80eb1b851e6e05481dd00820a243988e0f29f21e6a445cdf1034e59142f492b5069a01bc1ff9699076a222c37280a913831b942218325058651dca45833d1db24922372c1dd00820a14144839128ee0cf4406820d0dca386a445c34d0bd2) (ReplayFast.packedGroup 6 0x178c2628a8b0e1a1fcc3df80292be21e1a716c5e31c4b0404ac6426584ca0092710c68b096536ae3718daa9c3b096419193e926a1386e1c882c105f92fd607d802091ef1f6c5fa437b86f623dc5474e1184c252da501c3e32162497450187f692cf0d544b34d75a0065122663c3c71ae91c1e38383fd0f7e1e8c6634e0f84be4d8a706c4df0ac626920e4c1c7039222a24b9c3d512e538163a683ab18b537fe3c28b9a89fb137c27e4d71879235c49944dfd86b20fc26fcc77b1729104e37784129beb25a42624df196c21de45ad4ded97c61de45e84c438762310a517c3b903b60af41b18a2e9bcb52ecb584d6983b640e46fc8d69143d378e1e494649bb757b45994dd39bb22e2a6e3c8b306451a4697b814a86630f141a582b90d220cc23e1c34b05721f0a6e1cba71bb237062938bca9b7f10140254dbb8d123ee41b18b449b3b0af41834b47970e10345a34cd18ef633426cbcfcb1fba11cc74a4d89974605245be4d8783662cda6bfc12d029535d62dc93ba8b3f1d341aa859e9ac31de49cb4d3f97a234d65f3952517391a0e19a868283430d940d04d318b861d8492a4d178b96217c43088691ffe24644b893852b6617ca40ec3cd0efa2072477c7c707a6380c457877f0f0623ba478c3632a1d0b9e2f382e70e0603f4478833b1b9133061dc8d6698b30ed40f38c4186c2142a61fc3b503ce0d8490041a187ba0682159c101040a0aca541d00910c253720f3c1db0f960ee46b3825f07c60af40c6948b03ce079416b854326b235fc6e4498b877209744c58a82986f345c6b348ef904223ba3dec82d0f792a4e21a8a92986b21944fb899500fa4504ab648bb821e22ec7f548499036212260fc7791c0524ae1d283c90b964fd4495847f116a3ffc8048c592d8d306e0808705098649cc35982ae981b07543628f3a97d75b74063881e880f40fc4b290032b42101ca0746138c2617d2496c36512592c3e052812895f30f24a6d4aeb87be445a574c5292b312b8607c8207055d2b5e1b0804a94db314c42f4a6582fa219252cd53d1819294e5b0856d16b1294606d815b2b15270622189c08db71b6ca0f4a47835e2cd251ccb330ae22ca2501c67b28d907a63b1814f03d10c961ee8795061a2aac1b0925d0e1a51b20bbc17d02ee0c924f8cb6d0ae22dda4f2c5e92a7127062ee85f89337073ca27497387a62c824aad21d177215b45d8493796de15b45bb48df8bd22052445c57f1881120626684808bdf17242f74625880a18920eed19d03b90be617c8d608fd3063460d47dd87ae279219bc239066d1e1e3e68bea8e93011434b473f890e280a37cc48713e11b960378d868d9f097470546b3a34229b2357c23d186d189e11e8c3485070f7c141426b8f8a09aa2f7c5af0bdd187635b87868c0f0ec4aa4438d87322942083c38d020d168e23189368a4757a4290c97710da131e9c29489281d109e1f480ff084d10ae2f48810884f1c0473189ce86f317a44094323878a536a145c3b90d9e0c8c14581e503ce097c130837886630e844b343238d9e0a22164cb6125d22d4a10ac5b10fb9077e2ee899f2601077689f882881d705f43ca8a38808b17a40dc85dd2c8a01142f4810f2c2e30fa06ed07b03be531a041cad1279a2b0a022c0dd01d6020c2719645008a0ed42ee805703ba15fc510844320e638fc25f872d0e5e1bf437c8dc12a82125c0128e2103821e3c844852283bb54ac05781db06ce1484054844d00e6551c1264195a012109a06ec0eb010659140228057032a15fc06e419587b602bc0ed83670a42269c0bd80a881bb138c02b8dbf1b2a110c39780dc81d73cb4041819502fa28842f49645076a011404183db0bc2065420281dd1c7a05f4075880710022b542d9967d0fd20d0c3b88e03042a2bc4579874d15d107760be8a211c7a05f42f081dd06610656b22804501060f6c0ca83230afe288422189612a8e34fa0cac2c901d65914022880115aa06542d996850ee2020c2718ae10647020c0c68a5885935914022969901d6157cb3e8d95014638da0cac3cf0591020e2f481b92c8a0f6c2f0818d06460654022880701d60ed42028abb08561cc40418475098e58fc6848a470eca1abca45839d09d2097c2d184890aba075c0ba951d1ae9168e23a818d073a097ca4585e114ce155c6ba951d03ad131eb228045032a0c8c20283db0bc2131c02b442bac8a10141ed804500ae54dc2f081ad08561cfa263d5090b450c8eb228045100e03ac2634195832a3cb2137c58b1f3d088e7dc8fe6842b380c1918af2832b59140228215100e17a4111858b23121a9c13785e1031a03ac20284c700ae028c0ca86072942307c35994e905e10656b2283db008a05f40ca44c78ed22b44482815515f23bda137c4552c8a03ac295821f1aca2c3c202824d03b62b543b48ad1120a055457c93cd1dde09bc77f4223ac8a201c07584050446076c02b84c700e609046df80a90a43010c50f9510898f03acb2288070446015c20284c71ba61cc434e862709d253146dd804121a2237a111cd650445131e6b28405049a076c111c76915a224140aa8af91e010856b228801008903763598520808b0114b2285e9042a088c27192b507fe131c40687c90b86037476c861d144215fc84790728c3b17748fe92b50986294c3f444c79bda17748fe94d50cf651b46234427a64a))) (q (ReplayFast.packedGroup 6 0x18c05a827719da03fc2f284c50dda346c07f85e5098a17143e4818d0dfa14146e3837f19e502d61e280ff0bca131437680b51a372e342d98a2d170215845c140b58bca03fc26084c50cf20e8c0c6875d0169018e67680630b8a1f242f080ff0982363c2268d1b0d160b3a031c5e1074609dc6768113033a063407f84c11aaa131422580090dda35ec0318b5101aa275c72c913f0962025c09449d781aa1b84b5789d69b7b0eec7174dbb8ace2dc2533d0711c851c1eb35814d0272487a37ec6fd0f0e0dbc0e8842d182d0a2e6f58dbd13d909de676827707da17a4145870707fb17141dd85e707d21f2c0c680ff098a33cc1fe8f47208236ea383c28b0e0e09da145ca67051536f62f383e901fe13044ee8d552441299eb2382768db7159c8b682ed08570b6c5e8427787da17a413b881285c70f1440b427784ee0fb4215428b87da237a130c3e90f9617041718cf284bf13245dd40f187724c3c12f86e104c23d6406a86db1b7a275c2f383e905161e8c62292b11cba03c42418a669cc705ccb354a3387d238f41868a330f2a05f41a383630a81348e1d08d2284ef0eec2e28277031a03fc2f2838e9cc317141c782769cbf097c05e4e5d988a075c2ae84eb01e10a662ad8128816b179407f83c50226067426286ed0532018e2d983c504b20c8c37f88b3116a224472d886122a25aec05a803500c50a6e16d8b5685330fd44598fff0c822d92031c299053607140314e5b825e22a43e387c517cd392605f8e378fd25672717c76104ee204a6e6c7792d09015e2e283bb059e09dc02b838f153301048a545ef83b60ee417f923b027e1d142f748178b662a6235ac6b5102d09ae1d383d104d5370e1c582ac85df4564177475dac461e1c6b542d587561f1416a42d18b8242cc89c84ae859b0f1c85788b3116a400c0d2875d034509ae12c86c50f8a0b44166826b25a1340e992962299ef10b425642d18f8a4dec168957704e927be65789ee80f301e42614caf995e37346cb4caf88d611dc23c8e88995b3a54b2c84651d1527be8ad8e928f3701fc0c1475fa3fa1e6c26146d38142026c01044bd82624452130c0d127dd083e1de81db06ce32b465780d104c20afc107426186ce32b40ed923b097a1d643af8261004a049c9bb934c841f054cacf8761195a48ec0e682c101321b4c107934c90930ef43b0959f06021afc015827a82a300340a840e9820210e4157406380c621240744005800a13a606a8e34863b03547174005800a201c5d38d0309d20f24002831d077609dc3a285c50dba567c4038bd7178216dc4f78bcb1b8651a467b4dc39da238f26e0c5b713df158c26f932912ee23cc4f794fa9a07001440381ba99ef340c22743158dda0c5200ec70500392fae07993d2949317744bdcd8f0d150c76002880716ba2e145d381bb12f600145eb8b9705720f0c1d387f917b61f1caf6877b1c6e22cc18e80fd07ca573c454497b800a201c0dd897b09d1277607f8fb692f72e146e18bd689d300143fc8bda881f453c2584005800a2f5219ec1010bba13a207bc361057a5a7435595590ce227da002c0f7035e0012189c3e501fa06342f28feb1b8233ca171c3e901fe3edc724817902e61a2a0f6c74f029256bc83182e281ef2d74597800506260f640f68e5d0f922e5c5eb877b075a549488e8c3b2ab62f2c4be885f10e656840ae89dd0522044c07b8bc10b6e2faa189ce5b03da33dc5cb8bdb16e60eb45eb86ef04b2174c7919085081e25ec189930883db00141db81ed057a0d8419e8e5d273a34c447b85c52b72217c5e083ad0b6e292272ece5b17b507b60028e5b067a2f6c9ce8b8517ae2d140ea8357076e397452d81ed080a3cba72ecb8502aa2f040a484051de10cf60028e5b17b6174c1ea83d716e60eb412c86ef210a1fbc207815b12f60adc449829903ea101419e4005800a2e9a72dc7fd037500165ea800516b913a675785ab09d210e272cc0ff0bca13140ee84c09ca7393c52e4e518ec2558a727c5c518d137ae07f8a8497e303f471e85e51fd613140bc817309821a2c9438bf1095e10943f84dc787c203fc2f28fb7098a05e40b984c10d1607742594dbb8f9217140c685ab077603fc2938505098a460479584af0e7e04a2634c42f095d0bbe8a793790969001600285c50f9236ec1778b2f031a03f41f28c690bc232866508dc18b56152c2604c6981fa31a41f285c50f9233ce2f28e5098d338f45ed8bcb079217942e794db18d21312177cdbb000a0e8c6798b7317b62e5c1778dc699e70e8c1f68bdb19e62cbc2e78dc09b7738b40028dbb16e62cbc1e294db116a1c1c43083ed170a41acad78bc101d638dc1b48dea9b77171472780050f922dcc59785e707d20c8c45c882f1b7639460c680ff1f6e16ac67591809b77179c0c685c50f9216ac1dd85c517ae03fc1ae8a8b0a0a1bb43f9870d07fa16143118dbb0e45393e1d18005165e2dcc1e28b85179617148358bd707de383445a8bc10b2202fc724c7e9095d39166c78d1b8bba3abc26081dd089a38822c8c8612dba064c2c88d1a99e72dcc4568bda8fef050c67947078776177c2e287c9150a363c07a80fb0d16008425984af1d4e014436880530e0e1e8c3fb87db2d0138de5cb8b7306622e12542c5df0b8a1f2426284c11b1e2a2c226868b09663a9c3df87a309d250945424e3194b6) (q (ReplayFast.packedGroup 6 0x23e413990a50fd2137429c815b1b92269c06d80d703ca053c428808500a909ce47c877d0bce1ff45e38d6d02b6372406d827305762d2a0b3d6470b621d242e485e70f9606340b390a50fd20a3430d8bdc851b16c426782010be61afc48c88ab2939059e2f487d10b621d242e480450b0a0bb42f8891910c240246fb9493203a502c0fc80bf027e1d1435f828d02ce07dc7b042bb86ce0aea2f7c0572c8e59141d987fd080a17bc5678ad3157a24e43e283b104b225b44b78971111e20c451a949303a604fc28582ff15860adc1e588ae8bdf591402b87fd2c8e17a42f78b6317c62f7c2d993c7099e3fcc43093c301b624642e485f5125215c46aa8bba8bdf179c3e5818d0bd216c42f7860b04ee42943f489290c373e1448c886120121b02305c5ef0c36294c2b6860a8d8f078cb3746c19bee502c05f8c2e8c37186c5b186c717bd186e2f7861b0e9635f4a3984cf16bd186e5ac860ba52e2f0a2f7cbdd252e2d82255c55f2ac258b2251d3c516bd12065d68ba316aa1c845d543538ace2eaa149c77d160109ce44d889106a609cc149899c886f159c6e6435b8b962362178c2f11d550aee1d981db0bde0e447038a3b09560a1214dc7790f0a2bfa0fccb9b25ee2e4a0b3ca29169103865ac92f916c1015e02b80e1077606340d780ff0bca39841bc412fa14e2e3a070c05700c603841e985cb0b6606bc5d58bad08520ec437687ef12ee40243eb92f70d7e2e8cb1180c116aa24e45d440e1835e2eba060c18d0bca1bf42144087ab3e2f22036c5cb0b6617c448c9009145a1f1c1d881d90faa2684659405780c6015c14d812f05761204036869705360aec721891910c2021c9e38ad4810f0a6c15d8ad517c217143e485e5031a133c5d78b6507b638d482080bf212252349e0406d92222b542d98e4312322184804835b17c2245c7ff89230b922ebc4fc8be717922d941d88df729261f543eb84df1a4202fc01a80c1027e050c3a287510e8e1afc3608db7051a22542518b9f0c36182c41381f9010e03840b3843700d9120614d82bb0b6612043b0959f0d7e1a5c7218919123a2184446882f0d920eb412c93c7032e2c1409f827503a6101418246c98bca06343c383bb14b6567c36880250d7e1d8482087c919362b9c63d84cf0e4a1ca464e86ed0d121a1c6148c8706ce0c24507945c89030a6c15d85b31222390c48b8919123a3ffc430900911b60d6c5f08ad517ce2d941d88df729261f543eb80bf027e1d1435f90cf2b3a0a345de84150902186a1adcbe7278e24e458b42bb85da1b2448880ed17cd04be2d983d3025e0aec1768a2d1c061bbc1ad874919191bce5168e030dde0d6e3bc8bdc857704bc1e985b305761d8482086972c5e28b470186ef0ef2326215dc4f107a6172c3e385b312220d6c5168e030be21bc437986ef0ef21dfc48c90091a6e0ec40ec87d513421d52097c3d30b9616cc09782ed057504be1e985cb0b6604bc34b86c9145a380c9e286ef0ef22c4a364c5e5031a1f2485284e70abe2372097c3d30b9616cc488835b145a04bc9e286ef16290d6e48885650d920d6c16d8ad28d9316cc4e58bdf05b62eda14dc18d04ee011414d8b6514162f8456a86c7899e36bc9e3429b808a16cc1e9829b14a628b43778b5e85370f4c2e585b305760a6c6b242bba78a28b43778ace85370f4c2e585b313964f1c53689e484ef35ec00480b59116288202bc0570b66018c15d80b5122209dc2e48be707620a6c721891910c240246fb87d7017e1afc8598bc911b22f92270c6fd25b2131425f89690e65015e2f2818d0dbe015a13bc3d30f8e1c5c2d9891109c20ec414d8e43145a380c0ec89190de21bcc3bf8276853715842b2829b05da1b842f2818d0dfa0b6c6d1882109890a6e14d8b5889c324442d986c91c061de45f140b58bca063413480571222172405a8be709c2307c2b08bc889c30eb42d985c101da390c48c886120125b7461987d681db159416d8bbc816b06342f2826900ae244407680b505da04be1e987c704b20eb42d98e43145a380c0ec89171232248c37887850d8e22a443089a111de04bc0cb40b592221724b4980b481db0f4c3e3818d0bca09a402b89110b9209641d685b30dfa12fc27089c91c864f1470181d9122e1dc43bc87850d7e22a45818aff25b20adc1ed8361035603b2410c009141d138648884e10d93159c5f144e18b9216cc9e28e030ef22c6215dc5e500c60634022805705321b2415d8a5316ca16cc2e58e03279a1dc427083b111b231c45328c7689c331e45328c7285771b240c685e50532011402b82bb17ce2b5499f8bc8857709641d6852b0b661f1c2e583d30c0e28b470193cd0be24f143788773122e246445488610332065c0618e5b10420aec44b88a709c2236456946c98d922f9260fd3c515a91b260c685e5053201141e98b610b96181c9e28ad08c0f172c6b2895514da4f1a14ccd7b0dfa321213bd00913421f5431b86c8816b4f14569406384ee2d9c13b806319da181c05a85c50bce0fa43e5818d01fe130413089dd19e616ac03f817309de1a2c3088299095d181e0318ced1bd609dc3038062902f159c60f463f817e433a303cced016b1f2c07f94a9016a098431f8b831702172430390ae8c7f0f1466796930b92205a05ac18d1af635545c58b8717022dfc857856b0c7d018e1e2827719da) (ReplayFast.packedGroup 6 0x567c3b08a5b24aa1afc3688db7060206546da9141002e099c01587dc832b0f5c1d9820b047208340128997285e06e476a93fd025101b6036805704e606544008807165a17342d9842b0be2245c48c886120122f4431f8df72816407405f86bf14e2523c6c9463f88562784872419580ae09cc036863f0d922cb421584050b9a16cc2f88919076606545e846c989d21d2231fc05702c209cc0368b2d0c7e2d6c21586c9179910ae2f48aa1085658b2364c5b30b9a17c448c900912722f4231fc5b30c7e3234b1782290ffa323a31fcbcd0b6617a43fe8bd313d208a44bb8aa12c5a0d6e430863f2db9038630581a280db01b41ad827301c205841e8880107360a8440385b30bba17342f889171232364c2c9d00917ce0a665e492f717c903860b0839b05320f4407082a085330a642d880e10226286406d8eaf0dda36b45f089f901910a66070839b07a20a64150c5cd14160a844aa42999432036c34d8eaf0b661bb46d68be681c30f442e687f7053203842af89551aaa54f406d86ed034a21c4449915114a603546d8878b155103862ee87f70b6617342f493f90be24ef406d891902b63abc6aa90090b161b241d880e112722f0c97b8bdc85331fdc3fe83d10b9a164c4aa8d5501b60694801891705322f1a2c9c7fd0b660f449fc80db1d5e355437685928d930354b298db08b2717342d985f1123a20bc5ef8be311fe2eea286cd17032d0d6e02b8f2c854323ec6aa4299985a2f8a036c27302c2015c150806d05310c962af963d00c628e2036cb3305422004192839b166e58f41e985cb0b661c5c7018dad279a17c43bb87730de22464430900900da0ebc28688d90e8a26a46024325900e2cd214cc04500ae17a440085dd256a0a64b1e832515b22fe45258c1c864b015c2ee8807100217a402292b505320c7658f8b3516560d6c59b42a19e5a2cc4150831d0b662ccc58f8b3501aa0df42c98277163a58f459582290e964bdc59b896b064a20b4a1c8b248b270d9c6b442a1863a2cc42d982a1073658f41148b36854309a42d987cb075a1fdcb1e8b33166a1b24595875512ca25ac6be874b11b202fc44888f50992164c59484fb1aaa54f420a80db0dda0a8486f91510fba0f2c59247f78f9628f218ec5c50fee208418e8bf690431fdc2e287fd0f92177434d8d8f01f603d434580210966393c374963d17f6205e2d982288fef1ff459882590d36036c59b85cb192d1d5612c894712711d1e1d885cd27f24ef42f8906f0c1505661d881588e4b02dc0104721965215ac59546c9963e243c59a44138d8a0ebc20940e5899e20d2064c5b307a217349de93f90be201840728919201203221cdc277073628f2064c90f01911a6e2ee87c90b8a2a1472246918d0e1324394461b8bba4e3a305c0611afe065a1b8c5cd200640ac2fb81a5089e313c0ae83708c0f1fe46de45ef875a5b740618197006a1fda0b0c16116cd0dc601a881e82c3015c5bb8b2102c22dec4b985b3086e2dc41b889db29124fe20b0cb7702c227c449b8dbb05b639445bc41618b66015c59085cd16ee09cc1d985f1123205845b482bd06c2440c3fe8b7882c316cc02b8b210b9a17c448c900910c226b41e693bd27f205740b087fd0d222de21b8c9f1276e24da15dc4c90d0e3f72139c0572525018e2e084212ac61a6c3ad81d10959015e031805704e606bc5b5427380ae2d9c02b82bb04e617bc1d98abf16f62dd45bb85cb099e16cc9e185f3169e245c48c87491ffe218421b92e906e22da40cc82bd06c202fc8818e3516f117be5ba8b77157e133c3fe8b791afa4a5c5b78b4f0e921724983820112321afc4308e491c750aeeb2382bb035e09ca15dc05704e60aec5b3451b900e2de215dc80716f217a4403851b125217242d88b7716f636ec15d86e11c864f3448c8b6906c25b3a28dc807031a2de45bb8b7b0762172c13b88d916dd0d6e1d7835a85772afc9e28b4e84e7015c0318b6a80af09cc0d7805700c62df2078c5b301e109ce02b8ac104e6015c03182bb0e9217245be85b310022e1c26785f3123221848048b890ffa2e2c97b8df728162e0405f83fd8d7e38da139c0570576018c5be88010ffa09ca15dc05700c60ff43a482bb15f616cc40b8af685771d2415d8b8d07a6146c2f6c5b31395146e2f68cda85771d2428d82ba8bdb16cc21b43fd80ae0ff45c68ac10b962e1c29cc87516a10ff602b806307fa146e4038b7c87fb2b040c685e9171a2d4415d85cb07a624a49e282770c0d0e362d8843685772e245c68b8b0517159c3bc8d7684e72b045c38b51252e2e2a0f5c5ed03d6593a0b3c9192be903c62678ff280af015c0318167035e16cc5d5827316aa03c45d28f85122e23e41f489dd02b603fc2f3826109822a4c5d14273835e2eac2f483ad04c20a2c5d183fd174a2eb42e488d881e317a4078827285170fa414542618f9606346bd826084e713a440a41678bde015cb2281670b661d242e480451e922b442f8891910c2402413987fd15a509ce2f387cb031a4bdc6fb940b159202fc35f90a50fd252720b3c5ef0e925914022805707660fa40c681670ffa0af41b08c6318b230fc09f874503ca053c28d838d134d07962e482ed0b6617c448c88f322062f8c8198bc682cf1d24022945b02ce1724b2385e707d21f2c0c687fd0b662f8c5ef8b9d0ace3e143be84cf122e)))) (q (q (ReplayFast.packedGroup 6 0x1f1c1ea9009145a5a143318ded1be20ebc0ec87d513421b0c31b86f483c30264b23852b039616cc0af82cb002e081c2e685f1123240241048239090216cc2e685f1122e400cad0940f00c20f5448c88610746277c6b783492b72078211cc1cb02be081c2e682090b6607a2104cbe517ce2d9453b8bc883d30b2c0f48016840f0c7459941e98b9a17c448b8fff20060f6484a8519053e0a7475741e1972626ec2f78b5283970264403809e829b0f5415040f38bd62eea066c5b10762143204fc15f252502662aa81e10bd207f40af82cb002e06ec1ec8405029a0af404c80f3101a03343b08d310abe12ac141870709ca48fc04f40f3857a10141ec83b301e6081414188f11b321b1c34180f981f21882079c2bd07b20ecc05e83450c7e1fcc3c687932af61a2c01b802103d214f2066c5e90596005c2aa81e102be06ec0a68099057a10141ec83b3101a1d8452d8d3126960c24102828311e204fc0e591a304a6414c58780bf182616cc1624099857a10141ec83b3017a02641868a890c1e1c2411c817e817b098c07980cd017905362aa81e102be0b2c00b85e903760ecc1ec8405067a38b40a6409f97d62b843458021085e053c04f9678829b07f4406879d14b60994a9882091a6102660fe880d2b3e1d8435f802b04ca34c4a5d8303073a0534131802101f20264103858f055d0996acf86bf0056296c1c88e1b01e603e40918e5283c3155416580171c5a0cf42aa815f0596005c2f48813101a0ecc1ec84050b8a040413286952bfe26bc102828311e248440f090d12695099608085e10b8a1e7414582090c32187c160420981d210e4104826485170a2c9c59209053e10e48cc942e8d2b0af41d992550eb218fc3cc82131b6a26548a2463f857a0ecc61a4623932a55b2160c1cf0582266c6f28302867b0b2c00b833d1c5a1552307c70f0f22289219ec5e903fa15541658017101a17142f0833d0202063c30d868b006d17ae0808d548bc318343078daa8b374ad413b459398ae3552145c2af05561c4438583910515163e6aa8e1e8aab17a40af81b88a670af457580070601135600394d887af4cdc48c43cb88c63f5a1c6cd9f1f1d0c4e2cd84b28317049c9a380d3031504be0978bae856b449c6ff8be4855b3c742998fd0851723dc311427380e6029a0afc15f0596525c00b4267875a16cc0cb4239a97607a44de41538f92054a0afc2cb002e17a40af958f102507860f095a5143d083e1c882c108660ab20afc2cb002e3fac0d381af02bd07f63e587c91019057e16580171fd607f41b382cb002e0ecc0af852b07ca17a413381370472563c36383e5031a20343ce87c90ec20e741819121029a35e41c58187041e082470f943e84cf0d9c1d982bd1a76081470582af04c64a7c669423982be14ac165801703fa0d9c02583b307ca2abca0c90d101b204dcac78303232617a4a66880c841f082434f825283fb10140fe83b30596005c1f285e90096083c6e4880d1a62567c52d8e1a841f0b2c00b804b03fa0ecc0c685e9041e0af4698880d1e8e2a54b389358841f057c29582cb002e012c1d981fd068a061c03e804b07ca17a415583911a62083a0fec4050596005c7f5815f0596005c025852b05da17a42c283b307ca07f415e80f726c24514574951d1eea540455d41fd955e451409bc391026d057e1658017292e057c0d7869703fa0b2c00b85e9041f563c40641fd8596005c08785c50f921784165801707ca063465041e38d2a15520afc2cb002e525c0af416584ba0ee48a1415f91be1f2416580172c8a054e2e2806d97e20c4a00bc27300da17240b0805702ca0f5c15e836103c6005c403815307a207f427881e5122e24648018e6f10c2068c98989f917ce058c0af814a83fb08e448b89191cde164a0f2c5b30c7d054e5998b3505162cda00bc5e9002e2032099c5670191005e29585e90266005c1b082bd07ae2122099c52b07ae0d840f2875507a217241768133122e390a099c7c906c20af41eb83b30a56400c0d1815b1b6a219433f92110f3236dc18094bb0c3e0ad40fe815309aa083c09941e5857a163c0f289170bd507968018e6f28ea2b520f1c05700da09cc0b287fd02c216cc36481e303ca21ac31f41e582c201b4139816500ae1ff436481e307a20d841d985c903464c4c0ad80db1b6a219415e85e31516130416b86c723f9078e1e88361057a0ecc29582ed0b664ef49fc815b01b636d4432962b027e0ad40f284d50e8a0c040f18a8b05ad07e68818b3482cb09cc036816100ae099c3b9838d07a234d42d881f909e21bc4a9281650f762f921c6cb33164a2cd459b83cb07191dce40387550b661dcc2b38777973654945f2477387a217242f893bd122e05947ff8b9929da2e7a3aacb3116662cdc2b388168bd7172429585b31c8617cc0b784cf1e91163e5988b3315722cdc2678567271253b2133c2730ffa01b40b080570d920f440fc84f10de24b4c0b29003122e099c31f858f0b6217ac40e8be28de326ec5cd8b9d0ace16c43a341f98a560bb411c85b3277a24640b2900903f22e72364c5c9166616cc59a8f850762246446c886120122764595463f8b9214ac7c285f113922f8a133c5c9260e17cc2d88be2847357d42e4852b05da17c42d88bc6841b170407d80f50d1631a401041958f96178c2d5401786c20af42e083b30f92) (q (ReplayFast.packedGroup 6 0x2cc43c587df252e2cb43fb8ab885a716cc03185cd07a21ddc1d882d316a22e245c3890f11b20782169c77707620b4c5af8b610fb2579c3ef8abd16b21fdc5ad42d38f8a0f442e685b304b21e34362893912ca25b44b788a9111e20c413a82d31d611e365ee88d90fbe1d345e18bcd28e61fdc56747778b66178c0318bdf17161e140728ad3040e1fdc106877709891e2e599828f165506962e683d10be206940d1855f14a225523c2cbe3051e2f1a3bbc5b317a22f8c1478f85178e2464168886105891dce56987df15a115562aa8ac08ecf19d41a147618b9226123acd3b52b5e322a3aac86119491d1e12c92e685270a4c58d418380e2060a387c12500051c2642f9003034a036c34d470782922d02381c5c50f920b3c2f08a488dff04044fd453780da06ea00ec705003a0404947437985c6018c29b82e300ae018c1bc8b8b062e2e1c716840b171914de0d78b7c86f30b8c0a9805685c70b8c3ef87d1061a0d4a171c3790b9214ac29b8e2d035e09845bc8bad2d260b8a29bc52b0a6e098417645378b8a0fa42f3818d0b9203fc0ca8fb7098213740ad843514ce14da361c0d50dd20ef48214379835e0de418bc317100e16cc37f806317160ec403185c90d862e2237fc31710021bfc18b880717ce0c5c40385b317c610dc1ea8a468dff0c5c40386c9861a1f7c1a9cbc513ce079218bc31700c60d4c5c68b7d0b9216cc1d187f917122e2c361c8d91f0a279c5c04353862e018c5be83c90b661bfa10bc217061a1f7c5e28b33196e079210bcbe3166a0f1c10b43178bd206eca4b83530ff20ea429586c70d921fe42d986c3062e57d40f28bc48d832dec31d8b7886a7172429586c106a60b8c06082ec86a72eac5d783530ef216cc70145978fbe2f7219ec407179d058e0b1859706791bfe21b8b888def2f9c3ef8be48453158411446f5970e102c5c546f1861a2f0a36dc43716651b265d687df17551b1e5b88b790fbe2dda361c92310660f14341912b17c51b065b88b6b16f637645bb4695802e015c591447fa88e11fa341c3a9123222f44914317878a0c5a10bc3a90b660c5a0fbc1f7042e3d8a33dd12b20424e4a331c6e12c46275a325d0d915b518fe0658bf484731e1411c420f87ce083a0f5c21f03d518de2e08e2081ef0ecc07b44fd8b6a13f2240c5e50901186e020959a8c33173c9b4460f8abe32ba303c39f12cd05de1f081768bef2554acb42078b82081a0b2c0d102c9178607d861a8b1f063462440178596005a28cc0cf1cbd032e0658e0e8a1b171452a4501831a353a23fc3a508fd12ae2da8da689030634507442d90c240242164407a5fe101a216c6c118850dce49c837305f5051e52d8421297a1aac25041438b9a372c0ac83b10b5e03347118d17281e56840a18147103e37da1ebc3a907ad10ae6668c6519950f5e2d7814906e10dce073896486e317341eb85f0868b192c3b3433d87aa4fe42988c3a864b56e44b2431da41233d218bc5c90ace2a5a186cda12be9030e4bb886d1232030c2f8400b8f8e0f1c2e683a30b66455c37f83f5001605140a088b3116a400c0e488610bee069440f96ba85f717342d985f10452031a133c35d03ba4602063c9172006568448c88610b660eb413396dd018e04b40afd0030f8e0f540e4815e822f0e143c387bf085a1b8ca7d40e7a0063ffc061ca172b41002e08b87c7074616cc1e385cd0646378c45986ff0332400c7ff81c9028a050406185f7034a1fb429880e7001647a208bc7c3074628ac08b88b2858b02fc65242c1899e260a150cf1f1fc214bc7ea428fab5e218448c856d1b662692145c565174909961d08dfc847332c485342098e96316a103c18f09ce06520fcc32327d2348a0f4c0e329dd07864b2896f200620c40d190030f8a06940e4860a839710e408682b0838f0af487741178b66045c1e38371038e0c5a0afd5a1103e503a0aec5011b51053633d953282970bec147409f979e37e45e94063813e018c1658dbf002d026659685651651018e0a580990bd205340f080632c5a1b6c16d8be280c705340a5855f01320b2c00b84e300c634ac0ae8add0e06177c85e878b0f221e8c1c586f682bb02640a5855f029a018c2f481e102ba16cc0e58571174224ac5dd415d813220042f48099029a07840a5855f02be05745998be316c22f942d883af039658b45e78a7d2a4a40241b98b9a839717a40f08be30b62057c59985c109c6310c290415d8bd202640a681e10296159c215815f0132052c2b381cb0ae20b2c00b83d9076617a40a681e10b82157c271806315ba2eec0ae8b91057a10341b99667150505762d889c509e20b2c0ae801683970c94596414d8132591c0a5815f2c7a0bb40a68a0a82bb0ec43bd955b22ba30ec42f860a829717a40af81bb013220042f4815f037607e42f480990396078427882cb040e057469f85b102961ddc5e7415d8bd207840ae8be317ca16c40f442078b660d8415e82cb002e0ecc2e685f1122e2464adc910317cd05762d985e903c213c4165814b8b9a17c448c88612d064ef49fc8061040e4f340ae8be713f2052a103c9bb0e8e2e720fcc5e90132072c0f0815f166607e4b238b3683f3057c59a85b10b964f3404f85f1164a0ecc48c82bd06c207e20f0c8070c0d072e04c871702be0b2c00b829103960784b2385b3040e304c2f882091232) (ReplayFast.packedGroup 6 0x3b40648baf078a030c5b2886715aa0b8c6bd8bd2819303b40118be70f92002c0c6880717c205645b280c9004621d46bd876082b3002c0d7802317ce2f942d9800b00ae1d247c282df123103b6011800b00ae2f241478be4819306bc56a40c38016008c2f486df1025005e0b395ae8017002c59080c300163cb400b80c90b6603b408bc39b165903b61e986da81932c8c1e985cb1656032459a82cd237a20ac596896518a61c82064cb2b164656bc42f88611ffe24644f495f516621c0c59640c382c6002e796800b0192045c07685b102260e6c0ac8b7116ea0dcc0618b4f2012340a0acc31716e205841cd85211b362dba08bc0c900163cb45bc80ed0b66058408984e907362d3c5b8831701862dd443082fb194a159405f90cf16d903b60b08b6f05a60f5cad78b711bce270442f40c981d6002e796800b0192005c076839b022e0c5c4ea833d1705045e27885b10fa20f4408b843706a5045e2d88bcd1366132415d40ed8b9a005c0768317022e2e045c18dcb02b2131a08bc3172bce045a076c017022603b45c38b81136a050a076d5e701da045e4e68407178903b608981170de103260058f2d002e032418b8023171a2f4caf38bc90b820b6c00485dd1096363c10640c980163cb400b811300462e345f089f92bce03245e480ed05b6290c5e9400b9e5a005c1ba822904be0c5c0058bd1276e290a005c3170226201c274870316b62e0c0058ba484bf3cb41ba8229002e0c5c1d58703177e2e0c1478bce845308a41d385b306b62f445ef93b704be26ca1adc5b3061a13a45e68b5b13d226cc264897706b62eca1d3c3d10b6610dc00b8b890b66030c430852b194a02fc867962d07a216cc3794229802e08a41d383ab97a22f1c2918b8a874f17143e480170bd20e9c2f085dd0d36363c06d80f50d16008450c940f095e21cc212897d270e54e21d3cbcd177e2e0c4f494a52b5d08a62d983a7170e08a45c043a78b660f4421b82d317890dd6796802306ea2f9c79683170e060eaa1bac01700460dd41d38be7061a0eae0118bd2874f005c1ba83d10b9a008c5c68be717a62f2438495ae86eb008c5c68be117ce0b4c1d485c517922f94198c5b300463e1448c891d10c220bc0cc80bf0966433c35f869117790c3613b869b031e0832146c28d16450b36595830d1645030e2e680c2837b008c37b416380462cda08bc5b107561f1c1e885cd1c461bbc2098977210a26840b140eb96f6008e03180eb0046563c02b4023837a38b407581610d2a008c16685cd078a045c0758b89137e11fa166c2cd01d62e2a166c7f9022f018c08b8e2d022e03ac166958f16450b360ce81bc8047008c0758b7c822f03ac34a8331002e03ac0b08375022e173408983c5136a2e1c5c585b127760b3208bc5cd0662005c075816106ea0f1408b84e917122e045a885af1a590dd60758023002e2df2198c0eb00ae06f2169c56107ad0a36af38b2a84c32464210842c834b563c5ba40eb834a03ac1468261022e2f12130c1a5051a03ac2748b6100462eacad78861116a0c8c7168b7682cf21840b341a5834a0b4c130828c85bf218465280bf1c690b4e0d280eb051a0de41478deb177d081e1478bc2822f178c10382d3041a045c26242d3840e08347184217a78a2d52075c2d3051a0cc410b80eb179e579c3fb8bc481d70a34169833101d60eac01185e90e9a4e4c33d835512d60dd444c82df03a60fea10bc379042d0cc60118bab0fbe579c5d287f7174506f601181bc81d703ac716828c83434f8c4a540eb834a008c1d4828d06f20b4c3e280eb03422eac5bb8b6106622e6a0d0c7c5272625944c481a116a903aeaf38023074e0ff42cf83c50d8e03ac5b743fd978a03ac5e743a7974603ac5d242d3834a0a341308784851b008cb2241a580464a4a0d0cb6b0e8e2e3a011c0231c5a3cb4ac780228267400c0d040f184ba0ed4833837d1bc1008e3fe802281cb1e1c6ac8e14804703940d780f1008a039409981a5099e16cc48885c900ae0ea42f9891910c20664ad780bf051a008c10083fd17890a3626785c90b660ea42f9891910c2066405f891d105e2f8c3c285c10fd2433c25a8bbb0d7e30520d2c0e500ae03c40228594826703c4022891101ca015c400859717bd03962f480e502660584af38b6f037203c43e580d506fa05846bd86c6826717a4a40828d01ca005c07885b302661d2406a837d034a2c8c4da8b83171203242b68277170106960d28bcf2bce09dc5e241a58f964e4c4b2896f200622c40d2878b1af62cb20d2c5cd0be617c426482d3034a0bb2169c7cb1af60aee16d8bb282671b2459189b502662e22146c0e5002e03c440087cb170e2b3caf380d517860df45ee87df1af62f32072c5b3002e03c440083dd17be2de459a8b8b01ca2b4c06a837d01aa178c2f4878517c609dc867875d22da2eec2c49317057503c616981af05a6015c07883a70bce06343e58773157a579c5ac87e904ee429448885c905191dce169805701e20e9c3628def0bce06343e595e7159236042cac77312210e9e4008b5f074e06bc56743a7900251cc3a68bdc81e30b4c02b880117be2d8c5bc80f1035e2b4a078c259074e03c443a93c701b616542e4885f1b922f44973817d17390b4e400877705a605845ba8b79169e1b1c69e95e7157e1fdc5b7477780c62ccc5918b35163e))) (q (ReplayFast.packedGroup 6 0x3294ad780bf01e2045c09783cf057228b445486ed04ae16640de41178b9616cc2f8891920120584486902505522eaa078c5b300da172c2f8891910c256bc65289171ffe0ea43e38141006a005c00580f1025e0f3c15c8a2d11521bb412b8599022d04be0d78b2481e316cc03685cb0be2248c4198035002e03c49e68a2b175503c600586c30b9616cc2f8892310662e3c57c8b5280db01b400b802317ce579c09780f1179101b600b81410b8a1f24005802300da2cda0a0c017022607642e6800b052216cc1d483710be205140a089171232057c3aa41d9806a005c2e6811300160a4401185b307520dc42f88145028224644fc968310c24fe49de881f194906f65958b350b824bec0ec4035802e002c1488113006a172c2d983a90be2245c48c8861194a56bc75881450282057c7ff81bd035e045e05f8b2b1666045c29589150dda040426190cf14e506f60058291002e044c01a85cb0b660ea42f88917123221846528eb1028a05040af8923106606f41718469174a353415441bd9bb62c9a076c0d520cd00d600b80ed006a008c5f380f1025f16cc0058023062e390c1bc8be112322cdc4309009196e3294a05890f175e02fc35f906716c900d601a801681db03b400b8035004603c61cd8bd281db005c01a85c50752008c5f28023062e0cc45f040358016097c0118bc917a60f5c2348b36802f005c07880ed0b9616cc2f88919201200d409782c9121a06f4568412f8b9616cc2f889171ffe2b4c5ce93c5214e1d245b140358b9616cc2f88919124620cc48b8fff004600d40b090250552085c097874882c32eb45ce834b055103b600b816101d903c600b80f12c890b260058749076a26e472140f1875216cc00580f102c2172c0ec85f10d7e24644309009194a243405f8ad120ce06f69e28b6082c306f43a4802315aa2f94ad58b6481e316cc00583df01da172c2f8891712323ffc4308ca515a62f8c05f80c516c61d240788915042626c2076c02317cd020e041810f13a5020e12e83b51a4e084c6b5847501d9005e16685cb002e59142d985f1122e24647ff8861194a02fc04193c50592002c3749066806b2b145158ac2802f0b342e580172c8a16cc1d485f1123221846528eb1006a050416988070b964f141db85e90576128c26781610b362d6a0b0c2cf02c10b4e2e585f1122e0edc005829102be2ae4167c2df00150b36167964505a60b3216fc10f0a090b4e01187491c860ad45cf8be5123641041a787bc859f591415d82cd8b66008c56a8b65100e184c2678be08577002c2f481098f921ba4076c1090371005e00b85b3001603b42e585f11232248c43088330752329475895af017e081c48281d9204a4a8435f802716b2419c6c44109831a0f7c12e83b520ce0e7406b80cf0586042459d802081db005c12f82bb10d225c40118d5117cd005e07685cb059a0b3c00b8e43122e3ffc8538b92859b03b42e582cd059f1d242d985f11232218475895af120a4f145ac42cd99da14ac07685cb002e2b245d193c516b2002c01185e904ba41049e4956b1c1648441b28e09274503b6b228807059a218448c80ed00462c441478b1a859b097c15dc7490b66008c3ac8ad484bf008c00b8bc8845322ec2c7419b80c61bd20b3d2d91771058658f89f316c103ae1b2946681932eec2058bb681870e6c5e840578e0606fa005c0c300160634064805704ee2dc202bc00b0186015c29580eb0d8e201c0cd40eb8192066c00585e5018606340b380eb02c20aea0acc5c10dfa0564262416780160de40b340c98336030c0058057059a03245b795e70a35032606180230192044c3a482bb16f50326061800b02ce0324114419b81d6172c00580c300ae066c0d7825f059e1d2402282cd16ea133c2d985f3122e3ffc8538b6908a21b1a167cb4f10ea2dd2166c0c30016015c00b8b6e84bf002c0d78166833703ac061800b00ae066c5ba8b6b0b66097a15dcb4f19e22daa12fc5cb0792195a0cdc0eb0186002c0cd822915de2bb42058af28453015c011842916d61bb4360419b8186002c0648379157d0326061800b02ce03fc0648b7082cf030c55f40eb818603aa0acc4ad25b210bc0ac416396c62a7c5dd40c382ce044c0b180c307a6002c02b818d033608a413b825f100e244212fc5b3086e201c0f289e717c508a608982290e92201c3c287532bce51cc5ac42298b6610dc00b8bc48337059c06183d30016015c0c6819b0b66272c5ee8277086e2f320cdc5ed0335081ead78bc68337081c5ee416782c6030c1e9800b00ae06340d785b302ce09dc565843715a1059e1d485b30596241456481972bce217c5698fff13d2201c56741638bd2537c06183d30016015c0c6816302ce0b8c21486ed0c8225dc80491bd0c762e9413b8ba282cf002c02b80c302c60f4c0c68ac52bce1a0c6618ac904ee1ea20b1c0c307a6172c00580570bd2058c1cf88ad02ce0b8c21486ed0c8240544bb8355069621840cd80c12b5e2f120cdcbcd0a4e2e620b3c0c30b96002c02b839f115a0f4c3e385b315a62b3c36f82cf157a02fc12c819b089d058e02b8ac5175a0b8c07f80c91749058637086fd25b2368c755815980121202076c023141617d42678d25051e34e2064c7030d35030e06180230016015caf38bc90fa2063437b827717a5030e0058057031a008c5f387c90b66) (q (ReplayFast.packedGroup 6 0x35425892b129fd025604a883d11ce0cc21e9c493008e480a1a3c46f07a5086623888bf20ca0bea005c7c90776359c1f085db031a1fec2df82bd0c3e185c35c87992d96567c2d5909109de0d041a3801906c60862002c00b00090ff6005895e87f7002c4ab422b801608aa121c00b04850f5e005844887a7002c26d43cf801632421d5c00b28a90ea60059382874f002ca34437980163d9a1bac00b14250dce0058ec086e3002c674435b80162cba1a9c00b16b90cf60058b728663002c2694317801634ca17dc00b0ae90bb6005857885c7002c26c42df801615ca169c00b0af50b3e0058cde859b002c5e042c980163412162c00b18050b060058ba68577002c67c42a9801631b214dc00b17090a4e0058cd4851f002c66b428d80163362145c00b179509860058b9684bf002c5ed425780162f52118c00b17b108a60058bd68447002c5da42178016325210ac00b191108060058c9283f7002c5a241e58016308a0f1c00b18c107860058c5483b3002c62e41bd8016312a0cdc00b18bd05be00584d682cf002c268416380162b320b0c00b1a5d057e0058c1882a7002c6874147801634320a2c5d31331050e2c18524828338041188d448207040c2a1412f879229a208bc791298503ce3e687cf004903c63248d4a81cf304495840cda07a17f2064c0d523fd031e21092d90fb6147a061c0c304463ee47de87af1fd9030e3a289211f723fa43da8fbe813327bc30780991b2e11bc7e7409988f652b2049c1191db501e683d8079211901b62eb85aa80c70f2499440458ac643e427e4035801607ea011c4550125007614d8292802f09741dc898b14be0a12005c063006a007418b801700161bfc5c1401d806a008c0d7801d008a008c01a801700162e1c1bc8b7d1706085426485eb16fd01160118035002e002c0a98b8a804700742e580230b6600d4089801700162e1c4da8b2307aa01145c583b1028656dc0f0893916a1011601a80170b66172c089800b05221b0c5a880c705f617cc2648b7f0bd62e0c2b38b888047026400b80350046172c2d9811300162e2c5be8b8716461b0c1e48b5129b60bec55288b301ce13247ff8b83187a2dfa01ac01d008a01b42e580c3006a005c00585e916a24f1c54f8def10c22dfc35f89190e0a4b64a9e86291701030eb2280170e92011416485610aca2e0416d8b7e808b005cb228035100e2e2a01ac017170e011401a806d002e4a5c5a84045803a00d40369645008a13c43a4812f059101b600b8554808b005c005801d0b9600d43e885b1018601b457a8ccb008a10ac267811718d5030e01a85b1003a172c00b85f112322184a4980c3059224149e28b50818700d404cc7d1003a005c0cd8b7c80db005c2b08749170e14e42aa404595ea32fc1608cca806b16cc00e85cb002e002c5c38b8b0aaa133c43a82c116a22df40228a0504522c8a011c023171900760118b8d002f03c401a801700da002c37f82db003a002a036c0f10016005c01a95e70dfe0c5c5df4017806a03c4036801701860b6c1cd800b00461d8406680990aca2f342648a31040208545ad86bf01da0a2a04cc0cd0226002c5db8bb306f202640648373174256dc5ab40cd80461b32061c0352bce03c4005802317922f0c2e580c3177e04042f58eaf17621bb42648a310c7608045ac81411745030e0788023006a579c5e4811300160de414680cd06e6102c6c495b716b100d6078806d002e03cc01a8bbb0aca030a01ac0f3018616cc079802317ce0de401a8b3481e7002cb498bc70ad603ca0a0c6bf01d904be2b285b30b96002c09782db176e0b042678117174104be29585b30b96002c2f48bc30582133c4ff81178b3a17ca01ac0e7006a433a078c06d002e157c00585b301e2172c08b812f0e9224440a085c109c62f8c16d8c432cfa24642f984cb099e344429094970e0a29620a0c00b0bd235942fb8a53278e17742218d5510be17e4087963c825f16cc2af852b05da58b45f185c104c2079208bc0f10b960a3c2b385710e92244408b812f05b61d34b3e947316ad04be56980b502c5045e3c28ac916b21d4ca3940f18046282c56e82db17cd01b600b8117025e0e6c00b8117001601b41d4812f01e20f640118bd3179e05045ca81af26722cb20a0c117002e58b4005806d100e0ea409780f100462f4c361962f0b8a0edc2af81af165a4e740a3936f1686040471440f18016157c29585670aca0de4078962d1666549407381671736217c08086d117de57fc260850d098904be00585e905da17ac2fb411780da0edc00b812f100e1f242d981170b9605043a4815f0b8a05142e5874902be3cb40c68276828b157c00580230bd217dc2ee84430b2654f46aa8d8f001a1c44087818103c50506011852b0ace0ad47a4816f1736133c71341178016008c5058add01e21d2408b412f80da201c3e48017025e172c0a087490b8a057c0a285cb001617a46b28a530bee4f1c43a961710be2704598415f959605bc43a962e828b138c796818d1c65050609785cb00da005c00585e90a56159c7a4816f10ea04245b0412f80da0edc00b800b0046282c56e82bb01e2045e08b85cd05be2cda08bc0b500462b2c647887502dd03c6011856717c901b6b2285c50f92002c2f48536806b217c16240178016005c01a814100da1f1c2e585b3075217c448b891910c2) (ReplayFast.packedGroup 6 0x8c20a7c1b50297013c14d40e9853608c41a98c0d04ad028614786c5170d015605080e908060152036c5bd00d903a61ef932a80ab0154050c29f233501560a580110d1600dc07483df14f6015470583df055629ec0da8005009e04a430d80a1008e1cb453586352cfe0ff42c585f707ae3f9a02ac14b00221a2c07481b5000a06bc376804f024a0a9c1a1815b02fe092c02a86370962055421284310d5a1964112876d03d607640a78707180d015612586bf0e5a29ac89c81eb00aa13640f1417fac3e453c1298a6b096103a61ef825d0026073453d9043050a193c4f180e88297052c16180bd0041052e08381b5000a06bc37683df009e0cfc1a08205054e0a7c0ad8ebd073a29ec3e58007070e053c16e95a9029647dc31281fa829f0b14842828c829718d412d8352809f0f7c56b83b3057a0d840da8005029e04fc0a589f710ca0a0c108804f053e06f43a292c325ba0d2c3128127008600dc86891bf14f61d8c174404f829627dc109804f10c9052e0a7813f036a00141b082bd07662b5c1ef817f04220cec0a58beb0512085ca28874529760084173966b0429052e0bf82050422053c09f81b5000a0d841d98ad707be1fcc14f81bd0e8a4b0c39b92dd069618d44068625044a049c02192510296096ca288216837b081410882bd06024fb4299417f829e06d400281af06c20af41d98ad707be543c15782ff0fe605fc94f91a3132a0c0440687f30e5e1e64129861103dd05fe3f983df2a1e001415e878f0aa2151c40682250e5e06f409280430556098c0bf41bd893e06f432a86d685ff0af41b081af029e013c157c6770f2e55ec8a0414f835e0d841d98ad707be053c17f86770cfe0abc092867106290bfe1d982bd029e0d841818737287a0dd40da800507be14f41c582ff01f2571218ac2bd0f2e19fca8782530c45053e1d983610a160dd44fb88650422084c4cb87dd053e013e0da8005057a0d84abd83b315ae013c1ba850b06060bfc4cb89f7127e1f7419b9471053a04a2027c1b5000a0af41b0957b035e0ecc1ef8beb027e45040bf951d029e52ec027804300a200dc3a2831513ee24fc1a586252d3a04a4079829d02950d2ea2881e2862b0cec2a885471a1206f624e81bc851306d400282bd06c255ec1d98db510ca084c0f6828905fe04fc6a494510d7e1d1418094bb18350bfe15e83df06ea142c181943d2c56265c3ad853c85130d8415e90ef036a00141d98ad707be03dc12b81fb04521b14344808f1f4646fcac841ed836a148a0efc36705fd05ee1278255065a37a20bbc88100ad05d681f822881831f441fe945080af015c060818d2bce09dc16640c1862a0a6a02bc0c10696015c1da8feb021e0974709817502f61464934802080af08c41ed8315031a1f242e280570ffa4104374899f27924ae40ef87150ca654f4144858b01ae033c0eb8501188903061a98231031a1f242e291dd09ba0c54060827702aa0a6c16685b72062052443188f504520b843a78cef03da098427f855f0bee07ec0bb8415014652d202bc80700ad0d2ea6f80c187ca08c40b181af058203fc71e83150536005c130825701820d2c15c905705990f960028162875300142644315862a00d40b1801704ad0c5618a842709910c56264801701fe0c5412b8d550cc50c562648017062a0cf437f8256862b097c18a825906a50c5626481af05820e8c07f8e3d07520d4c1308429062a58d210cc4f504310596371898c81970e8c6e78990802f149c29185b9002e0f1406593bb06a5005e00b833c819706bc06582c081a30d8c68540cb8a4616e4291801701fe1794203833d0d7e0f1465140178a46063471685270bca14d420887110b72005c3ae829b2bce0b3200bcfeb07ca0974613807d0196063400b8165077203441a484d5004114d61a985231c5a149c2dc93bb0792097a293c1af0581148e0028230802f3fac1f2825d184e01f40658165002e1fc405f83a9089d101e06a84c12c4604a47ac8487080d102e20586b08a43146c2308e988a3714341e5847708be3a3a1e5c47b08f20f2a16bc2d7067d1436656965908fa119c7e9450788c60cc2281c3b91b3913f68fe8e39093d136e9a2901926e5136609f8d4889af0f24994897911fa18642b185cf09be1de429a8069105a25dc479850725e613ec3dc835106b246b432f845b1385079e3e581e72ca23302269c4e309d6055a070c5d101c113462a195db0041133e0d8822289970f1c8029312828b16040a24293a52e095a0f2c20103aa0a4a0ecc1d903ca1b149b981e2899300d40b144c7a016502a261d2d9152107762eb910f03ba131225ac5bd153647fa251d3dd250e443a17cc2f902a911fe306955c88d304ec1ce43a78f6e0b4a1cac18f01f204340068377806e265c1cb838500561afca0a4375872a001c17f42e7842e1d2c10042758b9e325a07ec37508920b041a4822906aa0a6c1d381bb000a08c42dc82bd268203f412b82750956328c16686bf1cc618da13ac3c507920cf4173825e81fb0014118845106a616e41d286c5121e4eec6a4896d06ee0f1409f888f04ea0cf40e980fd143e382a228c0d51ad11126160822902c60d5421bc035053510b635382528703001440a41bd8a06094cb2781bc81a30ee41ce8a5d14be03441c0442b87d2273a209c5b91c09102e35590ed28b90e061c09534880f))))) (q (q (q (ReplayFast.packedGroup 6 0x6c400b949704ad089624d894f0315088e1ff8403073907262b185b907621d2c97c84df12d625bc47a883109f6066420a85768317062c5d082230366088c59481c9044608945438bba844b202411141c990062ef20d5c06d098201fc1bb41a987660f6412e947900960434143836705560bcc887418b83162ef411181a9078a07240d541a983522db20e4c7fb044503861fa88b30f8a07242dc8989116a218480180e1099506a61128a9d0351089611182250bb238920d4c18b177a06a4594422583162ef20d4cfeb021e1c4c9b8922483170a34144818b0792088c2dc88670352289c63341a9844a062c144828d079216e44338bf30352525c640418b83160a261448bba8317062c5c88bb904460a3e4c785c68317062c1e4822307da0aa414783b9057a2ee415788b3116a3ffc4309009265237dca49940b203a274405f813f0d7e1d1428e96af060d0abe2ff8b3e851f0e941e483f5051e2ee2154cbb9145e0a3c80f8026851f062c1e4822307da22cc45a8fff20124ca480e89d10a3a4c42146c18b158d0a261d1828904462ee440281a90316088c5858c0b0ba6334468c8b9119562b8c45985ff2bda31342068b868513088c2ed818d0b7e06a40c58a0d04b60a244028b0b19563204a558d008513088c2df818d0bb6096c50687c90352062c6bd82630d7e1b745858cab190203145204263896a12cc251923484b71f2414441a98792088c00485bd035206342ed826307460fd445988b51ffe218412d8289a0821ba41de8e35095a035c28b84da84c70f2411181ab87460fd40d588b483530f2411183a307ea06a4459425b8446175c004818b07da0634506825b13a2360413185b72d762d5c0628ac684c70e8c0c58b0718fa24ec654425b87924ca45dc42398bb606346c041d7885e075a0d5c7811775062e0d58009099e088c2de85d7044a2fcc06484e901aa1b9c607837d0f0222d48578bfd020235cc30a818a844b28fc11141ab8792536c45984cf044606a65718b288343259497b41878356443a0a9c5b72d79053614d81490599051e1e383511aea4c2a06ec153028e42eca42814d065601f48468153028e42ec06e80f90132532c2a5818700ae459c8d081a100ae478c6b981b8834325d47268e5708f235720c3c1532176037407c81470a960cac0c39167234200240364187865601f40a68a0d211903760a6832b00fa42341118a0d02b607d419580dd177a2e441a48b292b4221bc44f83210ef62ee20a6c1470d0205320a9c32b00fa08f475b92772a66051a08bc73304ad03760a3832b022e177c03e945b01ba04e40c04117828e045c0d392250aa2054c14f817682a70f9c3f982b0822f054c195807d028e045c0c08139031e06ec3e5806c822f177c19583dd06ce508408b92c482a710141958368828f0cac0a392b720f6054c9129275244a01f419590ad030a421c20296512c31054e1958153030e06c40c2418782a60cac03e837703421f240c3813900d906860a38ab7065641eca4b818482a7054c0f587d12d11054e195910b002e06120a3d0bb065607d40ad8349044a06a424f814702a64a9c11290bb0352127c0a3832b03ea056c1a48b91177a133c0d9823913a1051e0d090bb0352127c112807d065642b40ad825b028e06143fd823703ea0d24a2d84cf122206cc1318cdd19ca2bf467185b9186226241fb8c6f14f232e2131c34904c634545868cfd074a256c1e183f10636320c45a94911989098e1a4877d06422274804826319fe0ec42dc87d5121e40fc3eb874518ea32f435f92fc84c7227c45b85c6828f0b2419582cf02b60d240fa81470efa0c8444f88b7080a0fdc15d425b865601f475b908f26b24a9a0d0c25b217606a424f8225065607d40ad83490342341c6708d110efa0c84450889f10e622dc12b87fb1a2634446708d0725a6302c0d98cfb0762252a0d0c25b217606a424f8225065607d40ad83490ffe0b2416781eb028e20043be82bb06420e940d0415382a60b2212dd0bb0352127c112832b03ea056c1a48bb3172208e45de4153859e08e40a941a9a1760cac03e823d2a2e189c0c295731d6e24940c781390362125c00b82570b321ccc1cc81a91b51089685d832b08aa03e411e8924810708941a9835b02260634041833c844b044c2044213880a3dda0a5c3b52b7e493c321814a842340944bb41bf84c206fc0b1843704be1dec0dc834f00ae1e742028f7c83cf1d1409f81e684030ecc62041eb84ae0794118880729bd07961f28230839b00140df417587ce10cc6e1414baab226aa07cc50d0a360f2c2908e8c809f06d4027405590323ce2027c14b035e0d6c027825f00aa1dc488e8977201205d4291404f80aa1fd43f988010f2a1f2c0e681eb009e0f64201820103ca097482a935701f20ce20f2d61f03f61014312870f079e4d240f24201800a551432486432b7e03a607481fa81430284154416184021b140b041ef8e5e20320f5c04f039a076614d81fb06ae08a20e6c1af06b60acc9ce825e837b3e8c38d8fa482ff049c30d84b1084202b202ac40500a9053e114829b04ae495c1a9405580aa013c0d781b5000a053c0de82c502fe4c34154417f851e02840bf9225051906f60a781b5000a015449f930d03f608c41a9825724ae08a20bfc3252815053e40081b504be06bc0da8005029e0d6cadc896502ea) (q (ReplayFast.packedGroup 6 0x9741da83d90739007e0c7806c800f02ec30f800700a64684073801f0caa1a0404b8089025202fc05c907b09060bcc11b80810d66074c21080d50d1612a48a782c3012a3cac3ee80c309d604d409c8a8b0f320d041bf83c113461d14a3580ef1f522ddc0fc8b6081df2e8c5d28baf1b822eaa061c4b723c502ee00380532342007c32a8681012e022409480810d66009434584a709da16ac25b84a90129022600f808902c648d404481630bae195402985bd000e468407384830172007c17982370d02020435981d3017600940778ed9159e200c3fd87f3032a436427680c31a3e2bc458c8b0315ca1b1470e40ef8d02195405d80250112058c2eb80530b7a001c8d080e7090602e400f82f3046e020435981d310161cb4259806d071e182405f84ed0186347c5788b0303f22b9205dc08902c6175c02985bd000e468407380b920f6007c34080810c3e1adc35d93e1000e130c1618139044603bc0db40b9803e022400380530caa02e48d08681012e020425481292b06058c01085d71b5213b441492348173007c044800700a6468432a8681012e02043598095053e0a9405c80bb02c6005c09480d5017a06ec8a783b314b902ee2eb865500a6001c8d080e709061acc179801f040a025414f8681012e0204a4291ff087201b43a084ed04461a2ca0d89b7036d02e6003865500a61acc8d08089003e02541528681012e02e405d812902c62b3c2eb880b035a06da05dc0b9000e195402986b32342039c044801f012a0a9414f842105f202ec08285a10bae04f412b82c710b104168f184ed087102ee040868b02c62b3c4059497036d02e600380530d664684179801f040a025425b80b923c6152c67540b9800e014c8d086550112007c340809702520c4c05c409581fe0ba200fc01f0caa014c00391a101120a9c04a829d0d7a1a0405d802481ff1c6419081bc8177043408084ed017301b40b14095803e0a8c00380532342195434080970952129408792231ae60434276813b016614f48a783b3036d007e00380532342039c22180b90d7e001c32a80530d66468417980e70112025483d80db0d0202040e99223003e03d407f802109da02cc01293ff02ca453c35c87dd01762ea45aa8b6b1bbe2eb205dc3a301762dd45a78b79198e2c8205dce1d16b6132c58f401f800e014c8d086550d660bcc073823701120bfc04a8681244612e425d80b90d7e41ec06d8483010207d40e98111003e02ec082937f09de1ce43a08cc90186088c58d8ad915e22c0c9818e1d0dde2b9443d8ace8223058c06d8021022213b405981b302ca2b4c55e8abf272a2b1205cc0070caa014c35991a105e6039c04480950d02020491184b3016e048c01080b32295025622a821f0d02025c2de84a509761ccc12b8719012a0362049c54b0a9e36a2044c00700a6468405c914f006a01b400380532342039c32a8681012e024c05c914f022a044c22a82f3043e1acc0e983130d7e045c09582bf027213b425d93ff004a1ae411181b7033a043c83d830b01122d7c5d48e1d16e902263b780d902361e840448f1502d220e208bc0070caa014c8d08681012e024c08a808100420414003865500a646843408097012604540408021017602e48a78113036e0eccb4687dd285e072c83d40d99cee39ec38e8e7e8173001c02991a10caa1a0404b8093022a044c04086b301b202ec05c83131ad60a043a0839d2d1a08740db40d9a3421a0404b81150102008405980b9822a12ec43d84b900da36a412b83210e321dbc08d8e7a8127044c02991a10d02020432a8007012602dc01084a7286e488c059c4ed097634a2049c00700a64684073848308aa0bcc11b821f0caa1a0404b86b3071a024c18d87b7059e001c02991a101ce108400380532342039c76e82c91e2a018432a8681012e39dc08b82f3046e024c241838d0d660c6c3db8455043e478c0598605126624d484c884105da48e429585311de64e047cc40b3800e045c02991a123c6039c17986550d02025c24182c909521acc18d8237043e0c840f9927b0596024c1c686b306361edc08980d901663b7473b8f1506065ac41f68ef306be27ac01780b9114507ce02986b32342001c32a8681012e0b24254831b064202040f98d1f04fe09e418a411780a6468400386550d02025c359831b0952175c08b84b706410b3e167811905b90c8638c871d0e3e3eaa18dcee11cf604647c84315896e0c0c8f1968d08d10c0e0898681010212dc0db821d03590bfe00380532342108407342e98e6648d412b4117896e045a164c2f3046e014c8d080070caa1a0404b80e70126120c1c68455043e1acc1648e771cf61edc167c4a9059e39f2164c2f3046e014c8d080070caa1a0404b80e70126120c1c68455043e1acc1748f911dba1edc02c82c91de648e441f8841213224d41d382ed0c0a13c427b852b09523e5c2538719096e4242174c2f3046e014c8d080070caa1a0404b80e70126120c1c68455043e1acc08c8ee10f6e0b762548ee3059f1c7c302893111ce059a049cf73012639c2164c42123610b16008801901590aee3ab931a81330264250818a84cf099c21c835c8567059c1fd88e500022c220b7c16f255a0232158c18d00ae1794270401d803a2b2a157c5d726d50aae36c81d101e6584a154ca0703a10a36189855681f3127c07c818a8513) (ReplayFast.packedGroup 6 0x122c7358f3500c23ce40e18db9043e33d411991fd24123cbc01e8ec70232058c0278289037500f6904832d23fa0f7c79a8541148a206412b873308021f8c4f68810800302347988f3500c210d4112803d0006000403886e51d4901c600080611e7201c42a0881904fd01c60308f39252a2304870865f00623c8403583368003018479c865f006201c4048892f20ea0cdc00090da8123087c0308f390cbe18cc018968f06d2015419b806900d63c1c790823d054e3cbc89791d880e318cc46790750b0a13c41af403d811a018421a82251e623cd40188f390a5615fc038821f014a02740518091015a233c83a92951d4a02dc01085dd007902b632f8324807b13ac01880611e72197c21a86330386233c46a9075126a0da438b80550e3e3cec86d803d1dca04c42ae8c471bba20343f08c568123018479c8ec714c21324467815520ea3b9401e90da80e300c42bf852b011a018421a82251e72197c7988f3501223b1c0328a61119a233c46b8ea524c201040568f21033607140b180a72ae600d4038815703b23c1c7728f2f007a04b41b5881b0616037c101419b811a018421a82250a563cc479a8f3901223b1c03288cd024e3a92056cf3900e609cc08982430e2e01541c0916f009e3ada048c0310a56018479c865f0dca3a9494a88c121c20c92046c03100c23ce42488e6b011a3cbc12a823303f5023601884911cd6120c799805f00c23ce432f808d0a5615fc19c88d311ae216c9308843015a0b8c048824f054e1a640bd830b06560d8c78393f71dca0144269885c812339ac02f803100c215047908cf503c2066c8dc830b06d60ea40f1874b1e7e0bdc772802f006a0242171ce6b1e6a3b1c08c8163048604a438f92a2815b00c42488e6b09063ccc02f80611e72197c295833911a2239c79a881904ae1ccc17184a902363a92046c0310922120c03092268063018479c80311cd60a9479a403180623cbc0308f39038636e479a82ff059e3cc47999187008e1abc93380751e7e02b47908f410f4a1cd410f808d00061cfc25c8a22811b018479c86610a561514783801b0632481a018c0611e7236e41a48f3505fe0b3c7988f33230e011c93380751e7e02b47a087b30e6a087c126865d21721a04811852b012e3c1c32683111e761e2438f890b006101860308f33011a39ac24a83331e6a0aec79881cb008e15f4b4b800286670234735849500c23ccc0e18db91e6a0aec79889450395023679a860300c23ccc16b84030d3e02342478f310066017c2048119006a3b1c1998337119e41d41a3834b0c7218f42788f3b23923cfa199c1c31b7219a4332866d1e823cf479087f3054e1a64409871506661aec111440da0ea0d1a204c0611e660b5c201821f091e3cc4019805f0122168c0b188391e7a001487081ef1e8219a419b4407a20a0cc2201c603011a0ad41d48815080a03dc797837903f50ad60ec922f1e5d02360308f3305ae123c79887170d4e0234763816f24de08761bf88d082df19943368f3d0a823c82046c71705ae017c08c821d05c63cec471872b21c23cf4332833680c3122415a8e6b1e6a0c0c03091d31e61018610f91691e0e122404682b502de08fc79084030d46101c7a0801b1106216c18c866b1cd60c0c0308f311d8e46d44b48c2b1dc9101e15a8e6b011a12240e18db9114a00342eb8f3506063cc4511920288070ad473586730912244c79883031e6905be0e18db9049605bc85c42b5811a45f46dc81c302df14ec036408d82de45f4244808c82df0ad47638f3522d23c1c2448e6b0606046479891b5238e474c7728717043e05ba15ac48912d202366dc81c32a3101868b48f0700c2122410f91f3110a21041248e6b02320c0c0468f31236a3b9204fc2b5013d0fd61d18992841316d410443f1932a4f7452743e79da612ca1ebc1d506a50f4e264829a879f1eb41e5c30d053a1ca21e0c72d2a790e9e35f8fba873f040491a91ff0dda1c8a022c04525f10e66179828a871f1e54501438d91aa0cda1c3c6471e15070633b81c086ff239c0b3409188aa02421bac4550d1d0da622a86928663115419842fb88aa0bea176c45505d90b8e22a82e286bf115420b434f88aa10721a5c45508310d1e22a841a85bf115416f42d388aa0b4a19cc455087d0cde22a843c864b1154871432188aa10ea18dc4550c09059e22a8166831711cc0c5431588e2062a045c08b03150c4e2b7818a861b13340c5430388de062a17fc46d03150be623c818a85e715a40c542e988ce062a16ec46503150b5e231818a859f11840c542cb88be062a164c45d03150b1e22d818a857f11640c542bb88ae062a159c47d03150a9623d818a854711dc0c5429f8d1a062a14ec68703150a06381830c84ff118415940e58bc60392005c00b075109e61f084d084d70f8c16b4137871204da0f7c7f303dd077e1d981de846f0464283421d80660d1a0ffc0a50859025e079809683f3170c15d41f582422a62078c67501e107ce40283a88397191c1e941bd8362005a0b4c5b70bdd05461d8860a827b0e7c2c84137950204da09ac0d506fa1d7208bc01902a1044640189d0820b11ac0c540ef84d6095a073c3b10f8a211448740c3ad62488a05dc0bb0e2e09a423f8f4c817709a42079570817329fc297852d1e3102560ff91f305220c2c89240899e2629fc2988f8c80a7))) (q (ReplayFast.packedGroup 6 0x262018d1b11d49000e0f08003090e3ccc2498f390cbe01c40008f3700623cbc3db81e2806300e478381e10006121c79984931e72197c0388f3500023cdc06e8f2100d600c419c819b11a63cfc84c82ed0f563d0419791368073078400184871e66124c79c865f00e23cd40008f3700d23d0c0cd88d31e7e426417682fb0f5613c47a090b71e761c7c1fd400380e23cd40f080011e6e3cc40328003091a3ce43db86330f621eac7978f3f1e82498c790866104323b9417b88c31e761c7c01c821f047a0da201cc0011e6e01940f08003091a3ce43d88f3f0f6e3cbc0388f31043248c4772400380ca3ccc00081e1092e000c0008f370cd219943368f411e7a3c8412092631e5e1ed496e8f3e800700040f084971e663cc479a8f3700063a9401c80431e0e3d0c46788d720ea49841a380910c723cec927884680873cc4752803903c2000479b816f119e41d41a3834b0c7a13d479f8ee5008649f42574003800207847998f3100e23cdc0b788d32132000c78382fb01bf13c427a91b11dc9000e799816f11ae49844699099024e3cc403881e100023cdc04882431dca47dc06f86e5022e000c26485d51c7d090e27a82fa81bf049c82e40918002078424b821f15460904797918d1e410196798807103c2000479b80651d4a024479980df03c705bc0f188d282df01c419281e081bf00040f08f3100ca3a9404884971e6619b47908241250605bcac580028123078404884430005024610181e1091a3ce404880de840701d48fb40df80e207840008f37043e43540f1893280cb3cc412180711e6a07840008f3700720194763806f01be13d47728529043e080c2468f39252a41d4497831b26320152101cf3104860194763806f00023cdc0f080710072037c27a8ee50a52087c7998497154609047978f2100d619b419c88d724c246e48e0892706160a444b08f0681bf037c16f40659e6a02fc03881e101b63d4403282030005090e0388f3503c2044c38781251d8e0194101c4431e65019603284070641078e84c82ec80e314ac387807082e30b4c06fd065069501c606f800104063cbc0e282431e0e0374790852b0006078c0b88f330cce01c206fc1c504863c1c0f082031e5e14ac00184871e66037c8ef4171838a14ac0018f3503c23cc41398ea503c63ccc24684bb02e23ce20f1c2031e5e078400084351546078a139c1c504863c1c1018f2f0a56000c03780011e6e0054aa68ee5043e09248ea8f38848707840008f370a5e3ccc2468f39090e3cc431982031e5e4a449318f210cc214ac79a80030976015412142038a56000c79a81e100023cdc1018f33091a121c25d8f391e623cf402a87b70c66196c121c375047b0dfc498420383c2000479b852d0a5e3d047838203043e08f419d80611e422214035866d071908f60008f370a5e3c1c29591df0005080e0008f370a5e3c1c29580032ae648620f1c0011e6e14ac29781e301bf000479b852d0a5e037c7a041e3aa0e3c1a0f0c0011e6e078479982cb1e69078679a80011e6e070c6dc810505463cc46c18f3882e301540b841c58a56000479b82f3038a3ce40f187ab0f621edc7a08f3f1e5e07849218f21253e3cd400182031e6601ac01842038b7a19f4243909f095a41dc46183630dc907862958001038a3cdc79c87ab1e821ec479f929f05e6158c16684211e6218cc1af88c511ce059e79a805502cd07160008f3705e6158c29581c503c212342498f330a5a14bc7a08f070ce20b342e0823d1e5e1ed479f9281253e1fd425f41c580023cdc179852b038636e42de81c51e824a4429687a71e0e3ccc79f84850c8a175c256806d21b2187409c921906b907160008f3705e616f42b1867104063c1c2978f33091a12147358f3100b600cc1a588cb1086008c10f84ad038a05aa101c67100023cdc179852b038636e41018f3f0f6a3cbc197879f0e7a01b2101c6710a561cdc940864505d61e7c01285d90ffe1fec19d91b31a124b64125848d24a507860f180011e6e0bcc2b1852b059a10842e082030ce2090c783823d1e5e03f43da8f3f2502427c400833b03c1090e0008f3705e6158c16684211e6239ac019834b1196210c02d80232822087c08984c9056908f6175832f2c02147a101c0011e6e158c16682f31b723d04948877d0ef21ebc3d38f0704c2097c7978f3f0652191496c80e50a26273c3ed8c9e83c739ac0008f3705e6158c2958f390f561ec43db8f411e7e3cbc9218f21049e33d402e8b41011a10847984189831233d20e2c0011e6e062c35087171e6a00cc0b388e511d241d484c91b706963cfc2788563038a02720f0c24b2365076642194108337197c3d8819a80c30c2c19d8060838b1cdc17682d30a5613c494087fb0ec9070621a80011e6e03e4323832111a6426417682fb0f6a13c404e8f3e83370bb4793833882af0bb448090e10641027639b809d20f104b627991b720ca0b4a06fc32f1e0d02b61158f40813b0ea43b5408d806618cc220840d107501868dc8f20807b1adc0e040018c060002018c81907f500060468f3100620004799848b1cd600cc0308f391e6a00f4497907521b5024632d807189763cf201ec071007a000479980611e72023479886331e6a00c425d88191e7a196c1b440719d8e00c40308f39011a3cc40008f33091639ac01e8a6f1e6900f601880011e66) (q (ReplayFast.packedGroup 6 0x235c4218039043e4b74a9e4033804600540e2828b082a000400194b4804700540008f3700623d040e280031cd600cc27882fb120243848eb8022806700f4011cf33000639ac0168f39090a3cc4019867300023cdc00a80311e821e9c79f87af1e5e012410f823f00463c8441d88390cd641d480b834b003647cc27a8f0706163b94098807f030206cc28840498b7a21fa01ec0011e6e00540188f410f4e3cfc0168f39000639ac21a91d711ae210c24c84250072087c96e88808073000479b801500623d043d38f3f0f5e3cbc0e280031cd6008ca00802f02263b9434b82f7226a1562018c02d1e72005400180011e6e00f402480390d4e1a8401881fb09323cbc40284210f6a41e479f4039805a3ce433881c30072191c21086ab00a216f402a8f3f0e6e34243b587fb07764a04ae985d51b1e0d8c88a850a80ab0124799802d1e7200e4323842100a200540e2803d0ce21aac0008f370f6a3cbc11f83211e42235c3369261012a2202028c015013a0b3479f874b0e9e08c41d4829a8073000c01c8049807a00b479c8015038a000c73580011e6e070c6dc84851e6200cc55880231e7e20fc322909905f613c4684809d0ff616fc2a69280807b00b479c8671002a000c73580011e6e087c0188f2f0f6a089c79f8f210c8a1cdc8d98731004a00f452691fc807b00b479c801500023cdc10f80311e5e1ed479f92dd038a000c799803d11020702018c0311e6600b479c8015038a00f432391cb1e6a1c5c10e8320807b000c01cc001093100c60168f39002a07140018e6b00023cdc2428f3100623cfc8db84f3118e426417d4031805a3ce424291b3006200e44028d08807346cc3228671156616ec94093d5100a0bdc37d4031805a3ce433887370c8a00940018e6b090a3cc40198015038a000479b809d09e20bec481890920ea210c1a794110c72044c79d84c90d961bea016c0150006000479b86850f6e1eac7978f41005a024400a80011e6e1eac7a0802d0cfa1ec479f8737000639ac0e18db9011a3cc43288421013a1d942de854d0ff61e62016c0010d0a000c07c4015800639ac0168f2f002a3ce412a8233169100560168f2f000639ac00a8f0700b6000479b80391e824a4411583111e6600c41768485120224247988f35202e215c4218033194e2a9c0b694111e423b94095811b023202047528ec700921c9201cc03100023cdc0018e6b045216f401c84851e6200cc09681711e7e13c485b84ac8073000479b80031cd60054783805b1e6614bc0ab4031800639ac00080431e6d00b60018e6b00023cdc021802d1dca000c735802f00623ccc0008f37007212140348f308073000c735802d1dca00bc0188f33002a3c1c02d80011e6e3ce41b98f311e6a00e49488091004620fc4209099126a0b4c18d84f70e3e015479f803d1e7500e60018e6b005a3b9401780311e660054783805b00023cdc17689011212215c42193f700e2008a016c00300623ccc0328f350072024479c80010132473479f863100d613c47358f3705660054783809305da14ac0168841126a0c6ca7e80550cc2497c790402d800639ac028805b038636e40119401005a04647528ec7094e030a049c0031cd6000479b82b3002a3c1c02d8909120e210c49a8023063600b438f92a31d49024610f8188807301ac278806500623ccc04880391e7d02460018e6b00023cdc79c82b3002a3c1c94882ed120e24d448089511e821974318885529fa01c6185821f063901ae0018e6b00023cdc0328f3905660b4c4819075151a3cc42108bc480cb000479b80031cd6010c0188f33000639ac0008f37090a3cc4019812d1e7e00e4278817080730bdc0aa4031800639ac00a8f0700b6000479b82e90a5e08ac1768f411202438419c865f0cda3ce4790832d047e10141b64015800639ac00a80011e6e00c47988499031500560008f37000639ac0188f3103163cd401980651d4a046c00a80392821005600a821f000639ac02c8ec700ba3c840188f3500ca3a9408d8ea120ee058a032c0011e6e000c73580311e62062c01981710002037c79b401580023cdc0018e6b00623cc40c58f3500ca3a9400a883f2132037c169401580023cdc0018e6b00623cc40c58f3500ca3a94019940102323b1c00a8ee500d313d40b840658316046c030d401007320f447383308063000c73580011e6e010c01880031cd63cd40e18db9023604647528ec7009a02dc03b8021027201b41144031800639ac0188f39090a3ccc79a803900023cdc11594011e8220e441e883f202e239c84c8061046e0bb41238ec68073000c73580011e6e00e4021c2f91e6900e610f80311e72191c0018e6b00023cdc24284211e6600e479082271e5e010c7a0832f23960dac0f990791e7e2f1427b84bd1dc9010e0018e6b000208ac79b403980623ce42428f33000639ac0008f37211e02b2018c0031cd6000479b86850062087c67a8233211e3cbc7a0922d04563cca018c03900ca24d4018804280cb00e403280031cd6000479b82b308421a140e18db929fa0c6c318862f1e7e3cec24f8093094a3cd484884b700a9019600180010d0a198432e8f211e82037412a908e8063000c73580011e6e0acc210802f005a00c4772404391d621040018e6b00023cdc159868500460164763804300be3cca021c4bb02cd00e634280030002) (ReplayFast.packedGroup 6 0x6c456783a500722e6402488b513220692024c5b910c24024950949329ae079c5af403997ba0a3c12b402996622a1c5ef400b8092002c01e8ad500522cdc0078baf17ca00e45f3804b16ca015402e8b8d06c616e4a398ff518621d143a58b7b00a22f24184810280bb2f94007803917ce26245d7405597ca003c5d78b4d00962d9401c8be7007a2b5462885fe80972f94007803917ce012401e8ad5175e097c4c48b8d145e2d341ac85ff116a22e443090091112524c6fb901d1bf604fc05f87451792140c6a081d301160a7c11a4039801600a459b8039021e2dea01cc00f175e00f456a80390746002c06d89911172213c025811c807300e40078baf00522cdc12f83a30016043c0258b7b132222d443096bb0b6e2f242c18a62807300f456a825f061a00e2024c00b00522cdc0878b9f0016036c01e8ad5001e2ebc5bd804900aa2f8418683a300ba22d445c884f023a01940258be680cb1e0412f405d801e2ebc6108be480ab2e7c0078baf00ce0172024cb7b001e2ebc12f8049144e2f9a024c25f001e2ebc1e18be506a2012c22783f50b6e04fc5e485830091012e01e8ad504be02fc06291ff0dd22d92005c06900962f840058be704be019401e8ad500522cdc2ed85bd07c206b40bc8173252e2d9468f80d71ac5002e12f806500aa0d240148b370bb6003c5d787c917ca0d441aa8359173e2e345a683e11c7a0af41dd9341035a05cc038800b19ce347a038c2bd0506081461b94bb01464a04806400b80522cdc0078baf00aa097c5f28351173e0f843e48355171a0af40c683bb073a38f402585bd001607741f34069801e2ebc02a8b9f00cf0d445f2404b8096019602a825f069200a459b85db001e2ebc5f2835106aa2e7c5c683e11c7a0af40c381ac809701540258be7007a2b540328b650b724a84827800f175e2f9c1d28be51bf629f45e4405d801e2ebc1d1803d15aa00a459b825f100a525c5f38b7b078a0fbc45a8861254237dc5b280bf130101560078baf04be00a459b805d16ca0fdc45a886100ce2f9c37483bd23fe141402a4067801e2ebc3f3825e80cb097c0078baf074620145f38be500ca22d485785ff12962dec5a686cf173d01960078baf201227846fd8bc880bb00f456a800f175e097c02e880528662f9a02ecbe1001e2ebc01e8ad50742097c30183f7116a22e40628c31252e218441781930b6e2f9c09f8bc917ca012414e830d15be1c9a024c42120fe050c3ed8dc4807b00a459b81b104bd00a60078baf04be00a45b2804909d22f9c0898781116a42bc01e4049833a012201ec03d16f500a60078baf00522f9c02e8cc717c1017602e8b7b001e2ebc0148be704be263c191405d84be003c0ce82af036d01560a98bc880a3003c5d7834906aa0d641a88b8d169a071c5cf404b801e2ebc0f98be506aa2e32014c25f005200e64028be08053003c5d7825f0bae00e45bd87c9078e16f40258ad5005217846c785eb17ca1a2c14e8949073d00a601c8b7b04be175c0258ad50202131438587110b7a0154028802900ba1e1c2728393070a0e5c3a187e50f3a1afc4d7808f16990176388843902ca33da02ac00f019a2eba028c25f179216dc2eb800f175e0e8413485bd2b5e5aec0cb8b8d017e04fc0e783bb14760c1c2578ec5161e4ac2025c19d0226012600781b68087175c262953d01b60c341e58c01023900e60078baf074200e456a8d190b1a3fd201cc25f100a003c5d7825f05220f1ca6d88b510c200e406d81dd23fe02fc09e96bb171a16dc0434039801e2ebc1e383a129b622d443088b31122400c5f28259052227e42658147033e0a5c5e98067050205a45e4400f84be003c1ec8049076a20240da825d17ce015402186bf1be600ac6a480bf04ee00e41428b8d05ca012a024c25f10162f840288b64801f097c007880b17c1003e5bd806515aa097c2de871700ba2d94404805517ce012459b83d101c601a405f91ff1d4e41dc35f81dd001e1e04426886d033e056c035830d0012480c08f84c71eaa15f41598e4680d754f46ee855280d32f9c6fb83f910d20c344b880b5053101760328ad504be031402f805c80cb06d412f405f84b22fb2028c25f00a2097c94b805d90122f9a02acbd300922cdc2e8825f076a20245f3805d07b2097402a80430f02036c35f86e710da0bf401592d314f62e7a02ecbe715aa2cdc12f8b7b18fe48da02ac25f00922cdc5e983d904ba015402dc711212e220202ac25d07b2097c4048be7076a010c3c086bf1ad621b40158a7b2d064c4a028c1b515a901260d9825e8087097c4048be7076a419c82680bf10da37dc4348971203a1d140218d87173e419c06b80ed076a0974143847504be16f496986970bae12b42c98d8f0352271c958404384be20245f38ad717ca1d345c6403d8b7a2b5406a803d0252175c4c38ea70982156c2628711026900f60808ad4807305245e4403383f60a6c1a982ef03aa000a018c2a1055a14c42968f1a805b180c07c402389521cc404c4015802a0be40c58f80802b39cc0828e768007000479b80031cd6010c01180031cd6000402d805d1e0e3c8400a80dd1e5d00560018e6b00ba3c8402f8f330d02016c783801500023cdc3da87af1e7e208c7a04023802a07140018e6b00023cdc0168f3900623d043d38f3f004600cc7988485084a108479991d70516)))) (q (q (ReplayFast.packedGroup 6 0x563c024801f0362274402885bd03921e0445a894300aa011485787e9079e2afa02ac29d0e2e012400f81b113a20bcc2de85e707d22b145d1830d0fd23f744fa84ac80a301445d581c905b62e8a028c04b05b60112025ca2716ed011602283c503922dba024c7cb031a015c2de806d0092012c6e4854b24b1012e3e5818d034e09143f9854902ed01263018056808b0e9452b40438f9606341188be30b7a010c5c5804b2b1e06cc5bc8bad0c0e011445a8f5510c2081a021c2310092010c08980448087010c5b1823117c61f2c0c68a33173a012c56981b3175a0d4473288b510c240c46bd8bc6808708c4021804983622b4a021c23117c601445198b9d03662eb41a883a3031a010cad688b510c201549ac82310b7a1f2c8ee80490e1a362a02ac05100861fcca9e404380a228cc5ce823103662eb45f18351074656b445c882f109e1ffc014830d053a1c9c376804280a30114025c1b10461011600f8bad17c62b4c11885e707d206343ff958f00522de402283a3132222d443080490d7e012c07290cf127a2d8a025c01f175a0e8c4c888b510c208c42de8bc7040e16dc8188b8b01962d8c1dc8a3b027e1b9c13d8952809308c42de92d90966529c5e3404584620e8c0c687cb053a0c34036958f16f2264445c882f0e4e1bb49ac92351102042c79440338b6e2f1a00fc033076a01241458229003e00140d780d504620d6c1be83b100960b341f58e0d25c60114130829b001604fc0278a2f06c236dc15e85e3287a41e4501404b800a08c406a822905161704b1189e11d4e1b544bb886d22e64b4c00582610bc61e1c28a401f809208a414584c90536007c1ad804b1002201c12f84130461012e024822909920a6c145801f06b60c7c13085d1006600a4264816304d2012c3fe810904be548c19e404b853608c40258082803f0124264829b02c608a4019828b031a0f6c2f28e0d059a1e1c02a8029003e06b40fe90a50902339c21780511019015637084e0806701241a98055067a09641148033000a08c43e283ad035e0d6c145805b00162004014890f0d8a377c02f896512d6074c05f900311ea017414d814f151e03bc97381fb059a09841b282d1219e02ec8ed405d800a08c46a492d3027e0804130405b809208a4019800504620d4c1d681af06b60a2c8b9820912ee27841664055809200cc0d7835b0516013c71682612a4a097a019c04906a60a2c02d822900662004403825f04621de41d7805506b645cc4bb8979201220b402e833d00ca1d341e940658fa61afc96c927305e64e6202ec0490066200412f82290516016c0b1805503d20d6a02ac8070462200412f949705620cf435f80b08067016c024816306a60a2c014801f00660f6c2f281ad1fd60a4c06d833d046209643fe827504bd00ce2e0816306b6132414d802904520c7c130805504621ff412f94ef2a46036c19e80eb00650156114829b063e09842e8835300521f44362814f146e203402a81fb12ca04cc19e405b80920d4c02482cd02c60a2c062822906f60f4a024c803001606d434b880b003e06cc01488090092016c61d911d12ee1e0406d92350dda443c21a95250b7a2b4c5f18b9d2a462de40758b4b0d1225041df830d02321afc96c84ad178e158c504405b8b9e06cc405802910122ae45998b3518124a5c7ff8b1f26524bac48a83b512e62c94376892d15ae48d44d5814b163a2c8c1ca832706ae476a024cded0ef22a1c599401f80b6202402d81b5036616f402e895d2432012409c84b507e2007c50a87cf0dd5017602d85d7036a06cc2de910f246a1e6c33c818f027201b40ca93e101e61c54753804907e1016e014828b00b60ea400287fd076e0a6c0b1825f00ba0cf44ae952329da0d6c4bb88612b5e1414166405d8452001495a83a905360edc3fe87c9051606e470481bf1c1a179409b95ff059a088c52d87870715016e14580290462016c0c681bd02c6069c264829305360d4c28c806700ba0cf412e912d11761c4470c822280bb579c166815b00ca01741304067831a1794118829b2bce0b343c385c100161fa4028819480cb0ae4a768211225101762e08543085e035c257405b8516056c0c2835b0ba206e4027833d07a2068c114886d2012278497b82cc80ab0f4412c947505aa21b2028c29b04520a2c118903f12d623d454782cd12de20c43a6929728a237dc1a9813f017e0394a4e8589068a1492025d23710da411c114404987b20974024805b1c3101260da85d70366012403681390f36486426040498bae16a40c79219035500e6b559412805300e4014804b00522ea401c83c904ae175c2de87c917ba01245af86e9208212b48ff8745017e0134028818d033a096c28b8bc30b6e113c26b8351179a2e640be8e3d0b021402028c04916be13a401481b68093095c5ee803900522ea40288acf03622cc46688ae3173222cc024832316e9014612b8bdd0f9200a45d480390792219ca6d85b711662f0c7ff8ae326522cc411c8bcc80972f7c12b8a1b175100e612b802900161fec01c404980522ea41e382652bda2d1a014c257101201240d980288093002c401825680732f7c5d4804900722cc2024cbdf17522f741d283c70092012c27887f701c22f32025cba917ba12ac5e1404997520f1c5ee83a504ae59cc25588b51786038428e811080732f7412b8989170e) (q (ReplayFast.packedGroup 6 0x15412b805707ca007c11883530d8a35246f9813f017e077c18283890e76203406a87648027005c01a823b047e015c1f28013057a02b41d98201060204fc3a294510461004e01a8017041619d402a805702c60f9402280b100a2004c406805d01ca030202ec05100ae058c02a803507ca005c406820b002619d402280e5029901460588035002e081402b83e5067a015400b8675008a01440aa814d07fa1da477b405180aa095c1a9805d219d00d600b805500ae0f940b1880d006a3c3c9aa8051002e19d401a821b00fa4824056805500ae0f9440686ab0c8e05ac04e81fb06f2371462383ab2125014600b8675006a50d478780ad00aa015c1f2816b213603c497783910706101418080e8806b015400b80f1015a03dc01a80170cea02b402b8163009e51b402a83e5101a0f740b580f1076a0a1c1c8808b03de0142045c055015a015c0b1801707ca013c3af880c808b1ac400286a8802f005c02b8163008a049c2d2812501160154205408b8116001402a805702c6011405286a90cde185c0468249013a032c2c480a10186024405d826a818702741d581851e2d005e022805500ae058c06180c5000a092405286a9011a19bc339805500ae0f9400b880d0197015402b8163144a0e0200bc09d030a162400b40c5808a01543588493018a015ca858162818701148bf80c3012202b46da80348123015402b8163000a092405280908187011402a809d00ae0f940b1880d07020f8c065800504920294785808d144a030a065c05702c601541c0804522fe03dc01a4017861e005c1b840c3867e02ee1618182808b02b41ff8045011602ec555801e8177011420280bb03f6022cafc800501860ed406585130a2a384419a86bf0056522a065c405008a032c04540c3808a101405d81fb0496022c002939b0186032e6d2801e818702746ea89948117015c02a83e51019011602b805507ca20342028057017607ec12581d3000a0274342805504ae0f94066815b075608c41ad822904c2177c1e6808b05b6011416681db07661d2c9ad8353018604fc6ef86c512b20cf46f987c1041e032c05f855f2c560a32066c055019a0124058801f0bbe0b6c04540cd80ae0f94066823081ab01542ef90cf0115033602b8163080a02ec0fd824b03b6015412b809d06a60d6c00f82610d8a243c2ef83cd1be6259404580bf2006532458740bb880a015c02a809d07ca087c05d83ff101a1924aa291cb0bbe03341bc83ab030a3c42066c055013a03dc1a1899503e1032e02a805707ca11fc64f81748177000c05d8c24818b015402b83e52abd02ee110822d1cd9015602a80bb04bd030e1d883b30f8a21848048df7281602fc35f84b104e209b400188371d8a0adc1b391028177027405d835a80970d9c6e886bf009502ee056871703d6015c0b1801f04520e6c2ee82cd1b26068205cc0991d8a33d205bc5dd055502d600380f88163015c0f240ad813a06ea050c3990451027602b8163035e02741f28810813b015c1f2804280af537c089801f00ae06e2035c1b10b02110c6aa810b021e069c035809d220e47fc25a804d1b2102762758cba812b0acc1518e76812739ec7c882f91f35024604687670d51023e17c82cb020a3a0a046c6b1000a414a033c067011a392c1598d52811b0be41518d5a80cf019c6ab404b86ce012a045c601000a1ac2044c18d0bca0562043c5cf07923fe49ae407fa9de2eac1d184ca80ab200402a40718f7e1cbc3fd905901aa261c212806d025213b431f405b80b60014785403f8a124aea01ac00303f60f5c14d40178172022200ac4a712f500163218647220e021c00a80170c8e190c322800502c601c460b87fd006a0ff47cb40058d4600fc00b86470c861914352800501aa1692002cf93000a095c03f8523182e1b1410a82e706263f7a01fc015002e1a8c01f838100e311247b9403f802e19147cb803f010e1ff432480171e6a1a8c00a86430c8a1a942c58071060a0b6405083b5050e16241cb827680e3191c321850f095900fe32480171e6a005432386430c8a1a94316821f1f6a3f347f2803f253621e4464858b09e201c2043c6430c8e441c32186450d46203440983b726e501fe0b0831680e300fc20f403b80763f2474282e91f8500ee01d818b05923f4201dce8b057e3a4a00ac64704921a9400a80171f1e087c32480031f0219147cb807122d23c5401d8ef30c86479c256403b89f200ea038ce7705923e1a00bc0170d4600a200bc6a50c92191c32186450d46005c03f84b129fe02fc0388df30d8a058425685c1042a0c4c3a5826e8107180c7ce407f8d4a0c340388162802f1a9418686470c86005c8838162802f07b4352830d0c92191c321807102c6001400b8bad02be12c4a7f84ad078e02fc10b85ad1abe536a038c6470c86441a034c0a517fd019e72382a51ca90196223868a80bf040491a405d817e017a02dc72f0d61015602a81cd0461015602a85b900b60b041ad829b110e08a202dc7d1008501561d48043037501462028340809734746b440498452098416682e105350116166874b0b720a6c0a6933a8087010c2f3958f008a00a440087ff0e0252a421580fd058208a402b833d085212fc08587710cfa0a2c1e28163123e114c01a82cd05360e9c96c40458e2e012400f88150086180c024801f2b1e01140258baa808b) (ReplayFast.packedGroup 6 0xd602980810036123493882c5095e1a2c0574003843e001c02980810036000c93884af0082029c00d8053010249c425780411b1a00d2003c053000e0412001c045000608b41178e7a808b01140014053817a15040604045ab7639c2007c02f00fa003c022805300de07d4899871101ad014e02284bb001e12a4024803b893200ea022c00f005e01f401580c11bae0184029807701760114a9e801e8177003c25480c1005e00ac03e8dd700a607d403dc049013101de02e847e80a70f6403d827d212e035a007c02f00fa00ac06e80d9009a014c6eb802f00fa036406e804d00a644cc03b84bb08ea003c2d48049298e007a007c4bb005e01f406c80dd009a014c899806f0176003c02c8061233902ee024838701f1003e03686ed005e01f406c80dd009a014c89980772b8e017406d92d9084613bc3df80bb0ee2003c98189730fd62cd4083c0cb12ed014e1ca8475021a014c09d806c81af0f64017807d076a035c8698d6b04a2043204ac0951cf20a947c7410581ba502400b4103a17202f415380c080e7011c0548073015e09349588697015b028405641018036182406040ff8b720ec43e285d10ef20f5420992e322e630ec4bb897d10c226844398151034503f60158df50181015e02b80f681f701bc05e40f79e8a005a076c04701d903c6058806d009a480c308860d1a8e13ba074c0e91fc60acc74b40e985460be474e40cd8ce650348e980dc80cf0e8c80a401580ce03a400a80472d2e02cc50080bc80cf00540748127008e0e6c066401581e2019c00a80091095019e07880b300ce1cbc00c406781d203c40948015005612a403384e10031005607480f10252002402692031c5602f4059861100ce01b453a802b089a0052078c12301e201ec01b802b01ee006c05880cd002200242d5964b08960aac00c40f781e200ac091807b006e170400485ab09ce0832078c0e901f20e1c06040ef8b82138c4fe40e9803203a400d8731095903a604c8127002d02b605685c11c8101ae074806a81db5a5c05e408f8056016c25f403b8076023c01d80ed1d0e0aec74640ed80760b5c1818fc481d73b1406780b081d303ac15180e881d703ac16581051f8d03ae7e582bf1fa503a603582dd062a3f0a073c01b032216aa072ce170089038e129800704a901ae0358fc91f8a0b3c7e7406b80d63f441638fdc80d70aec17f8fd6800b01ac00240e1aad2001206fc26300090376883800480db01b400240d9896a001206ac1450009034e5438004819b284400240cb8f020012064ca0d0009031628e800481872fa400240c19102001205ed10f000902ee2a98004816748d400240b1a3fe0012056c5d5000902862be8004812f160c00240918b020012046c8050009020e3ff800480f31fec00240718bb60012030c80b00090176404800480b3200c002402f83660012015c5fb0009006e2de8004803300a400280190b7a1c5c2eb802b01fe017c440923500fa01ec07a81230c42049475384af005e10942228483004203cc6d484ed02ca006c27e8079000e05ec289880e8037001400c802b246a0494440802f088a16f40918ea701ea01ec2578425004203fc31085d701e636a405980d909da009409c84832a7a044c02a806128023e447af8f151072405c00d91631f320c2cac34055843e02e2017c0050b7a00ac91a8019024612bc092888100f6188407f802f0126036415282b31f1d00be00285d70b7a017450e842f0b0d00ae002802b23fe049c002802b005e180c00c809300aa1c7c7c782b31ced01560028e7d1f260be4041402f800a00ac8ff80d3019216f42568019022610842118055290a127c0918679088e03cc345818f00da5ac409c84ed087200bc0388e7d1f26018410f91fd017100be0898f911cf63b8477a833100b200bc0ec88ec80e31c7c7c78f15247e3e6429887ab179d015600291ff0b7a12b42418123221d00b61d18779010d00ae00280550d7e00ac2de8ea7095e01c400c8129097600b202ec00900b901c60028071024a443a038c679012d015600280190952180c01a4051800a175c21c86090c9500d609380988033001402a80710122175c080805f00a2443c00c848d090a35cc8838643006a187400280d30b7a0234345409da1d62f8a046c1072275017e02f800480e3015438b8005020248d4887866f0912011202ac005011a19bc2de809100e2443c07d81250246188475384b301e60152038c005091a111c25d84850252441c3458643006a350c0c780708123016c046c0650e2e0014440808b8ce6011203ec1b5000901960028881246a1214091907680bb05749a24057800a16f42578121221d01560388d4280a3001408080bd0da6443c0328128809f00142de86e31299012e0d880048093180c00240358c8618aa00bd0770009004e016800580ae0f9411880ad000a0a6c00f81632bce0e6c166400580ae0f9402a880d00ae0f94118809d06b6015412b8163000a0d9c22883530d8a352409f80131c5a0cf2009c05504ae0f440738ddf056e074c0ef4005803e177c114805504ae07ec344800500260d841c740058452015412b8689000a015c0b1804f06f2084a009c1fb04c2007c00281f70679001602b816300260014056801f07360122002c0ad002e00d411f805702c600142918d69009602fc55a4005802e00d411d823f000a))) (q (q (ReplayFast.packedGroup 6 0x1a5c0468061001a020c0058be30b9e0f24031897f1066536c5b180770dda06dc033809d005600cc15e836326820044006923b01a201dc370806b007e4a7c23a80e704f1004e0308bab0006004c0088697011a0184041800b175a041ca904013806e01845b54011802200340288049290900460018061036e003401980a300f900360308003004600446c2804900190046024801d001b000c015800d002a06dc0048d7b0026006402f80108033000c00c4013800606dc1f080132a763d140548047002d004e015885300250076001802b0106003400481b7009200743ce80ad00424c7401e803a804300540068083003a1e74910807100490076001800d009200240db801d0186069c1a68003015a00f404c401d8006008c0418049006600844e8801d006a00e40188fb11fb2009c15182491fb500e6001801900ae03a474d8fe1054a3fa2008c011013100d6001800d036e00540d38024804f3f547ec82f91d2100360018023001a2b22011c08d0056020c0048015001a008c5e28d81004d008e02280bf0106002c0068033004600e45d14023800606dc0248035010a008c022c003010600d40058049001a011402689d1004e0bcc7c7811b1d71009e001800b13a2173c0db8027006500d600181b701060034019800b006a011402689d10b9e0194179802797c62eac4f08977116a4d7401390af0ee2027c1a495c916ed019600180210092019473c86f91f11013600181b7002a02b408a81a700e101165d18bc5178e0f242dc859f10ce2e045ac86e100e900d6041800b001a00cc05f803517462f1401ccbc7079216e4097859f10ce0d445c08b59145e2e4a01ac003036e012401a80238046022201ac0031e8a2ab407d402580561bf4262400d801a023c012400d804a015c0158003001a0094226837700690036001802b004a01bc2788e2b2d7e006c006806b008a114c259803905550116278802503960112012c04d00f60094556801680f700ac00186f9008e21dc260404d80060024009807b00c206dc0088003002601840db80150092006c03d8009089601fc7f5808120261404026802b055202c2040c4f100f64ac4127803280ff004c03080150012152c03640698b8201a201ec4e3007901c6077807080fb02446ca407780a221ea03ad4c5006500fe39c803e80e30284070406f8d3a00ca035c6e12bbe00ca034c097018d01960348017155a0192034c08f00d5019601580211d1a026402fc72f1be9015e39780fc80ab1ba496c4053a0120e942da88e129ae26843a886b480a31a9c019404b80061dd2022c0c10092016c07c4033806600dea4b8036806700dc017808d006601140008b3c808b0e8c4c888b50002032c5a5403380022ce2008c071031a01b401984e700221bf4178403d80e2039c0eb403780c2001a019c0110b4e4d14078401180220034217964a80331be401b401580064df2003c1b70007001c03e804b164e000c003807d00662eb400c8ba5010600f407f8baa8007000c00a83c1003101061ea80d4800f001c019c0030dba0062003c00701060062003c03d009200cc00a80190096001c1e480d48067012c00c8049000e000c396802b007a01f401994a300fd00ce01e804b0032012400380d317a1000e00a801900060194399400380320054001809700821084397809880071bb400c8083007a006c025808d0092001c9c2897710c212cc03e80bf000637dc01981988083005404d80a502fd00de03a80f6806b19cc00d80dd0e5602dc6fa4025809201aa010c021002a10d401584c100de21dc02380568043005421a8021003600ac25f84c10e5612cc06e96bf006e1bf2010c435002500560248014800f023403e8b27166a00840128b2b166637ec4b788311ae20f2400a963b06b22cb458e8df7014a02fc0038128804b0b6c00a40218106002a003c04b011a2cd40258b3301220494091804b000e0d241ac8b1d0d4e01a40ff80b5002d001e02583a307920fccb1d88b5018a2caa001c3b107462eb2000c21f006a010402291d30002111c02480508003010410f803523a6014c2118445000e000c036802109da00942418001008a593c202805f084a33d402a82f5208235ac708880e804300d4020821f23a6014c2418001008a10940108077019e02e203bc041006a087c8e98053084a00842418001008a593c202807700aa36440db407781ea04a202fc041006a087c8e9805309060114000805f0dc202e202fc21f005600d402091d300a6000402284250036000c222842300be4364003806d0e7a2b6c01080eb19e9017e0e8836f0e65014e024821f006a01040228051812a024a022c07524e1010601a801b043e12bc101807b043e033401ac21f0182010406e924f0069010602480bd043e0104092804719690106060821f01f21cbc14a4037831a003c0db4035817a006c25786e50449000610f805301020004001c18f006e1a2c1bb4001843e014c01a808124e247f400d80010006017c6b9868b002a1c2c2118050800f03cc21180088007001c10f80530d02000c8fe92c51fd606da003c21f00a6020401a9271019a001c3124001843e014c040803524e2033400391fd0036120c000853f020500d610f80530036020406684af009247dc04c400182820002001c21f00a6000c8e9821f0006006c06e84af0092190c01a80232ab1) (ReplayFast.packedGroup 4 0x4400a8031074600bc0c68991116622d47ff80cb17c600845e2827700f2008ca76800a8043032c5f1886100623a7c01080bf1c6a2d82019c3c9104a173c7674031802200bc5d5402d8082002a015c7cb0f920062014c0ed01f1000e0018072804f00ac080400d801a022a012c00d01c9002618680088047000c4e84021a062002200dd29700110066006880e802b00340144011800e0174599800717c6034c008401380f2010a004c003001201e400983ed008606da004c00d00260fb400480210dc6203a004c00d0032004c1f692d90012203c00a802b00064b6400d8d7b04b6037a010c00d00260fb440787c9004200540364021801a000c00983ed0092203c37487db00321f242728267004210bc24081b68043005c0558524803b0034867804f25b2108402a80690fb607e429280ab04cd006600c8003001a00740248acf15922b4400280e506260a747cd401d80062b2c009800315a200b400540198006258c009c003158a0164001802f0016017456980d31571004602c800a801b000c00980830016004434b800d1ac20062006c00315a2004c006808300160f2400886970b9e00641d287c50e2e021c41287830efe22cc45a8fff0fde16e416d886700a62f1200cc0030032004c0088697011a020c0058dd317c5006600180130022)) (q (ReplayFast.packedGroup 3 0x1c2b18fa100060004004802d0032013c015806d000a1cf443e87990c2e009a006c013000500260c68002800f0044000877917460e8c0434003800e0006008801f000202440064001801e0084004801f0a56005c0008025080a00bc58e800301c600a2007c0110042002400a805d080a00bc59a82db00362cac58f95e726b62c8c09f8c3900022c72004c00f0022005400f80b31aaa016c004829d1f2100b6008800d802a0a74004800d1f2100860ce8021000e004400a829d0012007c0128f908043012c02c802d003d0036006808e802300c4008802f074600845bb810f2b1e0324059800b000a1bb401980228043) (ReplayFast.packedGroup 0 0x1240088003000200b40028023001a002c00c8779003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41629 : (runProg 6 (evenMask 217) (s41629,get4 s41629 0) p41629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h102 h103 h104 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s41629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3299 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,Z4195,Z960,Z960⟩,⟨(R u128 Z1645 128),Z5237,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6472 u24 24) u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z130 65),Z3501,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,Z4575,Z1139,Z1139⟩,⟨Z1844,Z5469,Z1844,Z1844⟩,⟨(R u113 Z2617 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3725,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1355,Z4848,Z1355,Z1355⟩,⟨Z2164,Z5770,Z2164,Z2164⟩,⟨(R u103 Z2821 103),Z7275,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z3899 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,Z6118,Z2273,Z2273⟩,⟨Z3012,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,Z4250,Z991,Z991⟩,⟨(R u102 Z1749 102),Z5320,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2516 113),Z6528,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z180,Z3578,Z180,Z180⟩,⟨Z1190,Z4692,Z1190,Z1190⟩,⟨(R Z1870 u104 104),Z5527,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2666,Z6918,Z2666,Z2666⟩⟩,⟨⟨Z380,Z3763,Z380,Z380⟩,⟨Z1384,(R (R Z4923 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2184,Z5845,Z2184,Z2184⟩,⟨(R Z2861 u64 64),(R (R Z7489 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4056 u12 12) u76 76),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3050 u124 124),(R (R Z7671 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z4366,Z1025,Z1025⟩,⟨(R Z1791 u39 39),Z5353,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),Z6592,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3632,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1287 93),(R (R Z4738 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5610,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2736,Z7039,Z2736,Z2736⟩⟩,⟨⟨(R u14 Z465 14),Z3826,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1409,(R (R Z4945 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2222,Z5980,Z2222,Z2222⟩,⟨(R u113 Z2939 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z830,(R (R Z4078 u12 12) u76 76),Z830,Z830⟩,⟨Z1553,(R (R Z5037 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6368,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3078 u64 64),Z7730,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4490,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z5410,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6704,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z306,Z3670,Z306,Z306⟩,⟨Z1330,(R Z4796 u124 124),Z1330,Z1330⟩,⟨Z2107,Z5668,Z2107,Z2107⟩,⟨(R u102 Z2776 102),(R (R Z7112 u24 24) u88 88),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,⟨Z1440,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1440,Z1440⟩,⟨Z2243,Z6024,Z2243,Z2243⟩,⟨Z2991,(R (R Z7571 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z923,(R (R Z4103 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 Z1591 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6434,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3198 128),(R Z7801 u104 104),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3306 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z4207,Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5270,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z148,Z3512,Z148,Z148⟩,⟨(R Z1144 u88 88),Z4583,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1852,Z5489,Z1852,Z1852⟩,⟨Z2646,Z6842,Z2646,Z2646⟩⟩,⟨⟨Z343,Z3732,Z343,Z343⟩,⟨Z1359,Z4862,Z1359,Z1359⟩,⟨Z2172,(R Z5776 u124 124),Z2172,Z2172⟩,⟨Z2828,Z7310,Z2828,Z2828⟩⟩,⟨⟨(R Z563 u76 76),Z3983,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6172,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3023,(R (R Z7653 u24 24) u88 88),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,Z4266,Z998,Z998⟩,⟨Z1753,Z5326,Z1753,Z1753⟩,⟨(R u113 Z2520 113),(R Z6540 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3589,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1194,(R Z4712 u124 124),Z1194,Z1194⟩,⟨(R u102 Z1969 102),Z5544,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2675 u124 124),Z6949,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3771,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1392,(R (R Z4927 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2188,(R Z5857 u124 124),Z2188,Z2188⟩,⟨(R (R Z2866 u24 24) u64 64),Z7495,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4063 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5008 u12 12) u76 76),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2324 109),Z6258,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3056,(R (R Z7676 u24 24) u88 88),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,(R Z4411 u124 124),Z1035,Z1035⟩,⟨Z1799,Z5376,Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z6604 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3639,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1304,(R (R Z4744 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2047,Z5633,Z2047,Z2047⟩,⟨(R Z2757 u38 38),Z7084,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u14 Z478 14),Z3832,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1413,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1413,Z1413⟩,⟨Z2229,Z5988,Z2229,Z2229⟩,⟨Z2953,Z7528,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4083 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),(R (R Z6402 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7741 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R Z4504 u124 124),Z1095,Z1095⟩,⟨Z1828,Z5426,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6770,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3692,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1342,Z4813,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z5693,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u102 Z2780 102),Z7212,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z533 u12 12),Z3875,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4967 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2250,Z6050,Z2250,Z2250⟩,⟨(R Z2995 u124 124),(R (R Z7575 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z929,(R (R Z4108 u12 12) u76 76),Z929,Z929⟩,⟨(R u93 Z1595 93),Z5196,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,(R (R Z6450 u24 24) u88 88),Z2435,Z2435⟩,⟨(R Z3232 u64 64),Z7821,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R Z3313 u124 124) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z4232,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5293,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z164,Z3536,Z164,Z164⟩,⟨Z1148,Z4666,Z1148,Z1148⟩,⟨Z1859,Z5499,Z1859,Z1859⟩,⟨Z2650,Z6854,Z2650,Z2650⟩⟩,⟨⟨Z347,Z3739,Z347,Z347⟩,⟨Z1370,Z4888,Z1370,Z1370⟩,⟨Z2176,(R Z5783 u124 124),Z2176,Z2176⟩,⟨(R u103 Z2832 103),(R (R Z7332 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4012,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),(R (R Z6188 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3042,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z4306,Z1005,Z1005⟩,⟨(R u102 Z1757 102),(R Z5337 u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3613,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1198 u88 88),(R Z4726 u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z5574 u124 124),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R Z2679 u124 124),Z6955,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z4933 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2199,Z5865,Z2199,Z2199⟩,⟨(R u128 Z2877 128),(R (R Z7502 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4067 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5014 u12 12) u76 76),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2332 45),Z6284,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3066,Z7703,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3399,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,Z4442,Z1039,Z1039⟩,⟨Z1811,Z5380,Z1811,Z1811⟩,⟨(R u113 Z2556 113),(R Z6620 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3645,Z285,Z285⟩,⟨Z1311,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1311,Z1311⟩,⟨(R (R Z2051 u38 38) u39 39),Z5642,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u102 Z2768 102),Z7089,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3850,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1420,(R (R Z4953 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2235,Z5996,Z2235,Z2235⟩,⟨Z2963,Z7546,Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4095 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6412,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3158,(R Z7769 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z4515,Z1114,Z1114⟩,⟨Z1832,Z5447,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z3707,Z328,Z328⟩,⟨Z1346,(R Z4823 u124 124),Z1346,Z1346⟩,⟨Z2136,Z5697,Z2136,Z2136⟩,⟨Z2802,(R (R Z7227 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z538,Z3879,Z538,Z538⟩,⟨(R u29 Z1468 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2259,Z6060,Z2259,Z2259⟩,⟨Z2999,(R (R Z7634 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z933,(R (R (R Z4112 u12 12) u76 76) u124 124),Z933,Z933⟩,⟨(R (R Z1628 u24 24) u64 64),Z5207,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6456 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R Z4244 u124 124),Z985,Z985⟩,⟨(R Z1734 u38 38),Z5305,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2512 113),Z6508,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z173,Z3566,Z173,Z173⟩,⟨(R Z1170 u24 24),Z4686,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1866 u104 104),(R Z5503 u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2654,Z6863,Z2654,Z2654⟩⟩,⟨⟨Z360,Z3759,Z360,Z360⟩,⟨Z1380,(R Z4901 u124 124),Z1380,Z1380⟩,⟨Z2180,Z5788,Z2180,Z2180⟩,⟨Z2841,(R (R Z7341 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4044,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6216,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u124 124),(R (R (R Z7665 u24 24) u88 88) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,Z4326,Z1018,Z1018⟩,⟨(R Z1786 u39 39),Z5342,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),Z6574,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3617,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R (R Z4734 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),Z5588,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2714 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3811,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z4938 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2212,(R Z5870 u124 124),Z2212,Z2212⟩,⟨(R u113 Z2927 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z4071 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6354 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3073 u64 64),Z7715,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3424,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z4462,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z5406,Z1820,Z1820⟩,⟨Z2575,Z6644,Z2575,Z2575⟩⟩,⟨⟨(R Z294 u78 78),Z3654,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1322,(R Z4781 u124 124),Z1322,Z1322⟩,⟨(R Z2055 u39 39),Z5646,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u102 Z2772 102),(R (R Z7095 u24 24) u88 88),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3859,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1431,(R (R Z4959 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2239,Z6004,Z2239,Z2239⟩,⟨Z2979,Z7564,Z2979,Z2979⟩⟩,⟨⟨Z907,(R (R Z4099 u12 12) u76 76),Z907,Z907⟩,⟨(R u93 Z1581 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),(R Z6420 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3183,Z7780,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z4539,Z1127,Z1127⟩,⟨Z1836,Z5462,Z1836,Z1836⟩,⟨(R u113 Z2613 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,Z3716,Z332,Z332⟩,⟨Z1350,Z4836,Z1350,Z1350⟩,⟨Z2156,Z5712,Z2156,Z2156⟩,⟨(R u103 Z2816 103),(R Z7240 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z555,Z3883,Z555,Z555⟩,⟨(R u29 Z1476 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2267 u12 12),Z6074,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3005,(R (R Z7638 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z953,(R (R Z4117 u12 12) u76 76),Z953,Z953⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5219 u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2468 80),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3300 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z962,Z4199,Z962,Z962⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5242,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z6474 u24 24) u88 88),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z139,Z3503,Z139,Z139⟩,⟨Z1140,Z4576,Z1140,Z1140⟩,⟨Z1846,(R Z5470 u124 124),Z1846,Z1846⟩,⟨Z2626,Z6839,Z2626,Z2626⟩⟩,⟨⟨Z340,Z3726,Z340,Z340⟩,⟨Z1356,(R Z4856 u124 124),Z1356,Z1356⟩,⟨Z2165,Z5773,Z2165,Z2165⟩,⟨Z2822,Z7284,Z2822,Z2822⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z3974 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2279,(R (R Z6122 u24 24) u88 88),Z2279,Z2279⟩,⟨Z3016,(R (R Z7645 u24 24) u88 88),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z4251,Z992,Z992⟩,⟨(R u102 Z1750 102),Z5322,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2517 113),Z6534,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3581,Z183,Z183⟩,⟨Z1191,Z4694,Z1191,Z1191⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5529 u124 124),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2667,Z6946,Z2667,Z2667⟩⟩,⟨⟨(R u80 Z381 80),Z3764,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1385,(R (R Z4924 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2185,Z5846,Z2185,Z2185⟩,⟨(R (R Z2862 u24 24) u64 64),Z7490,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4058 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5005 u12 12) u76 76),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2320 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,(R (R Z7673 u24 24) u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,Z4368,Z1029,Z1029⟩,⟨(R u103 Z1796 103),(R Z5360 u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3633,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1292 93),(R (R Z4739 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5611,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2743,Z7054,Z2743,Z2743⟩⟩,⟨⟨(R u14 Z466 14),Z3827,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1410,(R (R Z4946 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2223,(R (R Z5982 u24 24) u88 88),Z2223,Z2223⟩,⟨Z2942,Z7522,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4079 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z6388,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,(R Z7733 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4492,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,(R Z5416 u124 124),Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R (R Z6719 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z308,Z3689,Z308,Z308⟩,⟨Z1333,Z4798,Z1333,Z1333⟩,⟨(R u109 Z2110 109),(R Z5669 u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u102 Z2777 102),(R (R Z7113 u24 24) u88 88),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z530,Z3868,Z530,Z530⟩,⟨Z1441,(R (R Z4964 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2245,Z6034,Z2245,Z2245⟩,⟨Z2992,(R (R Z7572 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z924,(R (R Z4104 u12 12) u76 76),Z924,Z924⟩,⟨(R u93 Z1592 93),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6436,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u128 Z3199 128),(R Z7806 u104 104),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3310 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z4216,Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5273,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6482 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z160,Z3527,Z160,Z160⟩,⟨(R Z1145 u88 88),Z4586,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,Z5493,Z1853,Z1853⟩,⟨Z2647,(R Z6848 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z344 103),Z3733,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,Z4864,Z1360,Z1360⟩,⟨Z2173,Z5779,Z2173,Z2173⟩,⟨(R u103 Z2829 103),Z7311,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z564,Z3984,Z564,Z564⟩,⟨(R u93 Z1490 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6180,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3037,(R (R Z7654 u24 24) u88 88),Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z35,Z3331,Z35,Z35⟩,⟨Z999,Z4274,Z999,Z999⟩,⟨Z1754,Z5327,Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z6542,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z190,Z3591,Z190,Z190⟩,⟨(R Z1195 u88 88),Z4716,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1970 102),Z5547,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2676 u124 124),Z6950,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨Z1394,(R (R Z4930 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨Z2867,Z7498,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4064 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6260,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3060,(R (R Z7678 u24 24) u88 88),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z4416,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1808 103),Z5377,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),(R Z6606 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3641,Z276,Z276⟩,⟨Z1307,(R (R Z4745 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2048,Z5634,Z2048,Z2048⟩,⟨Z2762,Z7085,Z2762,Z2762⟩⟩,⟨⟨(R Z483 u12 12),Z3843,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1414,(R (R Z4950 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2230,Z5990,Z2230,Z2230⟩,⟨Z2958,Z7529,Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4084 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),(R (R Z6404 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7742 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1101,Z4506,Z1101,Z1101⟩,⟨Z1829,Z5436,Z1829,Z1829⟩,⟨(R u49 Z2590 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3694,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1343,Z4814,Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z5694,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2782,Z7213,Z2782,Z2782⟩⟩,⟨⟨(R Z534 u12 12),Z3876,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z4968 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2253,Z6052,Z2253,Z2253⟩,⟨(R Z2996 u124 124),(R (R Z7576 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z930,(R (R (R Z4109 u12 12) u76 76) u124 124),Z930,Z930⟩,⟨Z1604,Z5198,Z1604,Z1604⟩,⟨Z2446,(R (R Z6451 u24 24) u88 88),Z2446,Z2446⟩,⟨(R Z3233 u64 64),Z7830,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R Z3315 u124 124) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z4236,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5302,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6496,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3540,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1161,Z4680,Z1161,Z1161⟩,⟨Z1860,(R Z5500 u124 124),Z1860,Z1860⟩,⟨Z2651,(R Z6856 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z353,Z3741,Z353,Z353⟩,⟨Z1374,(R Z4898 u124 124),Z1374,Z1374⟩,⟨Z2177,Z5784,Z2177,Z2177⟩,⟨(R u103 Z2833 103),(R (R Z7334 u24 24) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4026,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),Z6192,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,Z4310,Z1009,Z1009⟩,⟨Z1762,Z5338,Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z6564,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3614,Z194,Z194⟩,⟨(R Z1199 u88 88),(R Z4728 u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5576,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R Z2680 u124 124),Z6957,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3797,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1401,Z1401⟩,⟨Z2209,(R Z5866 u124 124),Z2209,Z2209⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7503 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4068 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1527 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6286,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3067,(R Z7705 u104 104),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),Z4446,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1815,Z5381,Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R Z6624 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3647,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1315,(R (R Z4749 u12 12) u76 76),Z1315,Z1315⟩,⟨(R (R Z2052 u38 38) u39 39),Z5643,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2769,Z7091,Z2769,Z2769⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3854,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1422,(R (R Z4954 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2236,(R Z5998 u104 104),Z2236,Z2236⟩,⟨Z2965,Z7550,Z2965,Z2965⟩⟩,⟨⟨Z883,(R (R Z4096 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1568 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z6414,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3180 u64 64),(R Z7770 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z4527,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1833,Z5452,Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,Z3708,Z329,Z329⟩,⟨Z1347,Z4824,Z1347,Z1347⟩,⟨Z2150,Z5698,Z2150,Z2150⟩,⟨Z2805,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2805,Z2805⟩⟩,⟨⟨Z550,Z3880,Z550,Z550⟩,⟨(R u29 Z1472 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2263,Z6062,Z2263,Z2263⟩,⟨Z3000,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3000,Z3000⟩⟩,⟨⟨Z934,(R (R Z4114 u12 12) u76 76),Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),Z5212,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6458 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z4246,Z986,Z986⟩,⟨(R Z1735 u38 38),Z5306,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2513 113),Z6510,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z174,Z3572,Z174,Z174⟩,⟨(R Z1172 u24 24),Z4687,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1867 u104 104),Z5505,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2660,Z6867,Z2660,Z2660⟩⟩,⟨⟨Z366,Z3760,Z366,Z366⟩,⟨Z1381,(R Z4902 u124 124),Z1381,Z1381⟩,⟨Z2181,Z5842,Z2181,Z2181⟩,⟨Z2843,(R Z7362 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4046,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1498 93),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),(R (R Z7667 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,Z4346,Z1019,Z1019⟩,⟨(R Z1787 u39 39),Z5345,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),Z6576,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,(R (R Z4735 u12 12) u76 76),Z1278,Z1278⟩,⟨(R u103 Z2022 103),Z5592,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2720 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3813,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R (R Z4940 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2217,(R (R Z5907 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u113 Z2928 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4073 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3074 u64 64),Z7716,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3427,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1057 29),Z4466,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1821,Z5407,Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z6648,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨Z1323,Z4787,Z1323,Z1323⟩,⟨(R Z2056 u38 38),(R Z5647 u124 124),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2773,(R (R Z7107 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨(R Z1437 u12 12),(R (R Z4960 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2240,Z6006,Z2240,Z2240⟩,⟨Z2982,(R (R Z7567 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z920,(R (R Z4100 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1582 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z6424,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 Z3195 128),Z7785,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,Z4546,Z1128,Z1128⟩,⟨Z1837,Z5463,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3718,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1352,Z4837,Z1352,Z1352⟩,⟨Z2157,Z5713,Z2157,Z2157⟩,⟨Z2817,Z7243,Z2817,Z2817⟩⟩,⟨⟨Z556,Z3884,Z556,Z556⟩,⟨(R u29 Z1477 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2268 u12 12),Z6078,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3006,(R (R Z7639 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨Z954,(R (R Z4118 u12 12) u76 76),Z954,Z954⟩,⟨(R u80 Z1638 80),Z5221,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z6466 u24 24) u88 88),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3304 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,Z4200,Z967,Z967⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5251,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2490 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z141,Z3505,Z141,Z141⟩,⟨(R Z1142 u88 88),(R Z4578 u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1847,Z5471,Z1847,Z1847⟩,⟨Z2628,(R Z6840 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z341 103),Z3729,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1357,Z4858,Z1357,Z1357⟩,⟨Z2170,Z5774,Z2170,Z2170⟩,⟨(R u103 Z2823 103),Z7307,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z3975 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6124 u24 24) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3018,(R (R Z7646 u24 24) u88 88),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z4252,Z993,Z993⟩,⟨(R u102 Z1751 102),(R Z5324 u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z186,Z3585,Z186,Z186⟩,⟨Z1192,Z4696,Z1192,Z1192⟩,⟨(R u102 Z1967 102),Z5530,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2670,(R (R Z6947 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u80 Z384 80),Z3767,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1388,(R (R Z4925 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2186,Z5849,Z2186,Z2186⟩,⟨(R (R Z2864 u24 24) u64 64),Z7491,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4059 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3054,(R (R Z7674 u24 24) u88 88),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,Z4384,Z1030,Z1030⟩,⟨(R u103 Z1797 103),Z5361,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3635,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1293 93),(R (R Z4740 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R Z5614 u124 124),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2749,Z7082,Z2749,Z2749⟩⟩,⟨⟨(R u14 Z476 14),Z3829,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1411,(R (R Z4947 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2224,(R (R Z5984 u24 24) u88 88),Z2224,Z2224⟩,⟨Z2946,Z7524,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4081 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6392,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7734,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z4498,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,Z5417,Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R (R Z6736 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z314,Z3690,Z314,Z314⟩,⟨Z1335,(R Z4810 u124 124),Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z5670,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2778,(R (R Z7203 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z531,Z3873,Z531,Z531⟩,⟨Z1444,(R (R Z4965 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2247,Z6036,Z2247,Z2247⟩,⟨(R Z2993 u124 124),(R (R Z7573 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z926,(R (R Z4106 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1593 93),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6440,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3209,(R Z7809 u104 104),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R Z3311 u124 124) 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z4227,Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5274 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3528,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1146,Z4588,Z1146,Z1146⟩,⟨Z1854,Z5495,Z1854,Z1854⟩,⟨Z2648,Z6849,Z2648,Z2648⟩⟩,⟨⟨(R u103 Z345 103),Z3735,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1368,(R Z4865 u124 124),Z1368,Z1368⟩,⟨Z2174,(R Z5780 u124 124),Z2174,Z2174⟩,⟨(R u103 Z2830 103),(R (R Z7320 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3986,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),Z6184,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,(R (R Z7658 u24 24) u88 88),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z4286,Z1003,Z1003⟩,⟨(R u102 Z1755 102),Z5329,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2522,Z6544,Z2522,Z2522⟩⟩,⟨⟨(R Z191 u76 76),Z3594,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1196 u88 88),Z4720,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5566,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2677,Z6952,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z408 1),Z3793,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R (R Z4931 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2197,(R Z5861 u124 124),Z2197,Z2197⟩,⟨(R u128 Z2868 128),Z7499,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z776,(R (R Z4065 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5010 u12 12) u76 76),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2329,(R Z6264 u104 104),Z2329,Z2329⟩,⟨Z3061,(R (R Z7680 u24 24) u88 88),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),Z4420,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1809 103),Z5378,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),(R Z6608 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3642,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1309,(R (R Z4746 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2049,Z5636,Z2049,Z2049⟩,⟨(R u102 Z2763 102),Z7086,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z495,Z3847,Z495,Z495⟩,⟨Z1415,(R (R Z4951 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2232,Z5992,Z2232,Z2232⟩,⟨Z2959,Z7532,Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4093 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z6406,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7743 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z113,Z3462,Z113,Z113⟩,⟨Z1105,Z4510,Z1105,Z1105⟩,⟨Z1830,Z5438,Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R (R Z6806 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3696,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1344,Z4815,Z1344,Z1344⟩,⟨(R u109 Z2128 109),(R Z5695 u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,(R (R Z7215 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z536 u12 12),Z3877,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z4969 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2254,(R (R Z6054 u24 24) u88 88),Z2254,Z2254⟩,⟨Z2997,(R Z7605 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z931,(R (R (R Z4110 u12 12) u76 76) u124 124),Z931,Z931⟩,⟨Z1606,(R Z5205 u124 124),Z1606,Z1606⟩,⟨(R Z2456 u64 64),(R (R Z6452 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3234 u64 64),Z7840,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R Z3316 u124 124) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,Z4240,Z983,Z983⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6500,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3559,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1167,(R Z4682 u124 124),Z1167,Z1167⟩,⟨Z1864,Z5501,Z1864,Z1864⟩,⟨Z2652,(R Z6857 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨Z1375,Z4899,Z1375,Z1375⟩,⟨Z2178,(R Z5786 u124 124),Z2178,Z2178⟩,⟨Z2835,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4028,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2304 45),Z6200,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3044,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1015 u24 24),Z4318,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z6570 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z4730,Z1200,Z1200⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5578 u124 124),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u49 Z2682 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R (R Z4935 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2210,(R Z5867 u124 124),Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4069 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1528 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z6288,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3068,(R Z7707 u104 104),Z3068,Z3068⟩⟩⟩,⟨⟨⟨Z87,Z3417,Z87,Z87⟩,⟨(R Z1041 u88 88),(R Z4458 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1818,Z5398,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z6630,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3649,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1316,(R (R Z4750 u12 12) u76 76),Z1316,Z1316⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z5644 u124 124),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u102 Z2770 102),Z7092,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3855,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1426,(R (R Z4955 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2237,(R Z6000 u104 104),Z2237,Z2237⟩,⟨Z2970,Z7555,Z2970,Z2970⟩⟩,⟨⟨Z894,(R (R Z4097 u12 12) u76 76),Z894,Z894⟩,⟨(R u29 Z1569 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),Z6416,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3181 u64 64),(R Z7774 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z4531,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,Z5454,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3710,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1348,Z4831,Z1348,Z1348⟩,⟨Z2151,(R Z5699 u124 124),Z2151,Z2151⟩,⟨(R Z2810 u39 39),(R (R Z7232 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,⟨(R u29 Z1473 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2264 u12 12),Z6066,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3003,(R (R Z7636 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z936,(R (R Z4115 u12 12) u76 76),Z936,Z936⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5217,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6460 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z4247,Z988,Z988⟩,⟨Z1736,(R Z5311 u124 124),Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6516,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3574,Z177,Z177⟩,⟨Z1186,Z4690,Z1186,Z1186⟩,⟨Z1868,(R Z5507 u124 124),Z1868,Z1868⟩,⟨Z2661,Z6872,Z2661,Z2661⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3761,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1382,(R (R Z4921 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2182,Z5843,Z2182,Z2182⟩,⟨Z2846,(R Z7370 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z724,(R (R Z4054 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1499 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6228,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3048 u124 124),(R (R Z7668 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z4359 u124 124),Z1023,Z1023⟩,⟨(R Z1788 u39 39),Z5350,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6578,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3619,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1281 93),(R (R Z4736 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2023 103),Z5598,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2731 u101 101),(R (R Z6978 u24 24) u88 88),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z455,Z3821,Z455,Z455⟩,⟨Z1407,(R (R Z4941 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2219,Z5966,Z2219,Z2219⟩,⟨(R u113 Z2933 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4074 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6360,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3075 u64 64),Z7720,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3430,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z4475,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z5408,Z1822,Z1822⟩,⟨(R u49 Z2577 49),Z6656,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z302,Z3666,Z302,Z302⟩,⟨Z1327,Z4789,Z1327,Z1327⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u102 Z2774 102),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z524,Z3861,Z524,Z524⟩,⟨(R Z1438 u12 12),(R (R Z4961 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z2989,(R (R Z7568 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z921,(R (R Z4101 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1583 93),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6426,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u128 Z3196 128),(R Z7797 u104 104),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,Z4562,Z1131,Z1131⟩,⟨Z1838,Z5466,Z1838,Z1838⟩,⟨(R u113 Z2615 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z334,Z3719,Z334,Z334⟩,⟨Z1353,Z4839,Z1353,Z1353⟩,⟨Z2159,(R Z5714 u124 124),Z2159,Z2159⟩,⟨(R u103 Z2819 103),Z7254,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z557,Z3885,Z557,Z557⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4980 u12 12) u76 76),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2269,Z6080,Z2269,Z2269⟩,⟨Z3009,(R (R Z7641 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z958,(R (R Z4119 u12 12) u76 76),Z958,Z958⟩,⟨(R u128 Z1639 128),Z5225,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 Z2473 128),(R (R Z6468 u24 24) u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩,(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3305 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z968,Z4206,Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5253,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z147,Z3506,Z147,Z147⟩,⟨(R Z1143 u88 88),(R Z4580 u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1848,Z5472,Z1848,Z1848⟩,⟨Z2645,Z6841,Z2645,Z2645⟩⟩,⟨⟨(R u103 Z342 103),Z3730,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,Z4861,Z1358,Z1358⟩,⟨Z2171,Z5775,Z2171,Z2171⟩,⟨(R u103 Z2827 103),(R (R Z7308 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3976 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6140 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3021,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z4254,Z997,Z997⟩,⟨Z1752,Z5325,Z1752,Z1752⟩,⟨(R u113 Z2519 113),(R Z6538 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3586,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1193,Z4708,Z1193,Z1193⟩,⟨(R u102 Z1968 102),Z5531,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2673,Z6948,Z2673,Z2673⟩⟩,⟨⟨(R u80 Z390 80),Z3769,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1391,(R (R Z4926 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2187,Z5852,Z2187,Z2187⟩,⟨(R (R Z2865 u24 24) u64 64),Z7494,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4062 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6252,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3055,(R (R Z7675 u24 24) u88 88),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z4404,Z1031,Z1031⟩,⟨(R u103 Z1798 103),Z5362,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),(R Z6602 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3637,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1299 93),(R (R Z4741 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5616,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2752,(R (R Z7083 u24 24) u88 88),Z2752,Z2752⟩⟩,⟨⟨(R u14 Z477 14),Z3830,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1412,(R (R Z4948 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2225,Z5986,Z2225,Z2225⟩,⟨Z2952,Z7525,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4082 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z6396,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7735,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,(R Z4502 u124 124),Z1091,Z1091⟩,⟨Z1827,Z5421,Z1827,Z1827⟩,⟨(R u49 Z2588 49),Z6766,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z3691,Z317,Z317⟩,⟨Z1341,Z4812,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z5671,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u102 Z2779 102),Z7210,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z532,Z3874,Z532,Z532⟩,⟨Z1450,(R (R Z4966 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2248,Z6038,Z2248,Z2248⟩,⟨(R Z2994 u124 124),(R (R Z7574 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z927,(R (R Z4107 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1594 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),Z6444,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3211,Z7820,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R Z3312 u124 124) 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,Z4231,Z972,Z972⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5275,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3531,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1147 u88 88),(R Z4662 u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1858,Z5498,Z1858,Z1858⟩,⟨Z2649,Z6850,Z2649,Z2649⟩⟩,⟨⟨(R u103 Z346 103),Z3737,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1369,Z4887,Z1369,Z1369⟩,⟨Z2175,Z5782,Z2175,Z2175⟩,⟨Z2831,Z7323,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4011,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2298 45),(R (R Z6186 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3041,(R (R (R Z7660 u24 24) u88 88) u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,(R Z4302 u124 124),Z1004,Z1004⟩,⟨(R u102 Z1756 102),Z5335,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2523 49),Z6546,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3596,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1197 u88 88),(R Z4722 u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5567,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R Z2678 u124 124),Z6953,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1396,(R (R Z4932 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2198,(R Z5863 u124 124),Z2198,Z2198⟩,⟨(R u128 Z2871 128),(R (R Z7501 u24 24) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4066 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1509 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6268,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3062,(R (R Z7683 u24 24) u88 88),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z4427,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1810 103),(R Z5379 u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2555 113),(R Z6616 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3644,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1310,(R (R Z4747 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2050,Z5641,Z2050,Z2050⟩,⟨Z2764,Z7088,Z2764,Z2764⟩⟩,⟨⟨Z505,Z3849,Z505,Z505⟩,⟨Z1417,(R (R Z4952 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2233,Z5994,Z2233,Z2233⟩,⟨Z2962,Z7533,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4094 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z6408,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7748,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,Z4512,Z1112,Z1112⟩,⟨Z1831,Z5444,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z6809,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3706,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1345,Z4822,Z1345,Z1345⟩,⟨Z2133,Z5696,Z2133,Z2133⟩,⟨Z2796,Z7224,Z2796,Z2796⟩⟩,⟨⟨(R Z537 u12 12),Z3878,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z4972 u12 12) u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2256,(R (R Z6056 u24 24) u88 88),Z2256,Z2256⟩,⟨(R Z2998 u124 124),(R (R Z7633 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z932,(R (R (R Z4111 u12 12) u76 76) u124 124),Z932,Z932⟩,⟨(R (R Z1627 u16 16) u24 24),Z5206,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2457 u16 16),(R (R Z6454 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R Z4243 u124 124),Z984,Z984⟩,⟨(R Z1733 u38 38),(R Z5304 u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2511 113),(R Z6504 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3561,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1169 u24 24),(R Z4684 u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1865 u104 104),Z5502,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2653,(R Z6861 u104 104),Z2653,Z2653⟩⟩,⟨⟨Z357,Z3758,Z357,Z357⟩,⟨Z1376,Z4900,Z1376,Z1376⟩,⟨Z2179,(R Z5787 u124 124),Z2179,Z2179⟩,⟨Z2840,(R (R Z7336 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4036,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6204 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3045,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3349,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,Z4322,Z1017,Z1017⟩,⟨Z1785,Z5341,Z1785,Z1785⟩,⟨(R u49 Z2527 49),(R Z6572 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨(R u103 Z2020 103),Z5580,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3800,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z4936 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2211,(R Z5869 u124 124),Z2211,Z2211⟩,⟨(R u113 Z2921 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z4070 u12 12) u76 76),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6350,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3072,Z7712,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z88,Z3422,Z88,Z88⟩,⟨Z1042,(R Z4459 u124 124),Z1042,Z1042⟩,⟨Z1819,(R Z5405 u124 124),Z1819,Z1819⟩,⟨Z2574,Z6632,Z2574,Z2574⟩⟩,⟨⟨(R u102 Z292 102),Z3651,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1321,Z4774,Z1321,Z1321⟩,⟨(R (R Z2054 u38 38) u39 39),Z5645,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2771,Z7093,Z2771,Z2771⟩⟩,⟨⟨(R Z509 u76 76),Z3857,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1428,(R (R Z4956 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2238,Z6002,Z2238,Z2238⟩,⟨Z2978,Z7562,Z2978,Z2978⟩⟩,⟨⟨Z906,(R (R Z4098 u12 12) u76 76),Z906,Z906⟩,⟨(R u93 Z1580 93),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6418 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3182 u64 64),Z7776,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z4538,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1835,Z5457,Z1835,Z1835⟩,⟨(R u113 Z2612 113),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z3715,Z331,Z331⟩,⟨Z1349,(R Z4835 u124 124),Z1349,Z1349⟩,⟨Z2152,Z5701,Z2152,Z2152⟩,⟨Z2815,(R (R Z7235 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z554,Z3882,Z554,Z554⟩,⟨(R u29 Z1474 29),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2266 u12 12),(R Z6072 u104 104),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3004,(R (R Z7637 u24 24) u88 88),Z3004,Z3004⟩⟩,⟨⟨Z941,(R (R Z4116 u12 12) u76 76),Z941,Z941⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5218,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z6462 u24 24) u88 88) u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z4248,Z989,Z989⟩,⟨(R Z1737 u38 38),Z5317,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2515 113),Z6524,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z179,Z3575,Z179,Z179⟩,⟨Z1187,Z4691,Z1187,Z1187⟩,⟨(R Z1869 u104 104),Z5526,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2664,(R (R Z6889 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3762,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,(R (R Z4922 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2183,(R Z5844 u124 124),Z2183,Z2183⟩,⟨Z2852,(R Z7375 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4055 u12 12) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6240,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3049 u124 124),(R (R Z7670 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3355,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,Z4362,Z1024,Z1024⟩,⟨Z1789,Z5351,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6580,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R Z4737 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5601,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2734,(R (R Z6980 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨Z1408,(R (R Z4942 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2220,Z5978,Z2220,Z2220⟩,⟨(R u113 Z2934 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z4075 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R Z1552 u78 78),(R (R Z5036 u12 12) u76 76),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2358 109),Z6366,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3077 u64 64),Z7721,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4476,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1823,(R Z5409 u124 124),Z1823,Z1823⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z303,Z3668,Z303,Z303⟩,⟨Z1329,Z4794,Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z5667,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2775,(R (R Z7111 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z525,Z3864,Z525,Z525⟩,⟨(R Z1439 u12 12),(R (R Z4962 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2242,Z6018,Z2242,Z2242⟩,⟨Z2990,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z922,(R (R Z4102 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1590 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6432,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3197 128),(R Z7800 u104 104),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,Z4568,Z1138,Z1138⟩,⟨Z1839,Z5468,Z1839,Z1839⟩,⟨(R u113 Z2616 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3722,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1354,(R Z4846 u124 124),Z1354,Z1354⟩,⟨Z2161,Z5715,Z2161,Z2161⟩,⟨Z2820,Z7262,Z2820,Z2820⟩⟩,⟨⟨Z558,Z3886,Z558,Z558⟩,⟨(R u93 Z1484 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,Z6096,Z2270,Z2270⟩,⟨Z3011,(R (R Z7643 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z959,(R (R Z4120 u12 12) u76 76),Z959,Z959⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5230,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u80 Z2474 80),(R (R Z6470 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R u128 Z3298 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41629 ok41629)
